import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 846761397710192666) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1135020364117164060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298414) (lf 1026932871938080844) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332287299617) (lf 1130522266879852612) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812062219) (lf 3359067) (lf 990882084149657636) (lf 1812062219)) (node (lf 12685025451) (lf 9298276001523035996206) (lf 12685025451) (lf 12685025451)) (node (lf 13758980235) (lf 9372062999808240975958) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 7305631306099873546252) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 100064618266652) (lf 990895278423507004) (lf 14161207443)) (node (lf 12550840499) (lf 138550679928886) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1130524462681915412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 846754800640425998) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983751221386) (lf 1008919575154917454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 113263388508236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020867820175514) (lf 1130524463755657252) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2089087) (lf 846758099175309332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3408183) (lf 8560280126788628873242) (lf 1335435)) (node (lf 100617059377319) (lf 1144037459110920220) (lf 100617059377319) (lf 100617059377319)) (node (lf 918844288368394372) (lf 981897974504915022) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 16845094992) (lf 1859747) (lf 1859747))) (node (node (lf 9887797105876965343236) (lf 3408231) (lf 8117450189224807006246) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 117659824472116) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 1022398488668962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 1663147) (lf 7010609501709550452748) (lf 1663147) (lf 1663147))) (node (node (lf 98966248267908) (lf 12080685108) (lf 990899676470018116) (lf 98966248267908)) (node (lf 93091568025198314593337364) (lf 9150611981338590085174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1022405086678351898) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982748852) (lf 5903633724897170210836) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 51131384602653) (lf 1144031962157006934) (lf 51131384602653) (lf 51131384602653)) (node (lf 1116994424494424216) (lf 136353267253326) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555767837) (lf 1022420481317765168) (lf 53332555767837) (lf 53332555767837)) (node (lf 211114689232992) (lf 8560262109091584475156) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 188423) (lf 3309887) (lf 7231970441589584003104) (lf 188423)) (node (lf 7046766631) (lf 8043618181331607306286) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9298194954321929224270) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 6936615359831718608908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13892706443) (lf 3473779) (lf 7010609525898806263864) (lf 13892706443)) (node (lf 105015105904783) (lf 1008905279020630068) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784527) (lf 124803965763596) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 8117540246923703418892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 7600977394952135344186) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1130493677161185312) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032761) (lf 6493974571253223391252) (lf 8121032761) (lf 8121032761))) (node (node (lf 12819062935) (lf 12214255644) (lf 12819062935) (lf 12819062935)) (node (lf 105015911276715) (lf 138552827412566) (lf 105015911276715) (lf 105015911276715)) (node (lf 138553499295948) (lf 1022435875017654328) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211535) (lf 7305757412386998288406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3375445) (lf 990879885126402080) (lf 1384583)) (node (lf 1400875) (lf 9371864819434403758126) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1135032458745249876) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 5903633720499123699724) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456911) (lf 3539325) (lf 972878680890736696) (lf 11879456911)) (node (lf 11879702697) (lf 9371972909123995729972) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 1130491477332590612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 6493974567954688507918) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 15436128358) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 8043744288718243676218) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454455960) (lf 1022438072430329888) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1007707) (lf 8117315071340380995604) (lf 1007707) (lf 1007707))) (node (node (lf 123156108083344) (lf 16912449564) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091061) (lf 139653278580836) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051161) (lf 103360737558588) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178785) (lf 6936696432321592819738) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3506479) (lf 7305766421785276301338) (lf 286731)) (node (lf 12148088997) (lf 136347495596060) (lf 12148088997) (lf 12148088997)) (node (lf 13624713411) (lf 1144026463994544204) (lf 13624713411) (lf 13624713411)) (node (lf 15101296856) (lf 124807857963078) (lf 15101296856) (lf 15101296856))) (node (node (lf 13624254603) (lf 3490139) (lf 792724800190939174) (lf 13624254603)) (node (lf 12685025445) (lf 8043600170231632674868) (lf 12685025445) (lf 12685025445)) (node (lf 14698504387) (lf 9150621008329054142554) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 720652912501719052) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 9060384796) (lf 891817186132803646) (lf 1220629)) (node (lf 12282388643) (lf 927841584434233398) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1130491477466808342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 855761999895183374) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 117653516222471) (lf 51129505521691) (lf 51129505521691)) (node (lf 11511308765289616048152) (lf 123158993305676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817045) (lf 1022420480646676518) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523604031) (lf 8560136008302017871892) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1597603) (lf 3522871) (lf 738678306127511584) (lf 1597603)) (node (lf 127005338427555) (lf 1117019159478976540) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 8043744299713359953998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 1022438076188426328) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3309929) (lf 7010591507102250238000) (lf 13758505101)) (node (lf 34637770711055) (lf 126455917625396) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 1022407284762116108) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 8117414146134136815628) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 1008905281503756340) (lf 990910671452045392) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 9372080996614564446262) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1022420479841370138) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 5903651739295679725588) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 1026943869269082208) (lf 51131384569869) (lf 51131384569869)) (node (lf 34638576115755) (lf 14630469716) (lf 34638576115755) (lf 34638576115755)) (node (lf 68725718556749) (lf 138000521101360) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3260741) (lf 846764697184600096) (lf 1237127)) (node (lf 3825606697) (lf 112161863598126) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1008923970718318676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140973581) (lf 3408249) (lf 7969840217733447778360) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 8043744285419708792884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 1022420479036063758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 6493920524759159963662) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797333) (lf 1089620) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 9371864826031473524794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1130504672277626912) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 7231844334202947633172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 104464343318678) (lf 1026922976333217820) (lf 104464343318678) (lf 104464343318678)) (node (lf 9224227824150620029082) (lf 126458467762266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 124806918553656) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 846759199626461206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3490133) (lf 990879885260718112) (lf 1384581)) (node (lf 3959775267) (lf 9371873826633658515502) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 1144050653250650196) (lf 15638012101) (lf 15638012101)) (node (lf 16712016101) (lf 5903651734897633214476) (lf 16712016101) (lf 16712016101))) (node (node (lf 792721505079378060) (lf 3441023) (lf 8117423179721670639676) (lf 792721505079378060)) (node (lf 11879702673) (lf 102266795671606) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632368042000) (lf 1022418280415428628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056437) (lf 720654012013346830) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 9298122885732774887482) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 137999447474208) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056411) (lf 8117360107336654782484) (lf 2056411) (lf 2056411))) (node (node (lf 11208532131) (lf 981896874993221660) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 138555109113976) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 1022425979815510078) (lf 6510338137) (lf 6510338137)) (node (lf 3293473) (lf 8117288053041151606810) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 855768597904474138) (lf 1138821)) (node (lf 1368103) (lf 1008923970718318620) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 8265123241897275113548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101264032) (lf 1022438074980466758) (lf 15101264032) (lf 15101264032))) (node (node (lf 11476885643) (lf 3342687) (lf 7010609516003201613862) (lf 11476885643)) (node (lf 103365905563812) (lf 7600896326860307644468) (lf 103365905563812) (lf 103365905563812)) (node (lf 44535388921925) (lf 9372063005305799114848) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958115) (lf 8117315066942334484492) (lf 1958115) (lf 1958115))) (node (node (lf 83417800140907063963435012) (lf 126452897726492) (lf 8117540274411494113342) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 1135007169977679926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400518164) (lf 1022424877619511318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 123154362794068) (lf 33537051025421) (lf 33537051025421)) (node (lf 136901614297257) (lf 138552156323916) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294605) (lf 1022425978204897318) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114808510) (lf 882786896194338836) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 172037) (lf 3277113) (lf 6936768493214165762080) (lf 172037)) (node (lf 8486285992611741450374) (lf 8412526041208705155118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004484) (lf 138003205570648) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 8117414165925346115632) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 8043699249423435006004) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960038027404) (lf 1022424876948422668) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523735119) (lf 855760900383555596) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282175639) (lf 12214919222) (lf 1044953867785846872) (lf 12282175639)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761685926038) (lf 124804905173018) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736230924) (lf 1144039658738401380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178115550791936065562) (lf 16643981396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890977997) (lf 855785090914435128) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 8117288050842128351254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3490125) (lf 8117423164328507850784) (lf 335889)) (node (lf 12416524455) (lf 119858445107246) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1144031961552699476) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 6936642381429482881036) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3187075) (lf 7231979461982978293816) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 8412697181293080428596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855776895174) (lf 1130512367651176462) (lf 130855776895174) (lf 130855776895174)) (node (lf 15973810352) (lf 7305577264003856629774) (lf 15973810352) (lf 15973810352))) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 9150512904345811009594) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 1130507970812559392) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905574121688) (lf 8117288049742616723476) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1318945) (lf 13825064988) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 125359358771296) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1022424880169648188) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 8117450180428713984022) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646737) (lf 3424599) (lf 6936804524210208047140) (lf 1646737)) (node (lf 1532075) (lf 9150548926545760272430) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 9371927891819419615318) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 7010456379322219577356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 3244417) (lf 7969885255928744820796) (lf 1812127763)) (node (lf 3691421747) (lf 9371783759039157452854) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 1022424877485293588) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 6936768483318561112078) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 16912539772) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 9150566947541339553850) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584816600607743361050) (lf 1022420480512458788) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389500989) (lf 7305739396888977145876) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013854883) (lf 1117004865827602460) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 7896134317226884448332) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338081) (lf 1130524465500487742) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 8117315074638915878938) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 990876586591518746) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1135026961187029020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9371954907919625748556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811043) (lf 138003205521488) (lf 811043) (lf 811043))) (node (node (lf 42333143932939) (lf 3424613) (lf 7231979452087373643814) (lf 42333143932939)) (node (lf 103365905514636) (lf 9371783757939645825076) (lf 103365905514636) (lf 103365905514636)) (node (lf 51132727140421) (lf 9372081032898448162936) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 6936804511016068513804) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 11678048302) (lf 1044939574134685758) (lf 810731505810817156)) (node (lf 33538930286613) (lf 9298122883533751631926) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 1022435872735952918) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114357) (lf 891790797853736974) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477269) (lf 1026938371845161046) (lf 33537319477269) (lf 33537319477269)) (node (lf 833265998702641304) (lf 119860592590926) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398229021) (lf 1022438072832983078) (lf 51133398229021) (lf 51133398229021)) (node (lf 8523849825) (lf 891794096388620308) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1220741) (lf 3440955) (lf 7010591498306157215776) (lf 1220741)) (node (lf 1384489) (lf 8043600166933097791534) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 65427989127207) (lf 138003474006108) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9731956875) (lf 3482023) (lf 855780692532379696) (lf 9731956875)) (node (lf 105015240155303) (lf 8412643138097551884340) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523139655) (lf 137998105182220) (lf 44535523139655) (lf 44535523139655)) (node (lf 2089199) (lf 8117459182130410602508) (lf 2089199) (lf 2089199))) (node (node (lf 118209782145171) (lf 12483338298) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 126456320278586) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 124804905287706) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 8117261028144852451348) (lf 8121147481) (lf 8121147481))) (node (node (lf 10805764239) (lf 12080021532) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559963) (lf 123159664394326) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160135155916) (lf 1022425979412856888) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260681) (lf 8117360108436166410262) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 891800692518862880) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 136351119769646) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1026943867054456916) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757233557544) (lf 666609716033650700) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5436088337) (lf 3416479) (lf 855785090578890808) (lf 5436088337)) (node (lf 167129056133160) (lf 9371954894725486215220) (lf 167129056133160) (lf 167129056133160)) (node (lf 1071970524325265550) (lf 124804099981326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 6936651389728249266190) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 15033475168) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 1008908577555513402) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 124805307826208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904768684216) (lf 8117306064141126238228) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1297089471455625232) (lf 15033171996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932669026390) (lf 972880880249536572) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3326231) (lf 82469680971798) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7379454317793767374980) (lf 3227993) (lf 8117414159328276348964) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 9371927869829187059758) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 9150611998930776129622) (lf 6107521035) (lf 6107521035)) (node (lf 909421) (lf 6493974566855176880140) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 139647037456389) (lf 103360401899580) (lf 12013707411)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 972858890016981012) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6936804512115580141582) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 17046757502) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813337) (lf 9371972912422530613306) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 124805576261668) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 828743701605318676) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 55528894275619) (lf 963883575726948380) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 9298086866831360507980) (lf 17114325179) (lf 17114325179)) (node (lf 6510321745) (lf 1130512371275055172) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 7010591495007622332442) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 7969840201240773361690) (lf 286725)) (node (lf 11342749859) (lf 1144027563506122780) (lf 11342749859) (lf 11342749859)) (node (lf 4765294659) (lf 1035940071327039564) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1022438074846249028) (lf 6510288929) (lf 6510288929))) (node (node (lf 9597722763) (lf 3391835) (lf 8560262117887677497380) (lf 9597722763)) (node (lf 11879669901) (lf 9372062977818008420398) (lf 11879669901) (lf 11879669901)) (node (lf 13893198019) (lf 9372081014206750490710) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 720652911562194956) (lf 909411) (lf 909411))) (node (node (lf 12013756563) (lf 1089564) (lf 8117450202418946539582) (lf 12013756563)) (node (lf 12148170915) (lf 139650191573046) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076821) (lf 124804502634516) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 8117414147233648443406) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236565) (lf 1008919575289135182) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289750364184) (lf 13690896460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224362949183415074970) (lf 124805576376356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800687) (lf 7969840197942238478356) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1597579) (lf 3424567) (lf 6789140497428692369440) (lf 1597579)) (node (lf 127005338443943) (lf 1035953265466703900) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 1035941170838667342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 127558583386192) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3424615) (lf 990883183661285414) (lf 9731940491)) (node (lf 34637770743847) (lf 119858847760436) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947140) (lf 1022401787203895308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1126030763894587562) (lf 7231970430594467725324) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1237015) (lf 12080701492) (lf 990900775847329862) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 9150620988537844842550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 1130491477735243802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 6789077440436839301140) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537050976269) (lf 1008926172224684122) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 1130507971886301232) (lf 68725987057741) (lf 68725987057741)) (node (lf 211114555015264) (lf 990873288190951444) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 319495) (lf 3350935) (lf 846764696245076000) (lf 319495)) (node (lf 3288670245) (lf 9150422825756193669166) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9372062995410194464846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 639588118269378572) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13892968591) (lf 3506547) (lf 7231970454783723536440) (lf 13892968591)) (node (lf 105015105872015) (lf 1026919677798547508) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 1044959917515800588) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 972854491634925580) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 13691297868) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 7896125300132025040954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1022408385615937568) (lf 66526963769429) (lf 66526963769429)) (node (lf 8120901689) (lf 6789122476433113088020) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819062927) (lf 1135007169977434140) (lf 12819062927) (lf 12819062927)) (node (lf 105015911276699) (lf 139652339056726) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1022438074040942648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 846759198686937110) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3391829) (lf 87967239110688) (lf 1646727)) (node (lf 3154468899) (lf 8265069182209072152622) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 1135033558256894036) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 6936651388628737638412) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805715085) (lf 3359103) (lf 990893079400251448) (lf 10805715085)) (node (lf 11879702673) (lf 9298194940028278063156) (lf 11879702673) (lf 11879702673)) (node (lf 12396576851988690042896) (lf 1022407285298987028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 6936696425724523053070) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957927) (lf 8265105217603160948794) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1130524463487221792) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 6789194534027151147028) (lf 1007675) (lf 1007675))) (node (node (lf 1335331) (lf 17046683676) (lf 1335331) (lf 1335331)) (node (lf 138551150198964) (lf 136354877866086) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690051153) (lf 138001326522428) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211553) (lf 7010483408616565243930) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 855768596964950042) (lf 548875)) (node (lf 15369314469) (lf 138546787287068) (lf 15369314469) (lf 15369314469)) (node (lf 14161584323) (lf 8043744298613848326220) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 138001997496390) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10403045515) (lf 3539291) (lf 6936804525309719674918) (lf 10403045515)) (node (lf 11879620749) (lf 9371765743541136310324) (lf 11879620749) (lf 11879620749)) (node (lf 14698504331) (lf 9371981937213971415130) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 8560009903114404757516) (lf 811051) (lf 811051))) (node (node (lf 29139004497941) (lf 117656804573212) (lf 972881979022901310) (lf 29139004497941)) (node (lf 12282388627) (lf 8043708257722201391158) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1022420479572934678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 7969849201842958352398) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 123151745449989) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107974313) (lf 125358016593996) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555817037) (lf 1022421580158320678) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457101795695841518534718) (lf 855765298430066708) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 6936723457217891975200) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1135033558256893980) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1130524467245318232) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3359083) (lf 8117396151526836600880) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 136351522422836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1022408384273760268) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 846753702068322316) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238889312262) (lf 1144013270325116980) (lf 118753564754000) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 112162668904506) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1130506870898262042) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 6493947549655459119124) (lf 8523800679) (lf 8523800679))) (node (node (lf 85837127663781805736280084) (lf 1026943869403299936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 15033172052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995575837) (lf 1022438073504071728) (lf 51132995575837) (lf 51132995575837)) (node (lf 3416479) (lf 8117261029244364079126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3227975) (lf 8560136014899087638560) (lf 1368199)) (node (lf 7046897705) (lf 113261375242286) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 1026938369496236116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 6051198665889813790732) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731791) (lf 3424633) (lf 8117414170323392626744) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 8265105214304626065460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 1130507969604599822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927409) (lf 6789068429939049660430) (lf 16040927409) (lf 16040927409))) (node (node (lf 3825410069) (lf 1106004) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 927843783457488954) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 1022420480244023328) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 7305631310497920057364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 104464343318670) (lf 1116994970222805020) (lf 104464343318670) (lf 104464343318670)) (node (lf 9224227824150619963546) (lf 136354072559706) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 138001058086968) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 7969849206241004863510) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646725) (lf 3539285) (lf 7010510435711887654948) (lf 1646725)) (node (lf 3959775243) (lf 1144009971320127534) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 1144052852273938516) (lf 15638143177) (lf 15638143177)) (node (lf 15638241481) (lf 6493947545257412608012) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3473791) (lf 855787289602146364) (lf 1204243)) (node (lf 1450153) (lf 8043618185729653817398) (lf 1450153) (lf 1450153)) (node (lf 1728595) (lf 1022420479438716948) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 6789149494732342476814) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (node (lf 855785096552530086) (lf 9371909862027747311674) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357961290) (lf 1044959918857977888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 6936804515414115024916) (lf 2056379) (lf 2056379))) (node (node (lf 11476967587) (lf 1008918473160097820) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 124807321092158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 720660609083113498) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 8560145018799807512602) (lf 1204357)) (node (lf 56628540153895) (lf 1135024762163740700) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 8486484170782192386124) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 124807858077766) (lf 1859683) (lf 1859683))) (node (node (lf 13624369291) (lf 3514795) (lf 846767994779959334) (lf 13624369291)) (node (lf 96768433094796) (lf 7896044232040197341236) (lf 96768433094796) (lf 96768433094796)) (node (lf 51132458688581) (lf 9372081019704308629600) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056431) (lf 6936768482219049484300) (lf 2056431) (lf 2056431))) (node (node (lf 83418980732527781374738436) (lf 138547525812252) (lf 972881979425620030) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1144014369366638646) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1022425977131155478) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 882783597659455502) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 138547525812308) (lf 51129237069837) (lf 51129237069837)) (node (lf 136901614297241) (lf 139651667968076) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 124805710479398) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204511707326) (lf 8117450179329202356244) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 303109) (lf 3309881) (lf 792721500716531744) (lf 303109)) (node (lf 8486322021408760414342) (lf 9150395804158429397038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497987) (lf 9371909873022863589454) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099005867797004452) (lf 1044959922616074328) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9961593089371192508422) (lf 3506539) (lf 846773493277622320) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 8265060178308352278580) (lf 97318524510375) (lf 97318524510375)) (node (lf 990904631520952460) (lf 1022425976460066828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735087) (lf 8117423153333391573004) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429659287) (lf 927841587856785462) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 137999044706330) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797015) (lf 1135033558995271782) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124557991190806554) (lf 16912449620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218715) (lf 1022421581366280248) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 6936714444521079078934) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3440975) (lf 855771896439357472) (lf 598033)) (node (lf 15637749927) (lf 123156980039726) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1008926169741606996) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3219847) (lf 855785089639366712) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9150566944242804670516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 124804099866638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1949872) (lf 8117234003248553295886) (lf 1949872) (lf 1949872))) (node (node (lf 5973155865) (lf 14630469637) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 9298086856935755857978) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 1022424878290599968) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905574121656) (lf 720657310548230164) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1297054836503805968) (lf 688156) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33539064504349) (lf 126458870415456) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 1022425979681292348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 882787996645490710) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384601) (lf 3473751) (lf 8117396144929766834212) (lf 1384601)) (node (lf 1400971) (lf 9298122879135705120814) (lf 1400971) (lf 1400971)) (node (lf 6107537483) (lf 8486511197877514797142) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 693631313797922828) (lf 16712016073) (lf 16712016073))) (node (node (lf 5570224147) (lf 3277185) (lf 891816086621175868) (lf 5570224147)) (node (lf 3959857203) (lf 112162400469046) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1022425976996937748) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 792711605111881742) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 17046683653) (lf 12550627475) (lf 12550627475)) (node (lf 855784546461073558) (lf 9298140900131284402234) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825607806998102042) (lf 1022421580024102948) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389369917) (lf 828743700665794580) (lf 8389369917) (lf 8389369917))) (node (node (lf 12013887651) (lf 1135019264605519900) (lf 12013887651) (lf 12013887651)) (node (lf 12819325111) (lf 8043708269816829296716) (lf 12819325111) (lf 12819325111)) (node (lf 53332555800657) (lf 104460249186366) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227941) (lf 6936768489915630878746) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 84668704227354) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1144034160575987740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342723) (lf 9150611993433217990732) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876195) (lf 124809334456400) (lf 1876195) (lf 1876195))) (node (node (lf 42333143965709) (lf 3457381) (lf 7969849215037097885734) (lf 42333143965709)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 124805710831654) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 7010591487311040937996) (lf 1859755) (lf 1859755))) (node (node (lf 83572884127876) (lf 1008901982968873006) (lf 891820483728162884) (lf 83572884127876)) (node (lf 31339638464533) (lf 9371909859828724056118) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1022438071759241238) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 990869989521752078) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521685) (lf 1035945571099918422) (lf 51129505521685) (lf 51129505521685)) (node (lf 1116994424628740264) (lf 123159127523406) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605853) (lf 1130524463889874982) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523817057) (lf 990873288056635412) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1351813) (lf 3473723) (lf 8117396142730743578656) (lf 1351813)) (node (lf 2751782949) (lf 9297978763947629002798) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 9298167932724164952142) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1044959922884509788) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745239183) (lf 3359091) (lf 8117450194722365145136) (lf 11745239183)) (node (lf 97318524477583) (lf 9371873829932193398836) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784583) (lf 1022435872064864268) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958095) (lf 891789698342109196) (lf 1958095) (lf 1958095))) (node (node (lf 14429905047) (lf 12483354682) (lf 14429905047) (lf 14429905047)) (node (lf 134702591025317) (lf 136351925076026) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 137999044821018) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147449) (lf 693635712783958036) (lf 8121147449) (lf 8121147449))) (node (node (lf 12819112087) (lf 963869282075574300) (lf 12819112087) (lf 12819112087)) (node (lf 103916399648939) (lf 125358687682646) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295962) (lf 124806918438968) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3244369) (lf 8117459193125526880288) (lf 1106053)) (node (lf 12416589993) (lf 138550143057966) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1135030259721961556) (lf 5973352521) (lf 5973352521)) (node (lf 15638257893) (lf 8117234002149041668108) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436219409) (lf 3441021) (lf 8117450199120411656248) (lf 5436219409)) (node (lf 167129056133136) (lf 8486529193584326639668) (lf 167129056133136) (lf 167129056133136)) (node (lf 44535523156041) (lf 137998239514638) (lf 44535523156041) (lf 44535523156041)) (node (lf 974947) (lf 675618015739559950) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 15033491552) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 1026922976333430842) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 137999447359520) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056315) (lf 6494001592850987663380) (lf 2056315) (lf 2056315))) (node (node (lf 10625756950164750401552) (lf 15301640220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685107381) (lf 126459138850916) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357932669026382) (lf 990895278759051324) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3375389) (lf 990874387702579222) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3277145) (lf 8117423166527531106340) (lf 1138699)) (node (lf 12550758563) (lf 9371972905825460846638) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 9371972927815693402198) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 6789122472035066576908) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 98964972404764) (lf 8117540273311982485564) (lf 14161191059)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1022435872601735188) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8117396132835138928654) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 1008918475643289676) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 9298276008120105762874) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 137999715794980) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000128700) (lf 8560117993903508357140) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 55528894308389) (lf 981897974504865820) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819292335) (lf 963882476215369804) (lf 12819292335) (lf 12819292335)) (node (lf 53332555735073) (lf 124807723745348) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 8117396139432208695322) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 8117414153830718210074) (lf 155655)) (node (lf 12148056227) (lf 119852807913500) (lf 12148056227) (lf 12148056227)) (node (lf 5570617411) (lf 1117004865827668044) (lf 5570617411) (lf 5570617411)) (node (lf 6510223393) (lf 124807723860036) (lf 6510223393) (lf 6510223393))) (node (node (lf 10403029131) (lf 3440987) (lf 990882084283973668) (lf 10403029131)) (node (lf 11476967565) (lf 9372080992216517935150) (lf 11476967565) (lf 11476967565)) (node (lf 14698537163) (lf 9298167939321234718810) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 7969714092754625363980) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 1105948) (lf 882809986878046270) (lf 14161240211)) (node (lf 12148170899) (lf 8043699250522946633782) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1044959918052671508) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 846754801579950094) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 1135020364855738446) (lf 18143888236557) (lf 18143888236557)) (node (lf 94300641405253634983526424) (lf 117661435084876) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020317460381850) (lf 1044959919126413348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800671) (lf 8117414150532183326740) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1335443) (lf 3473719) (lf 6936714450018637217824) (lf 1335443)) (node (lf 127005875314855) (lf 1135032458745249820) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 1135020364117213262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 138004279394384) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112709673787531) (lf 3457383) (lf 990883183795601446) (lf 112709673787531)) (node (lf 25841409253391) (lf 123157382692916) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 1022405085738827788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 846753701128798220) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 927840488345157684) (lf 972886377472131142) (lf 10256632912558071889926)) (node (lf 93091568025196665124454420) (lf 9298194941127789690934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 1022408385213284378) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 6936651393026784149524) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237020685) (lf 1008926172358901850) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638710399003) (lf 139651802185806) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555702301) (lf 1022424879364341808) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3547567) (lf 7969840204539308245024) (lf 581639)) (node (lf 3825541157) (lf 9297996778346138517550) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 9372081009808703979598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 8117206980551277395980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 7305757431078695960632) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1116991671688134708) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 1130491476929937422) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 990868890144440332) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 13825515598) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 9150503897146556252218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 1130494776672829472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 6936696429023057936404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819030159) (lf 1144014369366392860) (lf 12819030159) (lf 12819030159)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1130524465097834552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 7969840199041750106134) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3424597) (lf 8117540257918819696672) (lf 1187973)) (node (lf 3959808043) (lf 9150512897748741242926) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1144040757645852756) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 8117243009348296425484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456909) (lf 3383707) (lf 1044936275599802424) (lf 11879456909)) (node (lf 1450159) (lf 9371981916323250487348) (lf 1450159) (lf 1450159)) (node (lf 12396644407632502292496) (lf 1022408384810631188) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 7305631307199385174030) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 16644087928) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 8412679170193105797178) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 87967574769696) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072827) (lf 6936768486617095995412) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 927853678659469340) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 1044959920737026108) (lf 6510338141) (lf 6510338141)) (node (lf 3244321) (lf 720660608143589402) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7969849208440028119066) (lf 286739)) (node (lf 15369412773) (lf 139646433132572) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 9150548943038434689100) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844512) (lf 1022435875957178438) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476787339) (lf 3277151) (lf 7010591501604692099110) (lf 11476787339)) (node (lf 12685025421) (lf 102266661453876) (lf 12685025421) (lf 12685025421)) (node (lf 8043708269824413548682) (lf 9298276025712291807322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 8117306059743079727116) (lf 614443) (lf 614443))) (node (node (lf 46731190542357) (lf 123154228576284) (lf 990896377800818750) (lf 46731190542357)) (node (lf 12550824099) (lf 9371873831031705026614) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 1130506870629826582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 8117423154432903200782) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 123154228576340) (lf 33537051025429) (lf 33537051025429)) (node (lf 101717107974297) (lf 126457528238156) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 1130507971215212582) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114808558) (lf 8117423157731438084116) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1089541) (lf 3211577) (lf 8117315077937450762272) (lf 1089541)) (node (lf 127005875364007) (lf 1144052852273938460) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990211) (lf 8412679181188222074958) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705812644005) (lf 118753900347480) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3391851) (lf 7010609521500759752752) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 138550545711156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960038027460) (lf 1022418279878557708) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449927759) (lf 8560136003903971360780) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777044238822162438) (lf 1144013269854748679) (lf 120952588042320) (lf 10256777044238822162438)) (node (lf 103915996995749) (lf 113262180548666) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 1022421579353014298) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 6789095454835348815892) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736280076) (lf 1035951068523839584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 15301640276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1130524464560963632) (lf 68725718556701) (lf 68725718556701)) (node (lf 3482023) (lf 6789122477532624715798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 3260743) (lf 855771895499833376) (lf 1630343)) (node (lf 11342766245) (lf 11677630510) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1117010363385823316) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 6493920523659648335884) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473615) (lf 3449251) (lf 846777891324133432) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 9371909858729212428340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 1022424877082640398) (lf 113813078204559) (lf 113813078204559)) (node (lf 1949928) (lf 6936642382528994508814) (lf 1949928) (lf 1949928))) (node (node (lf 5972893717) (lf 14362386518) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 8043708259921224646714) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 1130506871300915232) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 720657309608706068) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 104464343285902) (lf 1144016568389681180) (lf 104464343285902) (lf 104464343285902)) (node (lf 9224218816401005428890) (lf 138553095848026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 1044959920468590648) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293461) (lf 8117423158830949711894) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253521) (lf 3359063) (lf 8117315080136474017828) (lf 1253521)) (node (lf 1433771) (lf 8043744282121173909550) (lf 1433771) (lf 1433771)) (node (lf 1044953874296258756) (lf 8265123247394833252438) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241449) (lf 6789095450437302304780) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 3506559) (lf 8117450201319434911804) (lf 1543675923)) (node (lf 1450129) (lf 9150422830154240180278) (lf 1450129) (lf 1450129)) (node (lf 5839167571) (lf 1130506870495608852) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8117315068041846112270) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 16912523388) (lf 32437539397651) (lf 32437539397651)) (node (lf 855785096552530070) (lf 8265123232001670463546) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 104576584825608357357961242) (lf 1022408385884373028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7010591491709087449108) (lf 2072701) (lf 2072701))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338129) (lf 138001460625470) (lf 6510338129) (lf 6510338129)) (node (lf 3522851) (lf 8117306067439661121562) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8117450182627737239578) (lf 1335429)) (node (lf 56628003266595) (lf 1144031961552699420) (lf 56628003266595) (lf 56628003266595)) (node (lf 55530505150531) (lf 9298140910026889052236) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 138001997611078) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 8117414160427787976742) (lf 7453250302387237781643)) (node (lf 103365905563788) (lf 8412553066105004310580) (lf 103365905563788) (lf 103365905563788)) (node (lf 42336231399437) (lf 9298194966416557129828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 792710505600253964) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 139647037456412) (lf 990896377935134782) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 8265105215404137693238) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 124804636737558) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 882783598598979598) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 981902375571374166) (lf 51131384569883) (lf 51131384569883)) (node (lf 136901614280873) (lf 13825114190) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398294557) (lf 137999850012710) (lf 51133398294557) (lf 51133398294557)) (node (lf 140204511707326) (lf 882786897133862932) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 565253) (lf 3359035) (lf 8117360113933724549152) (lf 565253)) (node (lf 8486322024707362447494) (lf 9371756733043346669614) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118211393167559) (lf 8265123242996786741326) (lf 118211393167559) (lf 118211393167559)) (node (lf 1099004218327990436) (lf 120952923603036) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723237347941498886) (lf 3539307) (lf 7969849220534656024624) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 9371864822732938641460) (lf 105015240155307) (lf 105015240155307)) (node (lf 120960037978252) (lf 1130512367516958732) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449731119) (lf 855760901323079692) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159251) (lf 1135007170716205110) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761685827734) (lf 1022438072027676698) (lf 118761685827734) (lf 118761685827734)) (node (lf 7986667575) (lf 7305604288900155785236) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797007) (lf 1144040758250029158) (lf 10805797007) (lf 10805797007)) (node (lf 105016045559987) (lf 17046683732) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103053766861) (lf 1130507972423172152) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 6936723451720333836310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3457359) (lf 8117450185926272122912) (lf 598041)) (node (lf 11879653541) (lf 125356003328046) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1026940568519524436) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3375485) (lf 7969849224932702535736) (lf 5435957261)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 130855776895118) (lf 137998239399950) (lf 130855776895118) (lf 130855776895118)) (node (lf 1900720) (lf 666610816484802574) (lf 1900720) (lf 1900720))) (node (node (lf 10268893333) (lf 14630821978) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680279) (lf 9371873833230728282170) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930329) (lf 1022425977802244128) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905573990584) (lf 8560009907512451268628) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10625756950164750401552) (lf 14362001436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 124807186874428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 891795195900248086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646745) (lf 3178841) (lf 7010609514903689986084) (lf 1646745)) (node (lf 11745452195) (lf 9371909855430677545006) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 9298167937122211463254) (lf 6107553867) (lf 6107553867)) (node (lf 16712016041) (lf 8117261023746805940236) (lf 16712016041) (lf 16712016041))) (node (node (lf 10134659219) (lf 3309953) (lf 972880879511273532) (lf 10134659219)) (node (lf 3557187619) (lf 113261912113206) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 124804502519828) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 8117360104038119899150) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 17046741118) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1022424878559035428) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 7969822183543728963604) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8338730055520019054755) (lf 1144026463994478620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 8265069198701746569292) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321753) (lf 1044959920871243838) (lf 6510321753) (lf 6510321753)) (node (lf 3260709) (lf 8117360110635189665818) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 8117540254620284813338) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1026943867054456860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 9298194953222417596492) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 138003473989712) (lf 1892579) (lf 1892579))) (node (node (lf 9887580933094851559428) (lf 3506533) (lf 8117423167627042734118) (lf 9887580933094851559428)) (node (lf 34637904994343) (lf 113261777895476) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 124807187226684) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 8117396131735627300876) (lf 2056395) (lf 2056395))) (node (node (lf 810731505810817156) (lf 1008901983103090734) (lf 891820484667686980) (lf 810731505810817156)) (node (lf 33538661720085) (lf 9298140897932261146678) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 1130524462816133142) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549813) (lf 972855591146553358) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 1117010364392734806) (lf 33537319477261) (lf 33537319477261)) (node (lf 1116994424628740248) (lf 125358150811726) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332555767885) (lf 137999850127398) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389599329) (lf 81370169344020) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1613957) (lf 3506491) (lf 828750298675085344) (lf 1613957)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 9371954909019137376334) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13892722831) (lf 3391859) (lf 990888681219424304) (lf 13892722831)) (node (lf 105015240155279) (lf 963869282075836468) (lf 105015240155279) (lf 105015240155279)) (node (lf 61028331806791) (lf 1022438071088152588) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958063) (lf 990868890010124300) (lf 1958063) (lf 1958063))) (node (node (lf 7896026202252887867526) (lf 927843783054671877) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 138550948364346) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 1044959918455324698) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 8559982885914686996500) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12819112079) (lf 1026919677798285340) (lf 12819112079) (lf 12819112079)) (node (lf 103916399648923) (lf 126458199326806) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520908) (lf 138001057972280) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195149) (lf 8117396137233185439766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3260753) (lf 891800693458386976) (lf 1187975)) (node (lf 15637815465) (lf 139649654702126) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1144037459110920276) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 666609716973174796) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731956877) (lf 3473789) (lf 8117459206319666413624) (lf 9731956877)) (node (lf 1369121227842846736) (lf 9150611980239078457396) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750412365) (lf 1022401787740766228) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 6936669404126758780942) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 15301910628) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 1135009369000935482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 1022435873407041568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1024123) (lf 6936723450620822208532) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 15435874332) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021045) (lf 136354743648356) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932668993614) (lf 1022438074309378108) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3490077) (lf 6493974574551758274586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3293529) (lf 855774095462613028) (lf 1006739467)) (node (lf 12550758539) (lf 9298194936729743179822) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 9298194958719975735382) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 6936696424625011425292) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 98959536390151) (lf 972880879913992252) (lf 10403111059)) (node (lf 3959840803) (lf 123157516910646) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 990873288526495764) (lf 14698569923) (lf 14698569923)) (node (lf 1126034062429536434) (lf 7010609502809062080526) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 120409073868947) (lf 1008918475777507404) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 9372062984415078187066) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820241098) (lf 1022435873675477028) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104999932092) (lf 7010609506107596963860) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10773132748219717271556) (lf 1008919572671741980) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325175) (lf 981896874993287244) (lf 17114325175) (lf 17114325175)) (node (lf 6510321697) (lf 138001863278660) (lf 6510321697) (lf 6510321697)) (node (lf 3227943) (lf 828747000140202010) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 846761398649716762) (lf 155659)) (node (lf 15369281699) (lf 123151745450012) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 1135019264605585484) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1044959921273897028) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476770955) (lf 3473755) (lf 8117360117232259432486) (lf 11476770955)) (node (lf 12684976269) (lf 100067638165556) (lf 12684976269) (lf 12684976269)) (node (lf 13893197963) (lf 9371954915616207143002) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 8117288045344570212364) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 113258757996572) (lf 891817185193279550) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 9371864823832450269238) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 1022401787874983958) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 7305766415188206534670) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 1144027564110495822) (lf 33537319477275) (lf 33537319477275)) (node (lf 11511308765289750265880) (lf 119860458373196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 1022418281623388198) (lf 1810525) (lf 1810525)) (node (lf 8523735135) (lf 846758100114833428) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597587) (lf 3506487) (lf 8117306070738196004896) (lf 1597587)) (node (lf 100617059360931) (lf 1144039658134208540) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026932878448541828) (lf 1144027563506171982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280644) (lf 990910671921840216) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758472331) (lf 3539303) (lf 6936804530807277813808) (lf 13758472331)) (node (lf 34637770743823) (lf 125356405981236) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 7969840193544191967244) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 981883683873701940) (lf 990900775981645894) (lf 10256777027746147745798)) (node (lf 103916265447603) (lf 9371981917422762115126) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 1022418280818081818) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 8117243013746342936596) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 1135026961925505114) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064422427) (lf 14362001492) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 124806381568048) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 6936669408524805292054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3227973) (lf 8117414157129253093408) (lf 1171591)) (node (lf 7046766629) (lf 9371783754641110941742) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 981902372551442516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3252619) (lf 846777890384609336) (lf 1187857)) (node (lf 131404458745999) (lf 1144013269855010868) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 1022408384407977998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 6124985643284297842702) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 13825531982) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 9298077849736501100602) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 1022418281220735008) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 113643491687329514818043960) (lf 7010483405318030360596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87971266216078) (lf 12482723868) (lf 87971266216078) (lf 87971266216078)) (node (lf 9224227824150620029098) (lf 125358956118106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 101161714303032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 8117414151631694954518) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3473749) (lf 972865486751203360) (lf 1253509)) (node (lf 3154468875) (lf 9298086850338686091310) (lf 3154468875) (lf 3154468875)) (node (lf 14564270277) (lf 1135043453861691476) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 675616916227932172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879587985) (lf 3408255) (lf 855787288662622268) (lf 11879587985)) (node (lf 11879702697) (lf 9372062981116543303732) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632502259728) (lf 828743701940862996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 720654011073822734) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 16643981319) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 9150548933142830039098) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278219) (lf 124805307940896) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089211) (lf 7231916391796985692180) (lf 2089211) (lf 2089211))) (node (node (lf 87650737709102135901454371) (lf 112155823800348) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 139653412798566) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 1022424880303865918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7969714100451206758426) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8117423161029972967450) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 981902372551442460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 9298122895628379537484) (lf 14161600707) (lf 14161600707)) (node (lf 15101296800) (lf 1130522267014070342) (lf 15101296800) (lf 15101296800))) (node (node (lf 13624270987) (lf 3318163) (lf 8117396146029278461990) (lf 13624270987)) (node (lf 12684927117) (lf 7527109350565335220276) (lf 12684927117) (lf 12684927117)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 6936723446222775697420) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801187861) (lf 125353386082332) (lf 104459913527358) (lf 46732801187861)) (node (lf 12550824083) (lf 1008906378532257846) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 1130507970141470742) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 855762000834707470) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069845) (lf 123151745449991) (lf 51129237069845) (lf 51129237069845)) (node (lf 136901614297269) (lf 136353133035596) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555816989) (lf 1022424878693253158) (lf 53332555816989) (lf 53332555816989)) (node (lf 140204511707326) (lf 855765299369590804) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 106501) (lf 3227961) (lf 6789194540624220913696) (lf 106501)) (node (lf 6715398561535624495238) (lf 98967723868206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687948871) (lf 9150548944137946316878) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 124809066037336) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 43433863553039) (lf 3441003) (lf 846773492338098224) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 139650057355316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713499443340) (lf 1022421578413490188) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449927727) (lf 7231979437793722482700) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879251) (lf 12214902838) (lf 990910671586295896) (lf 118207768879251)) (node (lf 103915996995733) (lf 12482936890) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761685926086) (lf 1022424877887946778) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800631) (lf 6936669407425293664276) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663780156267462668) (lf 1035951068658057312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 15435874388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1022420481854636088) (lf 68725718491165) (lf 68725718491165)) (node (lf 3514795) (lf 6936696430122569564182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3457357) (lf 7969849211738563002400) (lf 204817)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1135024762163740756) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 6789068428839538032652) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957263) (lf 3539321) (lf 8560136028093227171896) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 8265123228703135580212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 1022425976594284558) (lf 131405532684431) (lf 131405532684431)) (node (lf 15973810352) (lf 7010429358823966933006) (lf 15973810352) (lf 15973810352))) (node (node (lf 3825475609) (lf 14362001415) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 8412643141396086767674) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 1022421579755667488) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 7969714097152671875092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 104463940632718) (lf 13690830876) (lf 104463940632718) (lf 104463940632718)) (node (lf 9224227823600260169882) (lf 139652607492186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 1022421581634715708) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 855766398881218582) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384593) (lf 3408215) (lf 8117360116132747804708) (lf 1384593)) (node (lf 1400995) (lf 8265105211006091182126) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6936669403027247153164) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3539327) (lf 882808887366418492) (lf 1812111379)) (node (lf 1466419) (lf 9297996782744185028662) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1022421578950361108) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 747675609777618958) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397643) (lf 16912449543) (lf 32437539397643) (lf 32437539397643)) (node (lf 828762948696850582) (lf 8412697184591615311930) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 1022418281489170468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566525) (lf 7231952420594004721684) (lf 8389566525) (lf 8389566525))) (node (node (lf 11476983971) (lf 1035940071326973980) (lf 11476983971) (lf 11476983971)) (node (lf 1432213954964701238) (lf 927853679062138956) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332689952801) (lf 972881979761164350) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 6936723453919357091866) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 8117459189826991996954) (lf 1138823)) (node (lf 56628540203047) (lf 1008926169741606940) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9298167931624653324364) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 124809065988176) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3391845) (lf 846767995719483430) (lf 1155085)) (node (lf 103365502861452) (lf 9150422829054728552500) (lf 103365502861452) (lf 103365502861452)) (node (lf 51132458688525) (lf 9371981942711529554020) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 8117360102938608271372) (lf 1958059) (lf 1958059))) (node (node (lf 99516071190675) (lf 11678031918) (lf 8560280146579838173246) (lf 99516071190675)) (node (lf 33538930286629) (lf 9150548930943806783542) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 137998776270870) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8117459183229922230286) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280857) (lf 117661569302606) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605901) (lf 1022435873809694758) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523849849) (lf 8117459186528457113620) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1155205) (lf 3391803) (lf 6936804522011184791584) (lf 1155205)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 9298140911126400680014) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 124809334472796) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 8117423173124600873008) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 7896134304032744914996) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 124803965648908) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 8117450174931155845132) (lf 1958119) (lf 1958119))) (node (node (lf 14429642899) (lf 1144014369970962486) (lf 14429642899) (lf 14429642899)) (node (lf 134702859493557) (lf 125356808634426) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211594469526) (lf 1130524463084568602) (lf 118211594469526) (lf 118211594469526)) (node (lf 2039929) (lf 693635711844433940) (lf 2039929) (lf 2039929))) (node (node (lf 12819112091) (lf 11677319196) (lf 12819112091) (lf 12819112091)) (node (lf 105016045559979) (lf 119861129461846) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218701) (lf 1022424879901212728) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 8117315072439892623382) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3178833) (lf 882793494203629600) (lf 598057)) (node (lf 12416524453) (lf 126455514972206) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1135026961187029076) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 7305577262904345001996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288604689) (lf 3391869) (lf 8117423177522647384120) (lf 3288604689)) (node (lf 1369121227842846736) (lf 8412724202890844700724) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 130855776862350) (lf 1022438071222370318) (lf 130855776862350) (lf 130855776862350)) (node (lf 958563) (lf 6124994650483552600078) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 14630838362) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 963872580610719802) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 1130512368859136032) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121530463204868280) (lf 7231862348601457147924) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297089471455658008) (lf 14630469660) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913153249393756520526) (lf 138001326407740) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293463) (lf 990874387568263190) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646761) (lf 3211609) (lf 7969840206738331500580) (lf 1646761)) (node (lf 12550791339) (lf 9298140893534214635566) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 9371954913417183887446) (lf 6107521091) (lf 6107521091)) (node (lf 9150634525732254580904) (lf 693631314737446924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 1089543) (lf 990895278289190972) (lf 10403094675)) (node (lf 3557187603) (lf 12214501430) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 137998642053140) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 792711606051405838) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 17046683655) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813353) (lf 9150611983537613340730) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439131) (lf 1022425978070679588) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 8117396136133673811988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 113255335444508) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9150512914241415659596) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 1022425980218163268) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309861) (lf 6936804518712649908250) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 990876586725834778) (lf 1204363)) (node (lf 127004935774371) (lf 1135030259721961500) (lf 127004935774371) (lf 127004935774371)) (node (lf 125907840344261) (lf 963883575726997582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 15234482256) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 855775194974240806) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 12080283700) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 124807858315334) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056363) (lf 828739303558807564) (lf 2056363) (lf 2056363))) (node (node (lf 98966046916740) (lf 1144009971924451374) (lf 107758448410692) (lf 98966046916740)) (node (lf 93091568025198314593337380) (lf 9371927874227233570870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 124804636852246) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 990869989656068110) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521677) (lf 1135024762902249558) (lf 51129505521677) (lf 51129505521677)) (node (lf 1116994424628641944) (lf 126457662455886) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725987057749) (lf 1022418282294476848) (lf 68725987057749) (lf 68725987057749)) (node (lf 1729451534465302624) (lf 8117540251321749930004) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 122887) (lf 3522875) (lf 7010609512704666730528) (lf 122887)) (node (lf 3825541159) (lf 7600896323561772761134) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9150611994532729618510) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 6789041407241773760524) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745222795) (lf 3424627) (lf 990888681353740336) (lf 11745222795)) (node (lf 131404458762415) (lf 981883680853753908) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 1130524462145044492) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 76972122832908) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 927843783054671879) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1022407286104293408) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 6051252713483388846100) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403111055) (lf 837769590141796380) (lf 10403111055) (lf 10403111055)) (node (lf 103916399583387) (lf 136353804124246) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944780) (lf 972878681226281016) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162383) (lf 7010609507207108591638) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3293521) (lf 972865486348484640) (lf 1253511)) (node (lf 15637881001) (lf 9298077843139431333934) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1117018059967332436) (lf 7047159881) (lf 7047159881)) (node (lf 16712016103) (lf 8559955859918876213260) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715087) (lf 3506557) (lf 990893079265935416) (lf 10805715087)) (node (lf 167129056083984) (lf 9298185932829023305780) (lf 167129056083984) (lf 167129056083984)) (node (lf 44535523155985) (lf 1022405086275698708) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 8117261024846317568014) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 1144016568389894202) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843141784) (lf 1130522264463933472) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1040507) (lf 7010510426915794632724) (lf 1040507) (lf 1040507))) (node (node (lf 15100813457) (lf 16643981340) (lf 15100813457) (lf 15100813457)) (node (lf 16980091067) (lf 138553766936676) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 1130524465366270012) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 6789122479731647971354) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3342681) (lf 8117450188125295378468) (lf 1812045835)) (node (lf 11879669925) (lf 9371981913024715604014) (lf 11879669925) (lf 11879669925)) (node (lf 14698520779) (lf 9298276023513268551766) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 7010483400919983849484) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 98965106622492) (lf 8560262131081817030716) (lf 12013723795)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1022438071625023508) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 7305757407988951777294) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868939) (lf 981897977390645326) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136281) (lf 9372080998813587701818) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241050) (lf 1022438072698765348) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1139548161054572732) (lf 7231970434992514236436) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773348921001831055364) (lf 1026933971449659420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325167) (lf 1008918473160163404) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 1022435875822960708) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 7010609509406131847194) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p36771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59494ac0e700f149be37a83e507d20dac580493587d20fac51d48838b8e0124023804b009a25044d9836f09a61aac3958935130a0fa423a878b11ce2364441926f13254a4e4b880788ad31d9c4bc872b0d561da44ab876b12761d6c48c83eb04ca4a441c7892307aa0bcc1d5883b107220fc45c88cd108a22c445f88ef0d1e1b9c2b4878aa5231d9c4bc876b127624641f584011262085c6c6495f8d26257c6f1c6690d99257e945869312be378c12d86750d9d4a2e34992818ce61b326f1d28b2501257e948895f0dd21d545ef87690ece2f845e3928d0a962eec2e88de2a5234a449494a2587aa2892949c76b166d4a465ef83d713b54a2e948866925154a46374875102ce1d4a945c76717be4a440b1816725154a4637487550aaa1d9c946cbe10f322f42943c8610a1949c64d489ab00f1257e37492870ea619cc33a875524e22f7c349928d0f322f444ae855512be4a3e17686d2a51b1d9c5f0528b97c21e643088bd0a50f4a1c93a867304be49c4940c6930da60bb494052878ed64a1a942c7670ed6100494252898fe21ed2943c39707c54a1611a8d8ca507451c410528192ba257e4af8078a4ff012c8c08231072600548cd47b980b21ee443d5279a4f21eda93ec4e924f721e493cc8c710b549de1768078a4eb1a4c3665273808e0b4a3f9c8c70fe549c637886930dd219a436782890c6549be27785890ad549b64759253248d49ae0b3807891131cb42e884f50ada2224449883d11da0ebc343878aa4d31bcc933c54b0a6149962e98c30a4c70b94930c6bd059d497e1d792570ae5497627b840f0885496e12181fca4b30c3c18691f6a4af20fc422888a8f1f1d9c35f878e90e32334438517d8ec605c42cc917ca4ab211441f5253917222928efc68f23be20ea8edc76307d2476a928c4410c95493e8b188d4a49b13d42e1856aa48b1dac922524ba3e61a8a8f2c61723c9492634c86f70b05491e217863ca48b0f1c377877aa48706240cd8f30a483096c1d0523f88f612b289dc46900f144e63b59139079a44ec186830f23f948f63dc8058a2731dac350827b04fa44e291dc8c7105d20ce4478832a47313d429152378c8e19da91ac13100f148ce35e86d2a46322c4347522f8d721e32916c485242148ae35e82caa3f31dac37d830d061e47e42c248d789fa00aa3d5c7ab11ad48a618387aca44f09dc351522581861352911c8e5110148863b5827d02fe0f3290fc4412269487635d86cc8f271ae43c9521b8d7646828eec76b060e47722adc76b060e0fcc1e445578aae01d42ad52198ed60fe43c952178ed60fe43c852158ed605ec456521382760dca8dfc183237d484635d86a2a41f121c241802aa41b1104268520b8c2e1902904c61d0d821104328520788f64682902c253049a18ca901c61d0c4208c23d8c7b111561a3a900c7750d1e235447288aa8f5f1ebc44451ff91b2220a8fec48b23f147ee049817d23f3122401551f7890211f40155161a2c2220a8fac3df052147a68f488e8a3e7187c310802a909f22e442751f18b6e1df28f7c4ef0b2215aa8f6c0c304ee0fdc16747ad82760db2261c617106e20ec3d587ad100a228445882b1098619028f5c6fb0a6d130e261868ea3d3233445151e784ca0aaa1cec39d0d1d47962178640a3c7229445c8872a3c31a3c44391df917222c28eec3f3078d456e8ad878aa3b70be41d551d984ca0be41d951d789ee475609d8536a3a7059c1d051d189ee14da8e7c88111ca23528e6c8b9100d472e025822f0d8646128e4c38700b220c43dcc8b70f71471e2038444a38b00ec12681e9041d0d2e1b3839886830d04377834aa387039c0f051c18096093c15c822ea37f0524077811103ae1f2446987e2a37b13dc2bf51bb81a2074a8dcc0fb01f21bf28dbc301078d46d602f82e5046146ce17f836ca36300e438c8120a35f1bec29751ad8072057c03c518f8c8e11948c751ab8c3a192435151a9809a103423d8442a34f093c1268290a34b35542278d58a347118425651a18ed609c4351519f8d82467623d86a28003002c00085050831463e025918ea337012c1288078823303dc08c519984920e028cbc0f702be04628cac7690156464e136919188fe1a8a8c3d18705ad463e1198029088d4636026846500f1462e1cf83990e320d228c4c3330731461e40687f191a61fc28c2c24d009607a4119518385724606025824f046945fe3ae8835107a1ec43d788d5111215b42b786d90cfe1dd28bec3b122f71b942b851798eca1c6c3bd51778e161d7c39684ed22eb45cc3ba88d50f6220d445d83ab0d161b9a8b9c67b0d021b9c1d59171917e233441c516f81ea047a8a6c769229945b60368558a2d7214434787af116545a6276853b0a41459e36484d8a2cb05d40bc802aa28713dc3b491430b0a1224222516391ca20d28b0c7ab11cd457e09d81cea26f44dc2c2515d887600aa8add149075d456609d8530a2af0c041a451558c2a167435384170a220c6c315515383920af40e351518c3618c28a7c7d3118e1f0a8a6c4850af9452e3b49142a293239c8a3c8d9106d451617983aaa2871214456c4f70b090e7646c88ac87370e74039839aa2831d8427785930ad544fe20384610e2e109289ec8e511c544ee2c186fb079944e62c1913789fa13fc01551358c3a1b0c1168650a2671724238842f098d) (ReplayFast.packedGroup 6 0x38823d0c3eb1bd9015e945895f0c2a49d444186930da615a425c81d70a72197c33a86530ed21d9c34e860500ae038403c85510aaa4aac5dc8b9b17b22f145e984f50d56250421584d080af0364302928b12be185493a88830e121a4c36985690972075c6e5814f0d4a197c329869d0e6e07643f287e70fd2231c45b888f105e217447a84e70f42015c2278455070e189c397889511ca227c67b84d5173d33de355863c8f9f16fc30741d789721ba494592750cea1a4c369895f110615a44b186230d3a1d543e781d701c2184494d47cf8c0a180c70c41d780f20e5c0ac813f235a380470c8cf71a2e03b46eb87cf03ad375e3b5819907c6375a3e7c0410fc223443e781270a323882700c079027e036494f84e589ce139422d844f08aa123c7078e01080e108a950c4e7253f076442e88b70fcd1ede46387b700b14a262739279a4f201626e5c6750e9e36f4302928900f203843b3869d0d264a6c2a58dcb09aa2e926e5c69d0d2613543b48b99172e17446e5529b89aa2e6a944cdbd0c0a15442aa92ab1b9538c602c928903f912f644c88cd11b512e625b928b24ea1a4c369895f110615a425c84bd1aaf197c8e38dfd0dd219d44b18d5b0892144c22280290ece1bd43b587371aae36746ca80431c621d5470c81510c06115c2a3887511a21f3c94d929f0266057c68b92ad19ed4a6e1a683670256345a718c6750e9e152c94d4d9d857208c26abcd5b0a261cdc6ab8cd50196367470c8df98a5a07326cec1510c06115c95c4d578de6355a25ed28b096e49d432f895f110615a425c84490d261b4c33a86f3097a355e07080790aa221e60998530897b4a2c4af861524ea220c34986d30ad212e433a84b70cbe112422284bd10f21814014842b0dd219d44b1865f0de6355c3aa85310c22056409d807904660ba46ce8a5317a6085c57e4d578ca61da43b38df890f312dc32f84490c0a10ac374867512c6194c3b487670de61dac2608d5710f21d9c29681c10c22332c70ac78917b1355e0e381cb026604ec94f48799bf214c225ec8790979258e94b92910ea921e637986e90982258c3aa85312522056443c4963a52e154443cd2a1198912f637484bd0eaa4a5c6b444bda52235a225cc95f24ea220c2b486930da61a9432f86750c2a4a2c374887909721d5494884bd0976258c6b44d0d90ea334646887ce92c71ba43aa84bd0976113c30280d905da38c4374875500f205641cb813f0ed61cdc95b8547085e146c4b183e31a1912f694880450e6e38646ad845102a2180c6ab8079235a056467b8d170a36151c43a88d10f9e4ab225cc65f0cea1da43ad876b252e33442a5855100f203841748e15097e12f425c84bb198a181459a8bab14a62f148a0826523c138563b48d5b254e16ec70e4cd1896e334470a8c3d1c4138562aa80791aaf038466a84c51c41334694b84bb19a235a266dc55500f133463028cd1177210bc5e94cd1897612fc2aa807901c2336a43cc4b712be49d444185690d261b4c32f86750ca6185494587690ece382c43c92971aae18146fc92b50aaa01e40708cd1098238526fcc54b17a62f645e28bab0d5a1cac2e98475228218f465ad253110d21e6705895f24ea220c2b486930da619d4311928b0de61ba439b87551c1e17fc22d92911aae03640a892bb0a2614cc2a3815910f201e446380e510b632d4274849b091e10a46fc52bba51649d433a86930da6257c44185690dd21d5494884b70c224ad295cc547256f21e446392958fca0762948c1632529258e59c83d515520e5c93b45698d2615a436943578d5a1ccc92388a106ae22f646c88bd0dcd15a632f856912c524ce25f893292c7012437a804b06de258c17292908ad31c24352865f0c2a012c4b182e50ad1269e4d387d28f93234c3e452b5987a3852959c7bd0f694ac62c692b09823314c2d48c10a563165c2c98bfea55f14dc2ac52ad81da049a61ec767255a30ae61585c30b8a171c6194c2b985630f42e78c76985717442e98c2aa55b1da43b392ad190e30d661a85d518d94ab63b48767185231c663885c9187130a62e585cd18514aae3b4876725532f645e285d117714a9e2fe8bc50b262eaa441c69311061b4a952d2a5254e305c2c88c5aa54f16242c58c06a54b321460a859d18ad4a4e5f683eb14b54a164668822a4df1c44936c8cd117e1b9a932c8c710f1478e46887be934f231c3f2499f933e4994637499f8ba2175461b4883a4ea197c33a928b0ed61ba44418755133e269c02f839313660b949428be514b6085c58049b3967a0fa458049a78cea0bb4949499f8ece2fb24c2c3e716512506398852123c618f2441c76717da49d43a7865f0cea194c4af861525161da434e8693110615542a5899f1782269c396875b0d3a1a4c3b58047009601344a089b324de134c355878b24da26124d3c6930d3a1da44cf8bc100f203844d352a390b21ef646987bc934f1a7434984d5174611245f2842f1c29267e4d385d10ba6267c6188079253b038426a49a7934e31bc03c85d501c2135461b4883a4ea19d494587690d3a1a4c4418c85134e4a742e685cb186e31bc26a85512543038403c488397ae49d432f876b0b8e1a4c34e86f50eb61d3c441929da51649d433a929725394a7e03c82e908014a6e2a8929aa53b38843028d68a53701e42ac82e908024a6609d836ea52f)) (q (ReplayFast.packedGroup 6 0x12e402b870d0eba257448b89390d4a0f5441b877511aa239441a8d4507ca0fac24a48378d3200dc01e85870966250c2d48948900f11d48a04641892225ea02dc807055e18744b0891700b601a49018067007200ec1898641125e0e6410b8d8719ca0c6c6b64641807a12e44ae82af12da015c1f9869b0df20f3c0b5849712ea190438486a500b601a4901875d120632e43ba88d511ca484c0bd8881129a21544aa4825807200ec6758d71063636ba411c42f1c250abe01e84b90072016c00a803b00d2015c1578d090f02201c4ae89171272248430a86b304ca0fac417822f125e1004455872f05f2258410b909920d6189431f88a1114a236445c8837104a476c1ad83d106ea0d02403c92107b600e401d871922ad124e7ee8f41031639e2157c96d007a12e4033803900b6005401d80690626124c1178399115635046a8882312ba245c497896107da085c6a48641125e245c4b0821707da1cbc0de82ae8c8300dc01d83d104e20a5a157c6a50c2a258448b870d0d661d7401b803b04e20a4c16a890319721dd446e88d51172239440388a511c60abc320878b085613144a284d78d76135a6a8c78100ce0c4c034839900b6005411780390076100448b8939125e25841f582171a91208e033831300d20e6402d8015045e00e401d895d122e24bc4b083ed042e208c6a4d08d1ebe0c6c8354823925e245c4b0821705e21a9438683ed0e5e1acc3ae8037007609c4149829705aa0f441dc890319721dd446e88db117223344038823055e0d7c0568123038d351613291449157197c3114493807a12e46a0849312ba25b4352870d0eba245c49c83eb07aa099417983ab106a239446a87751972240a249c49300ae22aa6a0c0571a1348bc4ba4ce185021a8a455c05b002a01a41f988ab046222c632f8566892700f425c849312b9226e318821105aa0aaa3c9c6bb0da518c632f857b8d6e1b3a24bc3f50f25124e4b680570926125c2bd8631122e0fac49c46318d4a1854386875d006e00f448b89390d660f5413282f3075620d441d88e51172225446a88b10c6218aa2bdc057092a0ff44ba44978d4a1854386875d006e016c00a803b00d20c1c138829707a20fcc1e7816b092a240c0bd89550b361dd446e88db11aa22e446688e51136205c440862910aa194c4a692130f5a08c41ba86b70c9646ac18f846f22f512563c98974892725b435286150e1a1d7401b803d00ae12543c98975122e1acc2bd893907aa099417983eb075620d441d88e51172235445887750d1e161c23784b31286125c2498eae8af71a943ae803700b6005401d8069060e09c41e783c7052605ac1e8890319c2197c3658231234232e41b5846f0eea1d2c46a86fd11ca13ac2bd88810ae22552670c307078e0f441e7816b0d4a1d7402d801500d205ec4aa859b0eea2354472888110aa253490982310d6e192c8d5844108de25142e9856e90ab13d42e8856c8c7322e442a4495892a197c4b084950ca60f944b686a50c2a1c343ae8037007a245c35783f312720f5413282f30c720eaa65cc037007a161c2d784b5128522fe3ad8e7d03163f823adc183032e39ba24ac49512c2159e35b86cc892b0f944b686a50c2a1c343ae8037007a12542b38939122e0f5413282f307561abc31cc8351076239445c889511aa22c431386318eea1a3c2c3849308de12cc4a14567806e00ec13882970772240c65c80390c623d540c28f3c892b1d6c16a83e512da1a9430a870d0eba015c24a8939122e0f5413282f307561abc41a883b1072239445c88cd11aa201c45888bf0eea0aac34785870c7211bc37384eb0ace15f44aa4cc58a521bf224ac625006e00ec13882970772240c24a8cb9821e252224ac039007a18c47a481851e65124635387110c2a1d8c13282f3075620d441d88e51172225445886270d1e12542488cb6994f0c4437e482f8e3220ba4afc76304ca0f9c1d548f58c0e470a455c30704e20dcc0d983ce9033226c45c8818914700dc01d82e504da0a4a441c6970da521768e6883a90af45c4373482f807200ec17f882e90072394401482f871e0d1a3dfd2b300b11d6e01b803b0d9e1a5c1494631807200dc01e8e5f0c4a3952311c6b70c9915a62a587508973186c25c44e59146233442944b98e2e19a431843a79172226a02bc057006e00f493a865f0ca6257c34e84af12da1c2435286150ed21d9c3ad876b12aa25d449c896112861aac23985971292105c2778627112a226447288cd110222ac46d85710d1e0e9c3ba40578dd24a2c93a86750d261b4c4af88830ad2258c02b8d5b09721c2431184e50eaa49dc2a8855502c20b946708d490dea1ba43df834505120d1a3dfc7670ed61efc3cc8b3f155e0f5418d8d4d051235023dfc7690ece1d6c3b58bb917b22f1459a8bab14a62a9439684f50b260fac1ea82f322e9139632f86750ece1dac3a78d5f0bfe139403c81590726342417284011aa21d9c3b5927f1a8a0d645818a3707d62ba2272c0c701ca03842728ca7198a215c03e803f11a21efc05947e982b60dba0ebc5ed1ad1015e25c895f24ea220c2b486930da64a2c0eb8dcb00ae053c3f485f11c411fa633a87e90cea1a743498cd5019607643f088d10f7e20bc70584d51aad20be66a869d0d26011421584d31736155403c80e5197201f405947e981c201e42a885552556) (q (ReplayFast.packedGroup 6 0x1424434889ca58316e43bc52bf8b6a1de2468c4dd11a14af613283d70eea493c1d752bb8c72221a898c74122614ade27a859708e615aa95ac5b10af94ab634a878ca4031d7413283d724014a4638a8752a4bf13bc92dc4750ad54936284924790ca2212918c059241b204c16f51ef89ee15f28ecc4170c4d46d63528774a32b09941d951898d8a1e328bec4ed10a7214c4388520a2eb101c22351738f4a1ea244fc473113d0d5e30b835689871ad426151558d8248328a1c045256d44de02292b4a2671d8c92f4f338eba45d2707c71122a931f630d8c7c9283185c4a04d9d88e645f2444c7631111351603991b499ef1da489b48e5806e465233ec67d22e52366398924691a701348a148d18d5a44ca31fc6170c7d23363af8f32892f1d9c24b48cb8336383a3adc1990eb5231e3b18d44918b010495648c38c2e33da460c04b1b3922ee12d929090ab1d7c42a48b98ec2493245bc03324b50d2e0ac834a916b0f9c8ec489f8ec247ba090c0370241000622b8000912f095c8c443af8ec60eba313c6150c4d044601881108c7b185c31e41ff806607fa100c033040107f601981fc883300d420c40a1805e028204ec02f0139027e017809e8253010409441278082049a096c041025904ae020812a824b0104092411580620452058c03f016102d601f80b4816700fc05940b7807e02da10dc04304350876021821c8433010c10c41138062044a218c0450861218e46c88629127236444b47ed91ca1fb2436c8e5113d2136472886c903f239440f400f916e003a424c8b710911ffe45b87fe8feb22dc3fa4811916e20423e2c8b70f89212e45b884c908f231c42347fd918e1ff23e9c8c70fa52116463884a83cf21140f34829908a20a240ec84510391f7e42287de90d3224c4344851912621423eec8930fb922a645c9230913323344654817919a205a432c8cd10c9224646688989087210c448487f908621fa447c88f1151210644788409027223c4094801911e20023fbc88f0fed1e9e46987a68f4b23443d247f991a21fe2373c8c50dcd22ce46186e6915f230437347ed91761b9a347c8b50d1d1eee459868e8f6b22bc34741e78fda079a02cc7bb00b11ece3da80588f531ecc02c400f8f52003a3d3c7a7001d456e1f586b30ebe05c4132915a907f20fc42288ef0f150eae3b183aa87671d8c1d943ad8ec60eb21d8c76307611dd63ae87748f171d7c3c5456f8ec215ba2b9c7610ae515ae3b0856a8adb1d842b645718ec215c2314c6150c5118ae30a862aa51701349454c158c3e3052311c61d0c45015e3b28056a4bb013492e526384da498a917c767245d472e12691caa40b186c90251c7809a471a8fac27123e947b636491eca3e31d948f848ad8ed222b28dec769237946de3b591b6a32f00e48cb518f84a6463a08cc039023108be025822e8463012c1184233809608ca11bc04b046d111e0268446889701342254445809a1112221c04d0885112602684488f231d9c3c8478d8ece1e323cac7670f2908d602582348b031da42c0457f8ed215fa1e7c76b079d16163b485848afb1da42be45838ed2160a055c037015507d631081f48823187c208411f8072047a08dc0390235031602380c48ca31874328516f807245ba09ec0490279047601c811ca57300e409046338c3618ca327c61d0c9d193630e864c8c971874325420f8076083a211c03d0845108601e8420884f00f42134425807a1092214c03d08510f1e3b583c687931dac1e443cb8ed60f2a1e6c76b079918d630d86348eff1d943bf477d8eca1df23bdc7650ef51de63b28778a4a31d7492851458eba4512924c7692491480e0259202a27f00f489f47a58f4a003a95bc0db256b113c944408f811e1a8a7d2c4470c3e103c37e4e619cc23c840c58fa4a5671a6c13e827b0dfa4aae27c84fb00554a9e34d8699012a47ca31fc6ab0c7d4a6e8c28292a5171034222527f8dd61d4293ac04700960b32455c61d045a22aa928c7610ec62dca8d5c7170c3618cc3a982571bad45ee38b86690ea145c618383f3242545163b0875f191d442635d861d0cbe494279ecf3d2133013429a4f338d5e1cac3c54c7d8c421a6c107829298eb0bb43c94c3b8e561cb463e439187260e42618cc3b0b9a172c6184c3b9876175463a47e987261fa43ac4eb79e663ada846c53120d71bb43aa4f498d661aac53e4f3d8a6a14c420784449e6717342e38c369d6f30ec2e98c849d5f3acc7c6819720a1395624380c10129336e0b281e0982b118c233841093e7154c66d492f925e27cc60385951829383e0c181971ce9382e0ad81590ea938063778dd78ea21d4c0b383989b9715543084d6d8d7611ec26a4d5f8aa214d21c8c39100f1355e5f2842f178135466a8819b033e39726a8cfa3032e3b126a4c67507221d4a6a0ce7f1e8e06948284d099f3a3b5425f8f9899733c3c88784bf22112536024804b06e524be49785ab0b32315a497ca0b0b222862471cf93202a062c75b48a5872604c41b648818d764a0241bd13d112920d630b86af0e66085c31f482f8dda14ac3aa44958c3a22aa02dc8a300b50abe01b803d0969016e4b6875d007a12e401c803b055e1bac30e86f900b612544ae89171272258441b89210d4a1c244178349068e24bc1e8837507ce0be410b87330eea0d6c94288da892b016c157896d007a) (ReplayFast.packedGroup 6 0x11c0e7549582f6524e8fc948ca923522c1e6548f88fe16c42c0548d82f6522c1e751f98df647e2a45c6a104f609f467b548981ce336aa43c65b22a1516620b9458a90b1c549ca534da56e165c9a648d98c2e2362a41c7150ef552063629218a3f3161424591f8a8ff13dc297547d888214baa3dc22b06dd51e623884c6a8ef48540bd86a1079d467e30e919ea8eb104c313547388fe22b2a38c17b27c951be24284d0a8db04ec29a546b860e0f1aa34c65b0acd519e0ee854d0c21519639f8508a8c722a4457546183be1842a2fc54b0ea21d5412f853122b2382c1cc545d874e221aa2dd4570949516631384a328af214444e545588d210a2a29c2f10fd9514631c84c6a89f0dd429c8754a89b0bfc37e544b83d208baa24c30122ae0d0c0af811aa88f0e3c8d948a782c21562414c835042e229c414835ea88b19d402d8078a8871d2437e412f804a007c09793c4a88346e4a174101863607f207fc13d020203fc37e543f88f61b249b8543da85a1ea2a1dc505022b03b408a54398d2a12baa1bc4a90d4550d61818309073150ce186827b079950c6088838110661f32a17c15d023550b66688124a85700bc06a87a8a853190c2678444a84f1a8425840018002027aa12c74f08d618d433b542388ca191c8ce8444a84304940068218a83f058c0f0541d84ba1d62a0dc4650891506634a84b0912f058c44b541781c6336aa0ac2ff06d5504e09d91eb24255046361822d0c99503e3508290a81b1c743bf540b809e01443a28384a813040c04283bd0301501e92988aea80b040c37e540383da083aa00c111000e02729ffc0f702354ff63178424911b1f1444653fb810a02aa9fcc07d0166027c9fbc7bd0f814fd65ec93f39726168c5f653f18f2e1e6c5eb53ef82224eac09353ed8fee1f5a9f5c79d17d94fa65d08b9b0f362e9205ac07d01694f9e37c836ea7cb12142c2515da5564f14297813722b94f8e12a820ea7c3483c9d4513b807a44ea9efc62f08514f760618400a7b713dc29853d98ba2456a562c70f0e221c0c56250f5a1fa43d42f79044a7af215c46353d585f23cca9e9c0f102494f4606680cb20654f3e04080b29dc303640678ee0911f00c401a80331ead217e447885e8a07140c08953cd80b2223c32c53cb9c42146468b53c9a7922b9c3898c68a7931c143838ac6a78f210c3ec53c5a55614c2985c70d26154f0e37d8530a783041c01542ad84ca0ab28bac46122e94efe0f281fca77b00f401b84aea76b09c49da9394a777047c13893b2a7171dac9c553b982c24ae29dbc27107954ed637783cca73f0c1c9cf53b3861e0f329d8c53b021e13b428653af8d8208ac32853ad82224eae3e487d0a7531b0435153a78d661e2a9d2c81706414e8e38e83dd0ef54e3e0878320a71b091c91e43f5860e0fd49c6938ea7431a9c9b5539f87e209dc1e7539d88e612929cdc10f0a1d4e6638a8750a72f4acc1e3539587be1dea9c9c22d06e54e4606a84e925460282967c38f259d4e3e1fa8794a71b1a5c1e7538b860e1bf2989c53926254dde38c9376a713104c31a53878d821104325538585e249b29c1c68d07654e0630a926ca6ff0f5446352cf85fe4b3a9bec71d0ef54cce999877aa6f71c543aa5379861208c29bbc38f0ea94dd61368294a6e709b4167537184da1a8a9b7c5630b754db6277856ca6d7105c3155369841a0d229b3c4750d6a132a9b2c7190ea94d8e1de86fca6c3483c351535f901e48ec1c452d18e3e4b4299cc3d702e24ce29aed2b307994d6e23d9154a6131c5c98453598d1215aa9abc86310dd4d56041802aa6a705c444452f98e1a4be29a8c2f10e1a4d1a291c53d0a454d3e29e8508a69b1aa48e7534b841a18ca9a4c45d09c54d1e30b873324d94d163f688d4a68709fc1a053418f6e1f0a99fc07700e6158299ec2ef078d4bbe34592eea6770be41d65339a2fe0eb299bc0e3095d4cd61288234a6671bbc3ca8697078d492e0bf817d078a492a998c163073d4cbe1808344a5ef13b497b532d841a18d2995c06d0ac14ca62768508a64f09c41e3532586021bf2271d27909c54c8e13891b6a6430814148531f82c601e298ec10f1f294ad623f92b4a63716c430753198816108235fc6bf0f194c5e389926c908b211442d5315874e189a989c6530ea14c4638784ed0a12219c43083a7109a189c29086530856192a984c65d26114c3e3d7856ca613192c32786c3240a4c24117530d8d86192a985c10f07b2143c3ba886911bd4c260f48632a60f101c22153058d4e14ec38784ed0b3a105c28484a3109e219a981c70309ea14f497653018b6e1de297fc46b0c954bf62a986650ea14bee129822ea5f30f643ba52f78a7a148297ac71b0ef14bce23184650ea14bc63818626883f107c8a852ef8f5e22ca976c41724994bae38a929108d61d52900c47124014ba60138444a5cf059c2b052e584e20f32971c25b07314b8616782d104ea08ca96fc52110e2221296ec67f0ee94b6e13b83c6a5b3473c2b752d7a372047296ac05910260b728ecc65522631a9c8ec50e58e861cfc87250e1a2624382926c591249a227a969c5b70c1d4b461068342a39f473c3ba52cf8e320d12966c129259733443d452c98e364542963c47b09a14b1639888eb11d2494c43888c30a42194c29c87589173162c23988b88d8f1b1c3c652c38c4e)))) (q (q (ReplayFast.packedGroup 6 0x351432083e10d22186c30e89d917a22f4c32a8d3d19860a343674d3d832e06146828d3d2772465c6e644919a8a190439b83df07c20f4434886990c36187432994f30cee11a4369828d05ca12bc248879507ca2f445528bd3166a2e249de8a52a9eb36ec6db849b1959124630d861d17a22a945e98b3517b22e2452986ab07d61242a79c25d121953c600f80aaa9df050c09354df81ae48c2a6ac58f175137366e6873f0e8237026a2c6410e6e0f84348861b0c3a351494a94bf03c201d403986770d9937366e687431c6535163208737298632be348861b0c3a1b343698ca385d611ac33b49ad817a13522f9c9ad1ac217cc6ae49ad935a18042fd8e28935b386c2fb8e168c830f843208caf29a626b4a6b8ca308d6530a651c3e1195e52eca6989ad0c820f7c30d94c71a8a00dc01c890312ba328c2da89431292105ca684d4587c2535c32094bb0b0e32bca6986eb135a537c3aa8d450cea5352a76c3b129d71a342b854d587c226e430d89db0e220f7c4e382f30ec6241430e89dd0a72531c34c86130dd601e42a889d313aa1cc4276926d0fda22144308509082e273c95f89d70b86497c4e8879329970a342574d4587c21bac657864129a626b4a6b94df0eaa4ee4a748d4529aa2a7ca6594cea9d3186c31094e784b2083aa65c1970d22186c31086750da6083c14694cb063632b2a72c259052535161f086eb195e1904a6989ad29ae537c3aa93b91a8a5356a6a8cdea9c7491c2864d458dd652ec65783e10c82534c4d694d729be1d5429c86530b0e186c0878aa70e1e538c7058551154213b46a28a9b25871a9c20b92c29a8b0f8430e8aa90e620f7c54687630df2184c31086eb257e2a8c0b885c30ada2214438926d0a420be42178a87153a0dbc6a28792a9c7043c49194e18cea01e2a68d4d11aa5537e3a794c3a97a530aa6ec10f082e33c2651c939002600440c0895502e2348466e81971945536e2e184f50ad953660b88d3ca9af1a4436654d58c0a33d2a69c691251d53463028dfaa99718146bc54c78c36187c21254c39ab217fc6ae54c1853e4b524d6d295135952f630186051c2d23ee47d88ff00f132be65789dea77b1abc2484caf8c820f7c1f08cae9a9f0bac12f86ce995f0f443488b3b277a32bc3c68bea995f2aac30e8be307a21cac3558caf07ca353c3c588e7228e231c52c82e51219353e34c86f70b8e16145e54caf8d2252f4369828d05ca29641f58d4f1a5a061465754bd92ca1a4437c861b0c3a31f4a5f81e100ea01cc0ab815d0cee0db43678aff051a0fa46578d2d031633ba9decb3b12ca25a430e8be329722fac39593bd036e06d44c19263179629642e3915aa77b2cec4b28969277a52f44c18bcaa97b171c6b353bd8c3a2f8c395896512d21a442f889831796456c979c97b14b117ce2f98d58a5d700e4a6052af8df21874310836d06de0fec1184d859b0a341418d8dcca52b019403381e0a4e3057c95c464197aa1904a5e4fa59bae32f40cb8cfe9baf066c0cf8ca098fb531c0b1806503c130d671d818929851906320828d121926a63db92948c831a4494083e11352256c32049a992b201bc1768c7c8c8326a4a66864112b21a6c37c861d0c42375c3f48fa5046230d27d2d2910c82533437c8253186b0dac61a47e982ce01e412d87e89baf256430e86210dd649fc3aa825f072208c461ac61d17a6294c57e83eb042e362a4d6c6eb298e336c3aa49a98c820f8417286910d36186c14991c505951fa612b82928c830f94a6683e107a21a4434c88230c8201ac038807500ee4bac0f0834b06ea26b44d784d113521fa24d7c6eb25e526b637b854f0a6126a641186990dee246c2c2898382f205d48f948238d221a6437b861d0092011c02689af0a6e13644cb8823130525ee17286d29253095c10746418c82243634886d28fd3186c30e8d6713b22f445528bd30e220bcc39586ab0f1623a44738817228e0c840c183ac8c8325ec1f294cd0dd60f7c1f083d10d221a6437b86f90c3a188430f8765051a096c460834b0c821d446eb87e907f6243407084d5088a4aba48dc781185630d2486c3750c360e449388929121a246c38882f3118e20e440b8321021e2632320c25b06960f943c086910d321bdc37c861b0c3a1bac329874f0a620b941768fa5080213441c98391130249c449493bd12361ac4320497b87ca53343c083df07c20f4434c861b0c3a4a4432994d1299600dc4d689a91252228c355891b09224ef44bd54d18cea4a42a67cd471a7e0c6c66f54cd87be2cd2a65c6910da6187431086eb11820b94176840100f2382c9f354c99c2638bc28d8d1ea98f52fca0f421585ca1b3a0f3c263042a07e417a81e6a28712fc8a154c584be0e62a61cd3d1c76066c0cf8d051986530607b808523e552fe03780e701c631f2a5ed4b917b152ee3758778a9731a443c654b7911649541d654b588ea15ba411c5d510451b163628794a6971c7c9a54b638ba2171c5b14b6d96c2172c5b6523788ca48da3dcc7b90a89211622d85e7097610c442284e0a967212c43d54b182b614b409e54af82b614b4a56c4630ab948de1299236a957101c2124849909221eaa54c48509a9529e3f187c9022152961288232878f0c3413d83c6a947057408e54a18ca24bec325549f883a18d2a4ec1610231526e07284aea933038c25854978092) (q (ReplayFast.packedGroup 6 0x269c0ec551188d21092a87c465088d54368a8820eaa17059c3a7846b0ab9542607180aaaa0f101c2308420aa0b035424d809e9b0b20cc3eb41138282044c6c2550384a20e62a80c07d019202caa7fc6690d9d53f62318442a9f7020c06e80aa86c30d8437e54f987ee1fa2a7bc259231953d68a793cea9e7097c1d054dd81ee4752009c013003201e2188c1ed06215366008801700f146c68d8811a867746e408d432986760ca437e4c278f7a309aa63c8bd1142482aa5fc11d236346c48dc53fd8652083a958c25f0ced0226360864c810f021c04486a2944b11a49fe49c9853e02c24dec9c9144a26f2952c03701c601e2608c3e1281927a64f492a51822167c2d18bfc93d34ac4952492f925e52fca6385ad0b5227a2a63d4bf140a16bc5fe54bf8b36164c2cb89e6899b133426786a2a8bf146c093540181de0c6c08853e3805210f41184d7d847e35f2316c62d23894ef60148025084a01d408e538d80e201bc2128029041d4a5601981470082117c9c652798892112c0388023018947560b0811aa2db01c48b642018476079410049a984be095c3194113a756044a15bc0d71351023604682b70189469e15d8231004203128d2c08101610cf619e92708eb71d6c72381871ca107ee37581fb0ef544de148829701ca02aa709c893114137a604591f29b931a6c6e44dcd8092012c9f34d6f966a0fa457e4ce999b235bc6d7831d19d1334e0658cd29b930a5c67982949b83469c1194db98282361607681249b071be40de81b906e535f61a78380997732ec70384551c4535de18e93be9ae300ec01b82969a9f034468fc07f013933ce30d862127c533ae0aa80f50235338e0b88b3a99bb05740f04cd999b233ac18b8ce299b30c6418d8d70998700d40198d749977117422c8dfa996f07947184c4b989606640c38cdc989733ac0c18d28985b034406c8cb6984f1f24a0049ef93de19544f64bf1806200d46784bef802e017405548459c46180471947e981060312248c7d5024d07ee42281fb02ce0f8424886910d321bdc34d861d0c3e1bac9808641073623ec4c483a10aba018403487e90156020c26a844523a92af66a981831a5d1906348874f0d9907ee0fd8640956f22a441d83b0931301bc03683a091f701d403b83a083f71bac2488cc307c221140b191970bbe1a4434c861b0c3e1de498085b3084e49c43c688fb13122adc26881fb1c3e37ec67a8e090a0a145c6238c510ba6307a55bc61d0c3e111c03b89af0741262637b86eb28be45641cd41fb8c36187c213888f0d221e3434c86f709a214bc55b8abd17de33cc6bb814d03f6146468981bb037237a466787890982309a0fdc98903f52fbe25d8517183d2af630d861f084e223c6818e131b06053402281fb0a36347c0dc8cd9097e2e520fdc45b17f62af46258c1f03f6137c3dc4ab797de2adc70285051a052ade25d8517156d2fbe67985051bed2ade30d8ab717e227e4a6e8c2c91f7465c938861b0c3e109c44786910bbe1a6437b861d0c421bac70b8d7d1c5e37fc67d88fb0ea2517c12f86d305ca19cc1468231088e32ec6cb84d11c1a035424d823b097644dc5f7810d13c923ee3488d4e908b124437588fb108a330e3038778908b211447d849107c21bac9808d451b0a186c30f84271bfe33ec37587551952330c18d8dcd29d235f26c2cd450dd61d543a18cc29a8b057495c4d3f875a06ac3ee883c9a0b051c28c8cad824e34342a2484591f612442ef86910c36187c37587792602181c2138dc90eaa37043668db708ae36ec348861b0c3a1b4c146825d195a53d433b80d5272211940058db90a2e211247dc4910bbe0f8430d861d0c42187c37588fb1a8e4c042138db7006a535ca748d6f121a0a3412e82e51a0a32b41188dbb29ea1d540688d8708aa13a49dc80430476216c67481490f6d34166db80350c361874310828d04ba0b946568677046232bc6dd94f501a211346c38dc109d2010c11d815124f1328607b811e91f7328447d849107be0f8430d861f0dd61d043bc93010ea616cc2138d05023e03dc4ef8bdd16762f2c5c78bb102e2105c6974d058e82330e30d861f084e277c5ee8aab171e53745d84ca191f612441ef83e10c36187c3758d6b0ef24c042d984271c0e32846828ca91b0a0a3c66181971967273c4e9841713b532a654f8aa7082e2a6a650c6eb0ea64ee408f8dcd01ee277c59d94d9179531f68f180b091f731f41f084910d22186c30e94c711f619dc12e86d291f71bac3aa94e92772223c30f861d0a96111c2aa85df0d2219d4369928f051a23ec66f8ca119ea338c6798d03029e034412284bb226d23ee348869909a223ec69f8d79195235dc6c181970976274247dc14b0d221a642688245063623ec6a28cb3196e330425d8a9c9a8b065c6ac8d551aa6359c8d2849b01aa011425d84e298fb11ac320c61109230f8430d861d0c821cdc6a2849118fa4ef494a8d471ad652fc33b846b0e863572a5fc3e100e64ae424883e10c82351463e93bd252a35aca7494cf15494a5639b861b0c3a188494a94bf03c201d4039815d041e19dc6c28aa4a77b3514320861b0c3a474e5e9865517a1353e8e986cc98fb12441f08c7d0c821cdc8e98d4f1ad5474e30d861d04be19dc03a83a09a9f1cdc348873f1a9e474c6ae51978c3618844944d3d9b861d1471444918922) (ReplayFast.packedGroup 6 0x583692988d8801f003c3ea52358396072405d9234ac171424b04c8691165581e30b86ad1151581692b83aeac0713dc37e539d8b224e72b00c54d02d157fe09d81c8abfb0c2c01555fb8ae21a341d755f989da4d3aafbc6c9090a1a8aafac085030141060b895bc9eff41040cb8f7ea9db488c8b194ecabe71b2426855f1820a0602af7d0cb24e23e12aaed55d2b7957b60c18ffaabd720e4af4c5710d1249b2af3cffb19423ddaaf2c20d2ba6008c89b55e389de05c4af0d5d92b79577e0c5850eabbb1cc493648d7a91e4ad40bc817511ad55f6181957cabb714f428655d98ec62214445926d24aa1a2c1d9442188ce1082adec5912b79575e27785952bab11d42b8557d84de55f2ab1c26d081209b430d932d041a558a204c61b265a1024ae945238e4e148aae9d32d269611a421055d188f612c29b4c71f26d1573e2c8862aa70b1ca49c255cd9f0a3aa40cb9046ab97068c0d29046a7ff057c9ff55c984e20c041ed83cca6470f6c99155c788ea15caae2c06f00da0e7aae1d48b23f20f32ae0c3cf2b7f1a5c3ca4f699ed23fd40c58e96894f129c351462b8e1e105c31595bd89de56e2addcffb2076061474e4e5f8332067472f55b988e615c2adbc087015556d60cc819d1c9d56ce89b8085052d56c63f688948c57517431555af88f64892ad6c0ad0399102620486a2ab571a5425655a984b60e7aad3c46708494b6e7fc818f1ed93abead395a903363aba1f8c3f125b5563e1fb958e8c671c5c32e86329d5f56a40c78fdc9a833abc6a0819b033e394aad4cf2b03123d02ad3d0351ed2060c7fa55a59eee3fec0c58e9cab47013421f802aab430c1c3d69171295b094411852ff8aba52b497f559f8d2a1612acec4ef0ae1566e0248047039956662ae815b02ce0dc2902d2050461565e25a84b1007a47daacac76109de22f2ac9c07304a2046c1a35591860e0fcc1e751ed85ca47b2626c7230e5a3132912c6c92449367613b83f7079d1a3e239868f115249544438d9c8adf1ebc2b7532184de4c82ac7c277236d563605e84d6a92305eca48558b8d7a0b9436782910ca607dcac4c6a50e1218a2ac3c47f0b0147f637d830523fa1612ac2c20523ed560e2bf858109fe122c0155581845607d2abfc4fd091215f2abec20503e94ebe09d844122aa14dc9d784fb241d55ee23f92b50dee1a8aabcc6bb09a955de1388290aaeb09943578ab78ec62adaab9c655106955c635e826d05ca0b2c8e28290a8d709c4a35489b91361252221c4650885486e242921aa5b313dc95a459788e6165c96c5565804209bc89b524584e24912aa5c711107620e41d388170c521d0418f54c78c2e531aa22c67328894f8630e93e0a6bb1dac9ae53978ed64e5a925c76b2495106622b8418a863052ca1852b38ed64acaaa4c71f2ac9509622f954aa6531144aa44b6d8e164ca24e4c08113912d8e5b18b6c825f019c097533984be5092414c73310514bb62cd9338a49b13bc92650e58e1e4bb2870d0e521c146fe01891beaaab051caaa540182965002322c2530c89517e0a3945e9aef08ec6bb41e78c2a079a8d3c0e1234d4fe606493f8a877051ca1d4101848a0402a8bc2592a2d55462329550aadf0f74a06553b890254eaa7cc0dd29f14ff612b93fcaa2b094ca8a53bf84764efa6a7c1851a9d50a62329428a82b0e3ca0a48d98d5a23629dac3df276902d606480b4a7a3033c9e84ee181b63b8231fc72b0c7d23160a088c491871cac46148c1849e230245ac763116904860ae812098fb033416e8c7d1015512e126944aaadb05749ff54ab88c252aa3f4c0dd0fd155ae1fe86c4a65b1c7c996530788c24c1a8e5c1e92395471e23091c6aad31b2406182d2a5070c149415567832e3daaab2c20d265a12ac14b5563a6e2129c149537585ca4dd2ab0c3e126f9557e2e9856eaabb495c1d8555ba2c21e2aaacc46b0ac149ae12d926aaaaf22f4410835a867b057c19e551788d2545a19ec33d0675555628d80f1025152ce28b85e72aaa52cc2a255558a2e12ec21855538082051c3db408f8e2e18ca046c0e1018a023404755518c8e1112aa7c6bb0da155362a58534a7bf11a49ef450381de05340c78502aa97092c0a987b6aa93145c2f38546aa8f02148d0818094331a5c14847e790221f9a502cc85142e28142cf8a18aa8b1dec2e05543812602443515283860600aa8cec6bb233905f667b817d0055212617c835f25060eaa20cc84908314c963b59324a65316a4994554188e2128aa9fc71526014d1697c82f126890b4629a882f0a5d0b26168869705914b6e18392da81f7057408d93ff01f6160aa97c3d307593216a9785890b1e16345054c53942e314c2d68c84a91b1beca46553d84ba44ec256553b814e54e61398094aa6f54dc50385a913d554de2d785ad17fd449678e912b097e4492a9ac6ed0ea154ce21786551281044e0768112aa6306dc2c0552faa5e287c2c98a06aa5f166c2ca8c5a90f748f443d8546aa5b135c8ba950723521b0426a552ba85a20aaa94c4430112111a04fc07d013d549e039806f03c1027e064809eaa4b0a143515523806a115491e540588c601e2082c105280954860b394f2aa3f181c0b28560aa3b11aca8c551b8a2653baa8cc1652549191632286bd0461545e3178676909321242a255158c8e08caa53d4a703a9544e0b3839e934f))) (q (ReplayFast.packedGroup 6 0x4912999c7612446514c34487890ad54a6eb64897b27462f144ec84ef0ec21c9457e87290e0a1cdc552839b06f60bc40878db11eda1fb46a28ca1102a40e47fc8187064137be5e284ef0ec225ecb64872515fa1c14999878f07a20f745e989d9154a185c1bd82f1021e514c40a832092f72cd43928afd0f222f641f482f90ec65b2439487050e6e25ec2ab8bb909da14f46f7926d10725b344ec497bad92555c5e28b350f222f643928afd13b25ae417c870512f620e440b95b092f72764b5c8afd23b64a6c13286b712f6294ab67c47f0b6a47ba94dc9d92d722bf41f482f9075a476c0b5826104ca22b452996c324c60b9434a94fb25360b2ab66d6b90e4a2bf41f482f90ec61ca438296450fda2054ad856b987a20f4cb6655b1aac25b3aaabc79117b25ae42e88bb90ba62e6cb648b3509de1c9457e82f90ec61ca4382955717a64d6c9c38b890ca6196c5e886152b6244c2aabc3e92aae558455255578ec60be430b872906f6555c108821714a609b4ab456b9ad922cd43c884ef0e4a2bf45ec83e905f21ca438287372da6155c5dc853d2d7205c44ec56d389de1d8cb688b9b1be6565493688e7110a1e2c44f86ab17124d6c5e956d189de1ac43c588e723fe59ccb4183d10b0e1df2b67caa506f64e3a8ecc70523b15b369be8aa4ad97094c11a56c997ae1e443cb8bd8a71305ec8fc94768e4b1c9459a83f30e4a2cd4b3596b28e7b550c0c04725ad924e24277876113b22a940b8810f0b2a0f4cb58873d0e4a1c9caeb857117a62ee45cd846f22a95b26ab096b2ad8b0214a84562ba55614ca9c4d3892c562f14b6296b3166a5b1e1f9966aad8b5acc38289d92ac22a9408783d32d862e242d584172d3a294c1f588c7107620e41d3886522621cfc28856c388fe16d495f96bb8dda15f2a66c727250d4e26b5d96b317a25334b59871b13b20f449178bd92d86161cb628aa5021e4e24b4e8a52a7130bcc38283eb118e20e4432881706420c943a181f727121442b62c3e12d655b0e97a96b2ad775aec5e852878e0a13b429e87ed250d1ed635384730c2a1d7c38286b304ca1ed43d8873f112a44c2b60d26d2d7f22142b552478a1a491c2b556bda44a1a841675465882e519489856bba2f25acab5cc7631bde5764936857310724e0ab5bc27905a55aceb598bd6ad6b1ad423887b0ad671e5cb15d22f17b1585e1eb89d88e7711d4b15473989de1c1417996b1021e1ce439d850d2c2e0c82b58c4ef021e1c14179817107a61cf42b8868d0d12215c1d856af81860732b56c69705295aae37d95fd09121612b54c7e903955a9e20e8410ad4b0fc41e38230ad4709941d8473d85e61c14442888b0f5e219440b92550a1a0c841d8873d0d1622cab50c47f23dd469e12791a6aaeb185caba569f89ee4562b4ec6bd12f557f618495fcad3735c409b81c6ab1709b4ac55699a8aa1b426b8c6a10912122c6b8802aad2f1a54456569582f646f28a7d14f01655a4e19686fc943f16ac50f52ada55a47ba9b5c03b00720d22448c375082e1c14448886526d644c40fb874506820424288569188821b04a50515f87f6457a56bc41715ad5a3e2e89302a8b71a9c20b87650d7a0b94b30826d08de503c14a81f7012e516c9b5568d87f655c2b45d4550d995a262da877cad0f05ec6ce5685842e482ab41c5d324bd5a066508cf8ace71d8c8a39672acdf4924b378582911305c42ca888894c71acc53151938ed21af48c95161a2c2496ab3fc1cd0392022c0624a638d62298a913c6bd244d028603e80c9014159f635e9370acf7119429a56798fd2071ab0ac5310a6a1bcc37b84fb09f20134b0a567782e244ca1fec3fd0f2159d613883ceab830fe40bd95c0ace7591445e56718cb61b42b37c4fd09fe5856b0a86a2a69f104c9a7566d88f612bab35c3df28d54eb60768141275959a69658126abe3550caf85667834639a2b32d5a32941598e66d816500e21582a29c72928a5597e2c4965eacc307ec9b8442988ce10a28b5d16b2a81596e00781268f6b11cc2c884ef0c2a1a9c20b965b0f69578627795e08c6b00f401d8634acbf171492f50e589de4392973c8fb25cd576e27695daa94f060ca53452389da148ab2ec1e90525596e4328508acb316a42d689f4acaf04e427d8106acab084431155df840a0a4aadec30707e656440bb894d02e647ca9cec8d5244656f427788db10ca237442795df2739594e34c86fcac530be43859628aca30fcca4a564f88be21eab26c17b291d47f618191fc991729e41168c8aac971b043255649a5061bf2b23c70b0eba13b4aee56458d161b8c1d5562989da58a2b21c12304220dcaacec5932b3959063768756ac7f164c2d68a1aac7b11743db563b83163a1ab1cc653226158de20b9540ac6b05ecac8563386023672b18c6ef0ead58be2e7925eac5b11c445452018d521ad4900562b8d6a22a2b14c7351e65589e0b895d4abf7458c91184ef02e257eab12c04b009a1942b11c6a10525588610c87ff8ffe1f529eac72927a9575627795d4a5474a8c270561f83d20dbab0ec1e90461099e3468267094a00bc8b953ada75a0492a53c0ef0292529a287c031006a143a3f5c8430fd5577630b95dcac3746e408f5619890a1602653c0270052329ab0bc8691035585613c82750055584e2429224ac230fec9c9560f87f61eb2778c4c11de1) (q (ReplayFast.packedGroup 6 0x1ce41e989d713b6273ca2d87b5136d1ce64dc8a9b2bc62a8a24fc31f26fa1e6c24f83211755127e18f877d0e6e0d341cd917907d21e0417c83a323e216cc39c8a9f093e2e0c5d6837b075a3fdc353954b218207dc200826d2b651ce618f877d0b6647c43bd86ff0b0e1cdc1a6839b22f20fa43c082f90ec60e8c464837b218210044a9873913b6516c4e74953978e516c5c348c9954e2a6ca2d8952914316cc3be489384da1af417282ca8f4b10ac461467da4aa23bc41e87af09ea17443c586850ae50d765e6817113c10c7e1ae831f0f2e2eca24fc9d302e22ea21aec35d0eca0c7c1e883e90f021ca439b82f90ec60e8c1a6867d06260dec1cd81fb13a62ea40b883ad24aa23bcb7c8b950f260b94140828d080229348ce8e9b1b62434c35982651706127c347467daac22a7a251c17106ff1664adc435d8f360c7c1e883e90e520be4ab08a9f1756252c4a4837b0b664bd43bc957f175a1bb437796f32d764ad40b591650d422e0c1d686a71072552c94281f706b608440fa431f863e0f44382879707d21ca417c876306ba2f34277967311ce5be45d18793243a2784172865302e2222452d95e117825acc5c8935b17c90d7618f83d10f2e4fc439b83a30ed227841f1826917461aec2428793243a1344175828108ca55ec20495d90d4509a6382879727e20fa439482f90d6219f427586e109e613b427892b517822e442d5837f104209a429c874306ba048c298437f8ed20fa48a388932676476c0b582650b0a296c34a82e52ac61b3cb1c8bde84d32e444b7896b0e0a1ca417c88211142232455c8bdf082e09a432987410caa09ae1ad965517c909a635384710e521d8c3138747112a22741bf837d0f6221441358269094612943d284db285519f635887050f2e4fc41f4872905f21d8c33e967310422284473878b0baa2f0496c8b910b562ae45ef86150c32105c457873f26292ae63b4861b2696574c32d848917ca59f4aab8a5a863f0f8418f49bb82e257a218fd6fb0e6e0d341cd876507a20fa43c082f9074607ec18f86bb0f260b941408401233a1a8c242895306f636c44dd88392676231c4db817114a126ee382872905f21d8c40b926d2dc613bc4eb4953954626e45178a9b02e20994aae481f8e0a1ca417c876315710c7e18f8737069a0e6c38283e90e520be43b189bb06f65bfc28996c92dc6205440e881f22c60d741ad933b23b65914463804101e208440b8816f04c209a4373895314a213c43d286bd05ca0b343d3880b059606f43e8970329de40bab81c23d05b15b264eb96c913a15bfe1f496ff13a22e644448b96adff1c1439496c92dfe275c47488172dc526ee55196c915390c7e2d987790dde55fc97a8737069a0e6c38283e90e520be44dd92d923de46f421386a102d60eb441d8839074e205c942970306f65b8c18f835b120a240c0fb821103ea4592b81c70513722a9c54d8ca90b5644c43a090da93774bd41f489bb267605acb794ab9902e49b4276970293771c141f4872905f21d8c41c9255102e4a14477970313765b8c55c570393aa5b8c5505701888214dab7fc3e90d625b243c596fd8baa2edab7dc79b0641589e2ca9626adf31ac42e9878a93771c141f4872905f21d8c41c89bb06f60d6c10888990e0a13b429e95dd24da1d1c30a86530c46288a4ddd25511de20e455c89baade715fc3768778957313b493686150d065bcc55c56f78d625bce2ea878aadc71c1417c96e2addf152430856d38d665b4ab74c6950d9d5a6ea7d82cca81f22b4350940f052a0814a7d969aada71ac453356b38c2e501c41a560b8cc21adc21c864a8c33185420b960a85f7186417d87eca8cb13dc3b496e92da614ba4bdc15502791c963928afd064325ecb7783f92d665bbc3828bd90ebe5bdc5e284ef27462a941bd82f128ca0f444ec810f06422054a2986150c2e2f44a348bd2a8cb5accb778bd927462a9417896f7178a13bc3af87290e0a45e43be8bd10b0e1854a2993852b2a2254430888511425194b418b892de62e6ab7bd6b32dde5bd60bd93b4ad2f5a5c3c656f38d7625ecb7783f714a655cc5e9861d240d5bc61bd810f07a63daab77d22f12f61c94b76d69d080157ae9f88bd8abb3187433b4def8b2a5764af58deeadbb0994b6e56eb8d925982b74c61d2c055b9e8b188c6ad775aec3bc56e58d6e196c32556e386f65b8608783d30641384eab98e1323b15b7e3b583cd0df24672a32c70528c95b761d5924fa49e1dd2b38c6b72ce1193e329864eadb7205c18f55db8e0a576aa24c301069203dca2456d9821e3e8ab6bc43b08214e969d288daadab158429956d3860647f421f9164ada3085c41c928506b55ac62ca96b0ad9b23a43c556c987d20be42e996d0817702ec970535991b62354936922326b153ae27b858529d646f2ad8d4fb0525555e3948217106a1d041ad54eb88fe17029c4c5ad07ae58a2999c2c904a64b8294dc2652d6937be0b894eb076525ee392873712b2256c57e96c90eca25ec6f789d927462a941cd837b021e4a6c3c88bd907da294c9c496870aae2ee437786f90a7a586c7ba529bad9225ec1ef873712f637bc4ec872515fa4a6c552839b06f6043c7b68ca1023e0c3c1e4529b860205ec1e44def92f65b243928afd0e0a2f142778def17b24e8c552837b05e24a6c4ec8595021e4ccc40a832107a2) (ReplayFast.packedGroup 6 0x2aba07ccbcf041a2fb4ad88b3f27462ed427789e30b2a1d849c78705041a2fb4ad88b3f0e6e0d341cd95e9155e0bc413880f928a6205443083230a1a07dc2a191f5052e2f6407285b727f64ed207cc97912ea18546738be1023e328407c871b26b952ce3bb961aa71f56c459f820d07be2fb28fdc21717cd32d622894b2841b08344f1462b9b3a1be492c9226841b56c459f938f196a56145f386b70c3a2e4c2d786a912f225d41ed95c904e246840b595b303ee08341028be123f62f3c3158bb4abc710342465585996a4e3cad88b3f069a18dc1ed95c904e256cc0fb820d230a2f84af186552b12297444a886d2ae5552627a85cf24b532d6b1c938f2b622cfc3b5897912ea0f6c99195c904e205ec5e79655174a11d465a81b702ee05cc30791f3286e1a8cac28296996b56c459f93232b9205ec5e7816b04e20f6c35e86b714ba2f9c0db860f2a922f845da9573196a5672b2ac1c31ad957de03a81e0a71f58e49c785ad17694e3ead88b3f155e0f6417895e90e021ca49c795f717254e3e9c7964d179d4e3e1788bb507b21d749c784ef102a205c3f688db0cf64be2afbc6a92bee1dd2b1cc79d17b157de46d8817271e2ed2ad8c26b04d22ed2a5ac1710b1e1714a5a4d4f8d7a09b417295b08f7f1efc6a755e38d7a09b4172969b052956c6ad882ccabc3173c9a652278ed6489aae5c1972b9556f63b495f6a3231da48c849c9819a2722097c05f025d560639696f6a7431c3c9d054638eca59829fec69b2b7944c63879130a68b0c24ac0524587be49120f6c1ed27f94bbe8c6807921b7011c26b44098e1a4d12135d22f064258e41eb82692bc25964135870517261aa43ba88dd11b623541d3881722c65b8c4af8aaf081229726a8d67f01c20732467cd5120d23d4c0d28e88864348bc190481b85f25b444af4321abc21c1413487292c72436c19085430b422fb45c995612bd22abc08796e31036207443488cf0a221d1c20984170ca64b245f050db84d258e413595e125de2fb42d585b325ea55fc3bc84270e3a436c20b8be0a7ab0f4caf18aaea5df57841348b92a1b71cdc1a695e90736436a135c26b04d248bc5e7426bacaa0be439482690e0a578497784ef0ec61afc363879107ca4f541358771139e27744db847328c54bbe4f18b9307ae4bbab2ad22f2ca9477e13291df12bd5b26554956117c94bbe277876302e24104977955cacab09a43948bcf17da5954b5cd561155d4f5638284ef0b264f52b59c3e50759518e30b86af04ca518aaf4c37b155d4506277859326b21dd433d867f24da22148a055e1a45e5784af444b5896212d4a0c847d2a221b32af4d5e904d22fb413496c3179d59563b196b113c557a63b195e90e525ac4b1cc26913c557a691795e904d22abaaf4d5e9245e5782b16c885111649b492a868b076157863ce872504d21cdc4f1962d179e11fc96c85b1263612b4af08608ac5b09a439482f904d60f9cb4e8a5cabd348bc13495e3aac22fb2af0c46703ba1572a9ec6cd2a7a1b4aaecc2590681574e2c485a113ad56e65e6859513c1558e5e394691791555e38e9300aa97170c0b8936caa5f01140208524a8eb51d42d685a9139d51e62d0859d139d51d65c885ab13c1102635e8b930ed21c14172826d08122f8489886530da1503e20b940ea8b712148aa532b80e24caa8b5c47122d5503e26e9540a7df0dec517495f85f2257a9c1c0ed27dd0eae13283aaa6fb0b9420053619756171c5d4533b9732171c5cd531584de08ba8b0c40708452eb68a391ff1759085635e8214a05f1704b0c4e2d89ba51e24f6c6a90d4a27b26f7c6d1095a194ca3a4db18d764d82656c147195935c6021804106bd35960b8952e975b4e0c2b94ab98d5258b2553c6150d4e23263b186b304ca22a2448d6db1071207e102956484d705c4135449f8eca5baa134c49f0f2e09a45e683e90e520be44f0835d176609ae3b1870509de37ba134c2690f2e127c3cd8bd70e6e077413585b125b222d4304426b893e1e6c3cb8bd712da09a40ee81df04d60c7e24286bb0f26487426882eb231909ae1f48797093e1da44f0826b176622440b5879b17ae09a40ef81dd12e225b43c0872905f21d8c1d1834d17460c7c303881f178222b434a86990da61b3417282eb011a194c2008a5b00f2073c330812310522f9240fc7050baa5bdc276853d11d238b4936431f87d20c7c3cb849f13c209ac5d9889102d62e442d589710e5216042bf91bd0d42122c27f8bc1226e35c42ea96f7040a38d440f88e8916b23242ae4269893e1e6c3cb8bd7263627843c0873707460d34135889102d609a424286bb244a18442688401295e0722134c31f0f2e127c4f0879b17ae4c6c5d9826b112205ac394873705f20d345d188b523b609a41308265155a0e6c52d96f105ca33ac14a94fb038d22d65d1816b13c22e442d5876912e21e043b183a307a606340c38aad116a2f04456940f0d2a1a64172808d12a710040e548b58baa35949434891916a5a7452d426b8f2e127c5c88bb30b561c1418f83e90e520be441d8839074e494c40b92852dc62ab455c8bdf0d4e44c48ec88910ca609aa464c46b08ce56ac36647b5adf2174c8b0473984be1b5224fc31f07d21ca417c849f0f361ce4b5c89d88e7347c43be877b0b661c7439c8a9f07a6274a39cc77b0e3a1bfc3be858722f2))))) (q (q (q (ReplayFast.packedGroup 6 0x174438e8bc08f4b2d649768a4506aa174438e87a528ae29ca3d2c3550ba6503c277871d17462d1c2c887a4968f1c7438f8b908f4b56f41568655281e1bfc37687a4948b0ab4a0783550ba2174c27795bd0e3a1bfc3768a4516a62da4ad78b470b22384c59c86550f4b476496188950a7221b43d2852e9c271bfc376938728fa194c29c92c296b30ab45ac87972242503c1aa82ad2b7a1c74376896d179a174c2e88ba317821c7ca338b910e8e2c047098be528fa1104b7b938696b30ab43cb871d16792c3e5ac8269161d226635d84d086ab0ab43cb8354906f4a7c274474787e64c8a1aac71d17663f4ca7188370e3a56f41568bb31e922f0429e84ed1fa62f3438f8ba30d6254cc5f286b70d9a194c391875f0c2a1bfc3da925f07ca2214438889924da148c3a3812306aa0dd48d98b008e3f1c7c37586e908f61e4c8ce86bb09a20a0cb784fd38e3a0ab441b86ed1fa53d2638e8837055a1bb47a48fd3a56a4fc27a4c71d176620dc15695bd1fa62c041348b3d1e924c44a2bc3db2b1d4c465d18b01179a13bc39196fb29c61ed27a4c7232b5e4d6cb7d8a5b17ca3d243c591e92ae5448638e93f105593f4e38e82ad27e204ec41b871f0dd61ba4b6d94ab1fa64674b3686bb20af0a0c3694fd38e3a0ab4376915902765b6c215854d08c62ecc5e684ef12da1c8c3778ba329c611d4358813b0f6a15ac1f288870f5a484c31c919b0996077cad64837855a56f438e86ed28ae4bb45c88bb3160220dc5e690e52d1e14e48ac8bc0906f1c749768bb32b7a2e4420b86a728ae0ab4391871f106e2e8c3588fd3178214f4276953317ca1adca3a93109fa72ecc5c884171602144cb4f813b23ae52ac7e994750f364484392860720ae447c06c8143134e04aa41bc71d25da515cb7f8b3d16022ecc5c8897112da0ab4ade86ed229a161cb848bc102760884b808a5b17ca0fac466883723b15c2638e92ed176656f45c884170d4e0ab439186ff0a7a13b496186550d764c445f257058a724562a2bc2ad0f2e515c15695bd0e3a4bb4b828b912cc22f32b82d2ed055a09a438e9703967a5bfe0bd95c8adf70fb452d56898a861c92950c15101b24a82b30c89f21ca221c39f83a7226129f65338a7326b629f2b2ac43b09a128fe35886b3147d590e5c892d9178158e62429578a92311c455354578e3a2ecaa07c71d17664bb63cb82adacc20ab43cc922f2c71200ea2b940e855b1c649178beb055a5bfc38c96fb10060f949918b3b07d64806b4e8a5890071c644018ba10d622ec4ade96610d4a1d7430a86ff2b022efc96c8bcb0b2611d42e996f92d06201c36f872f110e0f4457f88a913be098497691dd1675200e38c95bd2cc21a9437f86ed0dd61ba435d943f240e5c0c4ef8a5916760fac95e81712d110ab638c8bb12caa221cb4e87192b7a2e3c20b96610d4a1d7430a86ff0dd6296435992010d7648743c9865305aa189c44a8803055a11bc24287b117960994b218b3aa4031c6452c8b8f2cc216a45d0968317965984ade86150e321bfc37789df24025242156c6b32342135459d80ad07d60ab2b2ad6552e0a0e9cade91310ca64e840fb8417109e5984352875d0c2a1c6436a970917421ac42388ab9094a098404b82e5052e29641ed88c916755c261d395bd2262194c90e570781ca4feaa48c96912ca2cec1ed9490ae0b1c645c75655acc21c64b2a56ff91d6239cb7d87ab2b7a598435287190dfe5bfcb818774acab595450485af18095c0e5d885ad13bd5bfe1d396612b7a1c641e887732dfe2ec45c789df27420f5c0fb8b3b2b9209c4ad956ff8e322ec48ff96610e321bb437586e913be0f5c59d8271233a2e84b419688adf71c645ea56f78a92563433192eeac8757248d0816b08de5672293d6430a4d1cee132873a900f201c2c991ceade352acb3656eb8cee1b52b71ca190da55b6e3768536ada312149f281bf2af15af63fa8830ad37105c8905689a56a2f2ab30c7190e3a2fa2b2cc5af240159562d485ad13e158e638c8bea897b16a489884bd0ee9528621e94a0ab7b1c6438f95bd17b957ce35e9190abd311fc2c254afa72652bc89a55bdab7a1c7c917879717c1579e21d8536aab71744aad8854ab7b1c7438f8bdeab732ecc4e995858b362ea2a71d5b90b5a164c4eb546d8cd21b52982c4dd08e24c12a10c4d1281b118c22353bb890a57ca9c7c59b2a914a1eb2f810f09de538a910c2752b7947d617887131179088609d86c901860fec8af81cd23ea48841138221250e4f14a368531012210d437d82cf11760db2943c16500f2118c26b522187f6504c9099569087609e4afe51f581861b2407396bca2cf008401281809b7f030c24291650876459a159c24f03de0acc1174cb7847632da3fec7d30ffa5082673c07d0161206637e81050aee0602394c7150ef10c8e0ae8118841b39ec0d28f4281f356c459f820d17da2ed49c780f923ea57a455782f106465a245c9432393c61c14087848f0ef61bbc38d922117c209c489b81f7064620649d040f9a71e08345f680f9281a03e44f18bb5179e16549c795b1167e1cdc1a6839b2bd22abc08795e71eee05ac9dd40f993c62ed45e785950ec21ca439b834d01f22f0c29e91f5073657a455782f1021e4a1c67393b91b7d47d61068bed2b624e8c59f40f9976a278c1068bed2b622cfc07c810f2746) (ReplayFast.packedGroup 6 0x2a940878f8d0f1232422adc3f3092e59ac2ad879913c1156e18383f328ee125cb35855b0f1f1e645e6455b860e0fcca3b813b288e125cb3582712b2205ac9cb936b0ab60f4427785c70ada222c3ef879911ee2ab45d187130f1d4e5e5d9879917554daea7195b8a2e725244e99155a9aa2eaa4a4d5d313b216545e2478f821e4a1c0d5c6030355156e008830707e62534914813b0ab647749cb89490dda1d34299449787e61e3c24b966b17d91e3e24b878e981f367494f8230931b00a41158444929305cc0bb801122e20fcc9148251077e09ecad196a48f1f00441f99229176a0c1c452917104a251dc3c7809917b2303c47bc3f324520c1c452801122e209444a68c75110201e23c7c3f324521e4409d9447155e1e3c8b8825100220c1c452809917b251dc5e7876d129a23dc5d2822122e64ffc4f185bb192123de386858d100e1a945f0917b13c614e4943478f87a251aa04cc13b2a9a152c8ac86ed0ea251848c6401191460042016c79b0e4a263200ac5a1250d00461f9801522e248a412882310f1e019c183801107420ab49b583dd12ca25d43cb896c80230fcca3583d12cd609c409d9447002a45c4914825104621e3c008816b060e51dc3b589551292240c4ba892112da538c8aa86ed005a18d44ae402d91ee00b404c86a512864be446a919f24463dfc4a2515587e604ec8b8922904a2480c9c5874d0a61004600a917107e648a41288307027636741e782310d42019400881cf22aa03129d2d3a50ee9538633994e0ab071bb404d557391b22ce278fd12d1e3e12fc893556589ee026aaafc6bb009a011c23d84d2aa83118c2685533aafe4594ac154f78cbe192aa57c03b29ed45ce09d83f32b224a7c13e95a125565c023eec5b302f65bca0fcc2072ac9026e024804d0a6d02660878ea311be1f740d78099013606ac46d886511ba0e9c38586a9082e12f49d0930b0a22091c22f81f909e213cc0a89172a8fb0c2437e480382f6570437d8802a8af25244a58078a80b0134a02540fa1d23acc0d18f8ca76722b434a87949acb0bcc6b242ab8d5e0aaa9bfc3e92c514da60878f92a62f0dac0e0836ea57711d4aa492bb09952eb60cb8ea08cfb174427a867d175a0ecc47393118d0e1e2a1bfc8d524460dfa97bc4f52b8d44863989120a5db0ab43b4869909165922799c7692ca6161240dc471154e23aa371c72b0f151b86399881a8db713bc98b46d78dc21b5c36d86e31e654b4630e861b0ced1eee30a86a708e21eea42ec6510c9a103422142ab87ce257c10b885d05552246179937f07aa1c34448529f861a09ec1e7529b88fa489a8f2c2ad06920d1412b9330a0733a6c7b681972071448635691e49fa712242084f7f88ea557a192c713021e0c927a4c11f19424eca751c5af0d524be2709c3db2b920c049b493ff25a132de042802a907f1da4b0146dd8dca1b741f5883f232932462ca96d899035a24648853b190131c60e4808b03993076156803b00720d1a607cbcf0b8a2e925fccc2b18e12dce07c8b0296db0ab41a1833d06912d663569532913b2cf41358b0090db010c65b48058d721b32401d59f0f291ec62d38a04855b48bc156886c8e3f1194222459d8d4e44c42ce88028e3b1d8c94d433788fe16c425642ad855a0cdc392879d0f61159e34b8355851a1b4a19bc7b10ace56f4352880506aa1bfc376871f113a1c745ac8b03174a0cdc3d788df0eea0f5c3a38b3e866f0d54377962f2c4e575c5e18b3f02d604ec1f9855b066e0db25acc6ed06aa159c95a8bce913b4ad4b1f471d86aa278a2b3c89d06aa2e4c402856706aa56f437f86ed0e3a16a44ba8b03178625e4b289705179e291627792c2913b0d5444e896f967e25ae1eb89e2913b56f4352856706aa1bfc25e8b92900b0d5407c82ac8e3b159cade9131113a21a420b8355055a1c7437f853d09da2db440292c290db0d545da45678ca6159c43648d38dd61ba43518283095d21e6376854d10f121b6ade82ad0caa0d545f348518e4e4bda190cb7f06422ca2402c5ab14591ec638e835517d91e9634a86cc8f0f3dfc7514719ad3e475c23188d2873b195446143558f4a0ab438e86ef0dda0d5424293e502f61e5c9f8896d167a09a4b6886bb2af22c0405e81c3036a13441b683730c220e34231919a86ab0ab438e93f10f4a503c1aa82ad0e4656f438e86ed256a51d41ce87970f0e2f945d18b910caa47643538417112a227443688510c7a12ecaa0439d86aa0ab438e839d0f2e2e8c2ea8bc0873b1c741aa87a50dda4ad4a079475055a144c3cb87870f122784b218ba32e0611c4a0795bd082e1a9c38e896f12d61e941aa875f055a185438c83130dfe1bbc376826916025a7cb828a4514b6232413288670f620e748b58511112a201426084db09be04349d08cb705612d1e1f583ed15d12c2e5858269169929f65b98a5f84d22c723d2c2ad0f2e1e92522c3fb295d1e961568a5f0f4a09a438e8a4516020ab4a0783550ba613bcade871d0dfe1bb4b82813b17461c7cb808b9117ca164432a92c2948b0d545228a5e8f4b1e949768a5f8e3a2f323d2d2ed16b20d5438e85d30ba21e945a38bf914fa297a5fcc3550ba2174c38e8bf92b5e2e8a5fccbf9181e3074061844109ad2d1e97683550ba61c745d18b47281e16443d292ed09de56f438e8e1317c92d1e9768355148b)) (q (ReplayFast.packedGroup 6 0x4641e68155104a492c5f68be1179e278c352859b081213bc5da415584262abc37c869b079a36bc4b78c1d11f104661098daf12de0e4c34886f70d361be430e86eb02aa342c08c8c1d06860d148c280f5038206ec0e291f31a523ccc6a58cc902be01ec0a780cb059a02c45238a7923c605c43f081d282330464557415f8df21bac60e8343068a0a2c60741558232084c6d783930df2186c30e86210dd60d4c6c48233230a094c1a18de50ea6057a08cc2131b5e0e4c30e862106260ddc0aa8d89046608dc1619183230a01cc6648da119d2326c08c8d289937020463e4155842636bc1bc83130c3618841a98d0b1956326c0398155041e3362655c313042636bc30d861d0c42187c07a8cd929d2083c6f280770c76374c09b8446993707040dd81c51a52352c66480cb234a478c3f081d3023a312a4b7c0490096333a2c1c58303f61e7e5578bed07b2278a2c1c1e704261be4375834514ba07ec5f6896f26e910166928d0706a6349a0f3c3930c3a188414d823703ce10043cf8d8a83cf0e4c14d869b0df210141e7890d079a1874310823723f634944f185831a8606f4663808103cd160e0c2828d195510164bc897511f1079e30e8be70e661abc4b989770c362f843108393053608dc6928c9b0426361c0fd95c90b062fb455788dd11b6238438482f103ce0de4929928506be4d1c90580f10a3a1014b2d45838c362f8434c86f703f657245f689e3155e1a9497c85870b36160c5e74ccf9a160d4c6c44321864231aa64fc07500ee0e7a4dac07500ee0e6222fcd551a8618ec6b5445988b2117c6ff49b18c3a1884a5249a1888a37da4b5c8f91b39084e10994d6926f0cd493848f982e605dc8f948f196e62faa3cfd1fb14b9145659f896b17d912f638784bc86af12bc2df42139c5e177c6eb874f0e6e18741c9862104be08cc3298ce507261a4434c86f70c3618740248047009a23e449b89b1136a134c2998987134210bc64f8e091b22333c7068d1308b6084c06785152aa60d5c47887090f3d33966eb86730e9e18741c9862104be08cc34895691b2e339494791ac99cb186c30f8ce52a224fac6c75569aad256b648682e514b955a61c99568a3f747ec5815569a9a6085c58154d38c3a2f9a9ccc79329f138be5ec93991bae1d3c30e83930c42097c11994d30d221a6c16986f70df21bacab4871f298606d4799852f1c5d567e073941ea9a74e646eb874f0d321bdc37c86eb29864894a6981b71e6638be5fc8e1f0bfe38baa6acb3f07ce2c0aa69c74f29861bdc0dd8530a7332f646eb93990e9e530c34886d31bae0e5c07381fb12f25112a3bc25f0dd6258c48653999bae1d3c30e83930c42097c119839902c62f649cc94cf28ee2972a67c393160551de30e91faa733365c3018d429baf187430d825f072619dc03a839e98bb11ac313c25d25a11276658849d1bf50e4e0fd897512f2535c3138c5d0726534ca704c5da9ae189c12f861d0c3619dc23286910d32317430d861d29ae189c12f867708d611945f586f71bae14bc5e14dd78c3a2f9c2178e0d0a7a2ed262ec4d1174925be4bc869b0df24bac1e6896e897b1a9425e46278c4e1a4462e93e7255e094c3684c5da8ee1be4375959f18b936ce129823098bb25d4a3b862729aa4ff41f14627a8ee48a431386eb0df20d0c8b78ce9155d189e9148db328ee4e641e8828d18ba0f6c8b78aaf299e278c6eb86990c362f845f686a50e124be446e83a70c4e104c2578b93097a2ed2ad0c46b25a1317637c947718ba30741f1559f99d60d1a6d9c61d0c4224346d9824f05ca08c26d9c90d24521be40dd836a9ae701c403792d099df35cc6d9831b19dd51de01d86f9121a0954172920328ee0daaa71c24901ae0b7aa6ac69b052149de01d825524ed52fe30e861f0a5a111aa3bc61d0c4223049148dcd0df21bac679828905160d1407a81c5262e4a9a62ecdcd0df20b94175828d240631741b553eb8a0a2ed29ccc65329ad48a637c861d0c420db446093e698bb1a6c37c829324520b94175836f18ba04d40e292a6a4531a6c14982e505d6480a8b8c0c109a944a612992028e3f187430f871e9bd3170c5e74c5d8df218743108231262d303e07a92a6940b0dac0dd836e8f7f35fc3128e028e8f354c6588d2f01a205243df455b81fa37a20d5c1ab17a9125e24b86050c0644a224bd0650bfe41820afcae715c2195457240998a964e62008c3f30f22026400893fd22e248a4128830728ee04ec3a383a1140a156cb5283d1077e519c0af41ab8e4a31720afc3a102be059c3b581ab181e2f3c4f18aaf176a2f642c7810f092e5a248ce85b91f3d06ae0b593c91556277c5e58bb117aa1c4c08784ef0b1e171c9b68885111621943ef81ab0a194f263cd8c56a50f4a1caf58bd4a50f4a1c5f4879917d54a1e9f893ea98af1c945d5427d84fa05dcac8455b80220c1c1f9894d245245c409d8167140a05dc0b9855a892f252447d83a102ce125c9e48c0f179e278c5578bd9174a5a249434c0f97d60e8447d948102ce3cf2502c3f32452057c0b3801122e20944183894d02760f3c607965704fa156a3d8c7b1190a28142d08c5691ef1c945ea455b8456568cb154497a9023cf204cc3f300220c1c452922922e2094404c830707e651dc00893fd2cd64dac09d94470ed62294a5f84970b764e5c2ad89d9178a) (q (ReplayFast.packedGroup 6 0x866128920305360b6a029c7d100a6025610e89b080a704240188d8f0086086404a8d110282014c05a87b31bf6035465886f901b603646d28d5304b60a2c1468163231502d6226861b0c3a1e7c6fd409589ce379c04a8cb10ff2339204ac7c109ce379c04a82dd1b4a1ea4226806b016a056410c95a90092363c02187fb00620a2c6ba81e50476086ca708e070c7637dc2318dff1bf605341b387b28ff31f0404a87e38192339a3d4c0b504b6056402480790376071401b8d53199a32c46778ce6816b187430f807101c203946668dfb196202d425b84bf13410b762738de705ba035c3d442dd9b1e08f404a880d05b91ea60dd8d52812b139c6f38d8f012a369414f8ce48f3f116c65d8dff0e9e4ac204ac4e71bce08643e0825b06960c4ca5c8119012a07140e08d53199a38146978cef279e1734a53465781b60b72273c3e50f3d0d9e06c80cf1aa606e466642198d2208641b383938726379a029c051047608f41208d751b4a381c144828b00a632c210cc34d0fa20862269c5130c3a187c28c851f1bfe50346fb445984b618743108233043b0da41a682199b723442109c04304821eca0edc0430082363c1b48d1080a704246e881a303b621643f1809700a6354c6e480e702c637ec37c861b0c3a1bac1c7834925623324a57846b05ca37dc6ff91290bfe139c25f8d831999076e6fd825b10ee1f8c37c80531aa6058c073918b2b5252bc39b874f1bee37fc9948e0480a70744a6881da8007000c029834d06a602546884053983a014a04ac1bb0372379c1098ccc80a70dd410886f90dd6014c3a98a0515fd01561c296bd03f9014e12e86eb00a601d4033805f12c64b42029c3750d221a640298219008e01346e68dfb199a134c4998df680a70dd404a80551aea079466180e700060a6c11f86910d3211942358dfb1bee37fc2ff8053196208740678ccd01061344062421d8086016443d928910020872029c0432856014c3fc887b25120876217821c8433097407386eb25a21d54a2288f50ef1025612e861d0c3e1bac22692d10eaa05946fd844f1bee543c2a591c280ab039c11f83750422010c01d8255051625ac658815d005e014c8e4844d08b201e49f3893080a703546fd40038ffe025460e86570006354c073815d00a9000e04a8657183a014c11f8043070e20ac41887f90432000c0f2923d1aea03441458cb08caf053c0a28d531a221a44702878d02321e2464e409580a61ffc01c823f00861a6434d8353069e34446f3804901ea47cc65581c5038202546a98ccd1a5e0a2c0a78cef234a330c9a040559bf60dd437c86eb0f520c4c66380d519620a2c146834280a70dd4108861b0c3a1bac60e84591a224f9c1a980531c0e1d4c59086571645014e1ba87ff08b234441a98c1d00aa014c22686910d321bac313875502c237ec3d4844f062637dc663929d0e3d116622686eb08b11ffe1ba86eb12d61ffc1a98d1117e2113422cc4591c0e189c3aa94bf1bf6113c6fb4bf186ea25ac3ff83531a220d3c6f38ccf1aa633bc6788d750636052c5f8823f008648f44188c1d071133be0658ce5838a333222cc44d08b2114c66cd4bf1bed333e1ba896b19561ffa4b5c6f90dd60a241a28cf28fff33c40a5823f1aea079418d82190ff220ac1c047a9847e33cc6ba81e504321fe441587a91aa61ffc4b58cf102960e024b5ccf31aea1ea46a987ff047e079410c87f9105645bc6888145183a0e123ffc31b0ffe057467847a99bf603640a78d7503ca330c11f804304321fe441587a91976333c1c347ff862633cc6ba831b19e207948b7811d1a2203ac1a9814512d61ffc0924c1d983a333e39b862708d61d0c6ff4cc9889a189c65d4cc79bf608fc0218385105620c43fc82190006079491e8d751976113c01d8255231a37da655c353069e344464ec1bb1bcd30763a08e06981f0a246e8819d013925ae11f8353043124ae6f3879f8d220e4e70287950f120462109c61d0c420a6c15482371b1d04660fd896b0f3e533c08c83930d3618743108213069e24ac6e08d88925725ac49581fb07c5084e0fd896b0f3e24ac10983e31b5d24ae4958a5d12ea1012495d4cf02320f9434d86f907ce2cfc4bc8975125525aea67811907ca084c34d86f9183a56b41f38b3f12f224ae47c83ce83cf1bac3a9875502c2538208cc3931606079c52e82e50231209634c94ca8b071874310824f046510164b5804b0d221a6c1fb927312d504661c985830d221a6c08c8cc70599046608c858319921be41098c0f12562abc6558b3f07263274412869b0d2249d437b86eb038607142028f33179e05c44f14cc98b061be41098c0f12561a6c348927512d532763298c9c92d71be44b5492b983a24aa655c21307261be43758cab068d331e0aa8c9c99571a6c34892750dee1be430e86210c3e461419f82cd059602fc0e281c32781327634886ce981f0c4c0fd81190b06303c64e816b062607ec08c869b0df20f3c1f14c9d86261a6c348858324ea07ec08c82130726187460782cb059e34b48c28a7919dd303e1fb83e2880b29e469682c3080929e601c86210c3e022c07b802a92df0ee41f148258d221a6c16581551be9160e0f38a5c83a70714083415f82ca23d20aac61d0c42094c11941198dd6079ca6985831b9e1dec1098daf12de327439986910d321a6c37c86130c36) (ReplayFast.packedGroup 6 0x1a642568e03000633c437580fb0ef224ba01dc00319e233ac10c8d2f000a00ec6a986071bfe37ec22d86910f1a0464702800319e205742ef86f70dd6344429884d3028e04a43ec887f2572014c2a38db70f2e0cd43bd8bc0843300ec6a981b71255014e6ff8dfb08b600142ef800319e21a443a1854719d6344410c86cc8077381401d81d10c22001201dc053000a177c0018cf123aa37ec01d80d9134d014e001805319e1087637b8049009a14ca10dc04726a9086630e861f0a26146ca878df6842724dc3bd41d58b1e27820aac0f523e5003630d861d13dd001634c86f71c0a0014701857d001a34bc2b281551962064c2f28a1682ab001434c8155095a53ea0e9cc6d141e169c6374155800633c4675800d000633c405b81c6801b1a6437b80050afa38140018cf10d2203dc006815519624bac0428049009a026c0c08d1109b248642698c2b132905560018cf1001a025c34c8005096633347018e050d2237ec26a849d0bc613045fa400d808e29e2002c0051bf638140018cf10dee1be437585e71bfe53740aa4005800633c40068d530dee074c69780f729ba37fc00281b30a622ee20e9c6f70df21bac0b581559e660252094c0f109a6049a05bc15d01c6078204ac1fb0b7500360018cf1001a014e0a18ceb1a2100367028dfb01b2000c67881d90fc21f946689265001a37fc8ea803b800633c407580f51a22134ca77400d9bf638140018cf108b60034269800501ea3442006c5452d12151a002ce05000633c401c86910d32187430f851309a6145c6888df70092112c8b891f280071a440298db70296003400280031b4a00ec6588037025202546a98abd01ae02146fd81551c0a17bc05b8de70f2a04640ec88230fca47cc91d80fd07020d4468841558bbe24ac05bc0031b4a02546a980d700a636dc0068005157a052c0e081d91a2238143f080ed09a63344a774095800636940298db7029624ac0db81bb037a34bc6888ccd1c0a03bc26980cd1bf6049c26094f480770034002818b032e34bc6a981b700a600340028003031634bc0cb8d530076363c6d28db70d221a6c37c8de705960dac14e834f146d00ee348869b0df2187431081b7036a06cc167836d046d000e006800500a636dc0a5861d0c42000c6588197012a354a001c0531b6e052c348861d0c4200ec0018d8f11820e4a01dc00d000a354c0cc828d1ba100360298db7021209241228da512d635d2002cdfb00a636dc0a580051a2203b401d8cb1025204443e5800d0fea036c05b8da51b1e48a42c1412980a636dc18d83191aea0a3c6e8403b800a344407680411bf6014c6db814b021200c406a800d02220c4c18d8d7512d653a46d28cbb2461003607680411bf6014c6db814b0062187430f87c70f96334491e844d1976113c6fb84470a2604a41a6835302aa363a002cdfb00a636dc0a5803103a607543e58367000a333401f87b30fe200ec6ba831b022200340fe40b58c42187c01b8cb6807737ec1b3803103a6014c6db814b000a333401f87b30f7a07543e580490c42187c01d80b506260444075800701de00ac6978085013a32c205ac053021225ac6d2803f1b6e052c018861b238a53046c740059bf60d9c0ea87cb03a601240298db7029600c430d82191b4a00146ba803b0ab634bc077811106260c648e294e91ba2363c703828f042632c43de80b4800b07543e58dfb06ce074c0298db7029600c418d8111000a0034718421980a636dc084896b1aea50040df8d2e83ab37ec3fa81d501b6033c05b8da5199a363c0edc24f0576480a0eac0311bf6074c0298db7029648f40218d8f000a014c6db861b03aa47146ba831b11f9075608486f90c3a1bac189834728620d348c241d3889a116c2278cd91bfd02d603f80d3013902560018d8f118224aa029c0530fe2042401886f70df2188430f8dfb016a02546c78043016e07546d2823d03b6354c0a482191bce086c14f8ccd008e087411d80370106074c015423b843a076c04a8d8f03aa369411e8043016a00c43a3421d83aa369404a8d8f0062010c02987f1016e08f40ed8d53029237ec05a82191bce086c14f81c31999086e05a92d4843308f402187b7101e0a7432b41db925602546c781d51b4a08f402987f1016e010c05a8031036e34bc0dd81bd1a2233340a093411391075602987f1012a363c05b87bd03b6333410c8cb100fa07546a9892b013a062c0db8d2e83ab076c6668219196201f402987f1012a363c05b8043016a37ec3de80310292303c0cb8d75013e08ec3db87e50f8602cc26e81d484330a341458d75012a363c02987f11aee37420edc0530fe202546c780b70f92011c10c8d7503b6354c0a4821b006e020c8f980eb051a374418e81990221086e01880951b1e014c3f880b7043235d411d80b50086076c6a981490f6e1f9465881972375086602380530f7a00ec8cb828b06660c4c6588dd10346309c68f81411a5e156c68841db80a61fc404a8d8f1aea08ec0f2816304b607f41898d83073102de6fd80db01aa3694658828d051637446bb8d74812b02d46fd82512406025406d80cf1b4a0aec6664095812a26c41b48d1102820944901829b03b600c43db923d101e1f5422c86571b4902561289203053602543eb87d510261f1410c8da50576333467380b7196212dc25f828b1bee35d438f82471c0d)))) (q (q (ReplayFast.packedGroup 6 0x1c14afc4bf188f626b2370c3e70dc126fe38989be96471a9cae74b2181c6507a56dc61f2535200e1fc8802957b13e4b6b430b8616595a55cc2ad265d29e6156932486870ab41a14349855a0d221a2c2ad06891c86156872084cf1a0413346198e1e1862204c75d081129163b0935894630934ac94a058b2a552a4f7c75d157127261569448937f0bccb7049b18ec25ac24d3c70728a5268e2ca95fa93431c1c9c249758ed255ea4b6c5ad26152596016846b04ba4a5a15bc249056d1a36317862d88165442248c2ad0c59002e0a080ed0a3e002c248468b8d1a1a2c3b084ef0db65afa4b0c7132761257638a877e92b31c5402f804d0092018c37696d492ab3f5425f8fd8928b17f42fc906292874ad423f91a324b9227e44f945d2261212e35d847b095a104c00192068f8b4614218c65f04290d1e156834680171f1442580b3001610c231ec0ed28bd016601780d500b1139631e84e5098d24e6016875120d6097c98f492186e24de41b649178e461cac6444903a91e53ea466c031005e39223cac1610f29230611f835311470e1c6c2812a911b0a8414f909c905b3bd4776829d1e191fbe011802703011b6613980a7052514460a381268a171e24059888d0bb9083e28886d90a1507ae14c829503d6083a388c02d00f249ac12e87528d1f19a40474635881a543a2b8c36d11820dba24ec70b0b26473cace43a18d6e198436642af8e1a0f54b6e42ab8d4212ba035c4f50ae101a6276880080cf065c0c18e6a80cb0994155405b860e0dca01ec217224100e624e8f131e2a12ec788402d805a48bc4ba40378d7651ba016c05b12da019c032806900d65584490802d128600dc4ac9457055e25941d089030c6a257420b8711007200f42d5810f1f263dbc2d987410e8629144aa42af806e256431a895d005a250c35386151146245c359875f2906521439483d1127216cc48182650d1e255201bc63512ba00b44a1956112421c44451891700ce0194034806b0f362594a41948507a222c449c890312c20fac17988c7107620e492a83a710ca205c47794572dc223342f48e0e805b228c48b806700ca00dc01e806900d620b4b3682af28ae25544a287ef09de11d40169483290a0f4449c8903132b0fac132967693031654b4142af8b6e0aba4bfc41726d124ce1569156926315e40c0492b8d6e53da48dc70b0ba6201a02dc76d0f2e016c4b248ff85e2200247ec5930e161aa48e7889e91eb13bc3da487f8d4a1c2c20b85a9273921de32f8750905b00dc01e847f0b6a12ca016c02d12c9204e2e8934c901b010496648018c2a49ba3ffcf4f1d0a062c7f345978d52165a18ed023063a40da3fdd4b70ad91fe67a8963b1fd11fd67288f45030a3cba3f7c7ef134617344bf47f18e1e4b0a3f7c5c70ba626023e6c2f30e2616a435487cc8fc30ab417f883e8f9b0f5492783ac8c6b1c6c31a47cb8096012437d83728f8f012c02386a10d2a0b4a3e0c5b30e511ece02690da8573554415c8647005208c204fc09f097e4a8a273c4e703b11ec623091608f5301dc21b82308f3f05cc1878d9c8c930aec26691a70c9202323cad3b9055a0cea3a3c7650ed60f8a38fc8f7140d178e353945889a71704af485ba893b127488f84bf2239127626284c12235086e375877904350dae2be892e84371a6437b857d04031ec40ffcc8518a5079637b86990af905566d580cd19ad044e01b836a82232ab43cb8aaa818f00dc310861f043501462828112809f30b42f180d9009e000c209861d0dd600dc14584d3051a35e4023808303b637548f98d9301d601443128e2303ca07fc69880c702aa07140888cf51bd61f3418e8833237e35f46dd9339297907fe1458d7925d635dc67a40c781b234542f18003051635e402886251c46134c0ed8d93008e00dc04191f3051a375406386f70d361be469883cd020e061c0ff8deb06e60d641d289be83ff097401b86f70c3a187c15e849d2a1e46340b0853083cb03642f1828b1af2134c0ed8d93008e00dc04191f301d60a3402780c70d361be43f787f50f96044468a942d03ca0d346f582bd038603148c483cd27b904466ea80370221014606c85e3051635e426981db1b26011c01b808323e603ac1468dd5009e08046f580510fde1fd43e581e51a2a04460298155189633d418e811083cb013c1ac942c80a3079402881fe8403178c100825b01b20a2c6bc84d303b6364c0f28047006e020c8f980eb009e014406386f70df20af40e281c3093a345408391ad03fe387c23187ef1c2e334428c8126840303642f184d303b6364c1468dd50c360a2c6bc804f00a21be430e86eb1b760d0c18b8adb04021fc441683811afa085c6f582bd146119f639782f90cf918eeb1081248bc7035c06c8da68b07147c627456588a648f22adc25f2275151669a818319fd14ce714819b19f50556024815489cf1f9c16b421984323842269c0d919a51276348869909a21fa222cc0f119590e4e02f81e086d7188430f8047010600ac37b86f9037206d4083436782824e0a16ecce911fd0b6e03e8c7c84771a4434c84d48007186c30f80032a22535a10cce290a36346a094c58f03a503ee34886270da502d6614891a813b532404e85170a32344a04ece0d0a3e3462029c04901fa02d201dccdf1ac206946524005a7ee0272001c03b0006183c00240038076) (q (ReplayFast.packedGroup 6 0x94412987529017212428f920a9013096412f83468ffb0bcc40047f3842218fa116c5cb0b8e31ba09ac22d02691e0e5628add0e26317a058c40b08490026066880f10161fcc8f188b7001202c236fc26d26291a1613a8343060608ba228c0412aaa11449654683828e151c68685108ca30f34a1986f9061e35f2324c6850d065b0231dcb47146e0fa451e458b8d2a12a404395088ad7168447b44318452171c9874279913e4c4c872427585fe0d0a003c23d0ffa1f0c0588007001218ea09ac6c10ca210f406183fb05a609e413a8d55005604d4b08442387d64e9a1f8c4730b3215aa1d9c255068508a63cc822886b7197416ac7170ea508a657686b716a6125432f835b05aa205452d88ab04521b3c59e91c115da2d4c24a865f125620541f888ed16021cbcb7c8ba31096192421e843717221a3c211858b17be440c83d8625222d0d6e16a88150b8e23b4359878b0e5e1cb45808b3d00222f0216acb53102a171c47686e310120b541ad86b304ca1e2c397889b16490d6e16a881511da171c1ad878b0e5e2c021adc6b10d062d4c1d984950422197c16a8815104e1d7c3c1843114e628ec27a82f906b622cc1ba86ff0ea510c62188b528d0f0ab43a943b385aa20542e388ed0dc620f4592872f0f161a1c1d98a2a85ab2d4c40a85c711da1b8c16a8de517c90b5616a86b116a62024132889b0dbd0b565b48b53102a171c47686e31012310435b865f092a22ac1088a672da6479c16a86ce96d3205447685c716d22dec359878b0e5a2f025bdcb53102a3794576c81515d92da65a988150b8e23b4371910917c91b7e40a85c711da1b8c41e86b30f161b7c8ca817114552d4e40a8b5287670be40b883b2902b0fc43cd883d10290eb60b883ac902b1ca44ef8779055a1ca4555877d1aca0f7c59d43f196d222c41f885c711da1b8c5d743ad91da20f41d686e510292da61f88b678f362ec25a9c5df0f024a1a577c92b0cbe10ac3a885390a4129ce533910914e52bb62e388ed0dc62f921f8c5df0ac616ec57683f102d61e6ca4189df02e24ed459d4aed87e2171c476879b0dc62bb457788b119c6277a577cb3902e22772576c5630bbe0f7c2dd43f18bbe158c2dd83f10b8e37541ef88ed0f362cec3718a4391622ce21f8cdd50f36374c3cc83f11bae0fc46ea879b16d10fc61f88b53148609c48ee4a438b8e1e6c277948327461dec37f8aff11da1d7c397878b0d061acc45982f114650fc66ea879b1ba61e64277858714861ed43978aef07e22bb45804aef8f322da45bd88ab15dd290e4768dd50b8e1e6c6e987990b0e4db444288710ac6290c397878b0d062d9c5b48dd791622dea5b4d48316752d9e39784ef0ebe2d4ca4193a30ef61bfc45982f115552d4e2ef936e94871e642ef8a430b762bb61f8948315fd290e521872d22d210ac89a8ae894870a6c5218b7b16d244245a94a4395da520c5214aeda9062d9c5a8921f15d9374e47685c70dc61e646e946e38d561b8a6eac5c70b0e13bc476883d102a0f446ea86870d661aac1d982f305f21e643cd8dd71ba7374c5f24dd78f36375c5f48b011bcb22ac52d4dd78f36520c3bd82ad155537562c384ef0b8e23b441e881507a2177c2b1878b0dbe1cac39191951baa16ec35b948325e537562dd8dd3a9062f8a40ac7fb075e1b7c988450d90c22054389810f137e513c2864dd1ac0a5752126c24d2c39373e0b88a029b9b31c46aa4dcb844a198c3114d158fde0722534c6c12c4a34524c3c5c50b8e177c615898714d20fec09d9135045a1b0c9c9843f1aaa02fcb5b4dc988fa10426e0c02f006600d40188f591c9612ac7ab4dbf92c21c4c27696088cff19fc2b54dbb8cd24d2a6dbc68f0cd20a2436a4db185da1b526d7cc751b4f364c90e4da583ba077c03c49418d5610bc2ea89409b431c344094c8987da32220f3c14506a231b46c29198805b00b40f34405805a101247cc02d11f1365e01694769b2700b4a704d91805a4bb26c7c02d2809362e01694929b1300b4a994221805a08826c3c02d1b7d18ae016862a9b0700b49774d7d805a36c26bcc02d2cc935de01694649aeb00b4ae1431f805a0c7a6aac02d2bf9354e01691649a8700b4b554d31805a59ba697c02d2c2934b601696509a5300b49fe4d27805a568a46bc02d11ad349601694949a3f00b491a4d19805a47f268ac02d275d344e016928282fb00b40be4d11805a49aa685c02d2919341e016948a986b00b461a4983805a260a67dc02d23f133de01693e099eb00b48ae4cf1805a4d72677c02d2789339e01692aa99cb00b49594cd9805a4a9a1c8c02d072127ce01689f292c700b44b14cd3805a4a5a45dc02d1175333e0169258999b00b489c4cc9805a483a663c02d23ed330e01691f2997700b467b4cb7805a466a658c02d231900ae016802a80f300b403c4cab8d6630a2644c21719111236049848c994b1c248da4c9d805a1bd4187830d04e236c2644d12123d25602642c235266a094c3ac4c7d83ba372a636c1450249314e22d92a08f8b1d748a046db8ec21b6a324c7c52895076e0ed8648855f0bcc1574c4f8b9e4aea436c03310d930b6353963697f3177c5fc4b0f8e4a2c3a614c72d2ab51cee3b0873a900f1c2c4034c2787ae4f52518c2ad146125862d08960983b1bcc3ca485d8d2a2172310c62128f91b7635986dc981f) (ReplayFast.packedGroup 6 0x3ab60b88b509cbf397c75681971f113d560cc819d1cb13cfe34b86911c960a4a791c19f031239ba790c25d1ab53bce0ce8e749d0f3a1c0c88fe89a9739940cb8f269a4335846a581951a412236446882c9dcf0f4c1ec8b3c9dc3065c0cd8eb89daf0cfc1494ec98d360a5a763c10507721cf275bc2830d453a5634d82949d1712b40554e439d2a390c7458e4903523d4274ace95033a06640d08e5a9d2b57340cd819f1ca13a2e0d395cb1d0d390e73e95cb1e8935ee8258f5503463a2a682cd051af538fe23184489c7b062c7414e258c2a185c64b4e219f7643041ac908a9c3b2cec5f18aff14b20f9c41443199aae2e8a18bc3191e7e3d0c18b8f449c33418c77384c520b117ee2f785fb2201345e68b8e189af735ec79081451e85345e06b8d169c33345c06d80d31d0537f61a88359211d37b62228ca78c3e329a564d56b01ba020c5644d95808236526f5cd5506dd375626a8dcf89ae120c2234cd381ae334a6dec0d91ead2bc65788cd29a0b05246824af181b62bc26d4d50d005207a4a944d95808600fc76b431d8096093c03c4319863a0c6418d90249b2317c46c84d7b829605240a08fac9ab7011c6ea4d33809601e268bcd1701a2036474a4d179cf2035481940cb8196345c06a80cf1c79345e74180c91dcd032e06880d90196390a682c14f02863c8a66ac04701ba01e2669d3d11dc23bca64dc25504b60d1a645cb39165a23645984c7b9eb60aa47644c458d86589261ed35f05ad2bc60668ee695d701342308078959b03c46824005800a5402564c6c7018929b66c79413073d15960228564948303340698e3e947303f409e49c5853a0a8476341e781e2079a4c3c40700551ea631d8a5c8bf31c5c8a841d78bf2075a3d0c5cb0b86286a312cac9159917e631285f90bbe356a374c2a1193517e62fc904e8c6f1bcc0ab81650a6118962ef8e21138a18942e585c70dd204ec31b46e99c421da43b3869d0d261dac05a8b63244a135453681bd0f4118de7108625138a1da4379869d0d261d942ef85370a6218dc26a8e1c8c6f118c0b286f5037a037c3d68cb7242518964e28e210ed21d9c37a869d0d261dac3128deb16ea17145aa813b09a2135431b843506da0dcc06f89868c4b38843b386251bda18dc0db8d331d6e17146e746378d3a1a4c0de84d48c4b27143b386f50d3a1a4c37483e50c6e134426a80df244a06e41b6837302c6094465b8d8f19621ea423084351c3238940f48dfd22a24f2c6bd862518f5261e0b18cb68c6f38842ef8c3d138a1bd41f2894d0ed21d9c379869f0d261eb409d921302c614dc298825108c6363c669898d01be36a4167823119aa0a8431b8987191527167108c4521f206d469981b9037a37b471087690ece1a749128a3914822bac58f817113892bae3b383e714b929067108a391a2e1da43b386f30ed62bc46f5835906a25c046ca93351b7928e63b4876b0b8e28e457583ed148128e61f483eb1471440e2e285cd179d43e6710869d0d261354622cc450b8a173475bc7670ed22f3a622ce210bbe1da43b28c451c3b1e6475b4c458ed21d9c3b285df188a30e42c68e1d1ab71d943b485ba83af356c30281d69ab738842f88d5a9a8f34846a38cdf068a352c18c818d1371436e34c84aea0eb054c436504f8bda38e2198c2ad06621bf2811d0232156090c8395023848a0924837501b849658f27f3c2bb1c07093c1174d859b0a0e0247bc8f7132110c627784308eb71fd40ce875a917f06340c88e488feb22fc3fa4007853e001a005c4c5001537fe6ff8e02918305144604fd3a2da336a7c9c44f0976002a7b7c5c7141d3d5e0658f009e9f06047e9802a9e2b331c208802a86ef0ddc57c4f1389ea4b7caa44f118a96184277ac71327353bb6156861d28993a1666391a09ce30f7c8f84e4b855a5a4a718c6c328c538be078845b08b25a243414e238502133270fc4ab27f518be31781ed0c5a1bf270bc1650ab1383e39682f30ba21a2c1d847f189da1fc2706c5ab0fe1003e00781249c1316ccb7943b182e20ec492b88549c0f3cc47f181971ce138168288f8d0306403a119c1f10465380e7f58605203537fe2f685f11fc937ee0c481831f4537de50885d1142d37d61f383eb160d2c9e30b8b269bd72dac2e18b749bcf56346c14de5831606147a34dd787d20eb26eac0e100f1374e6388180964b2c947628e5d031e39da592cb25203e069479d4b258316064c7d14ad9a92e073c0e480df00f12b56025825300f115be17984ef02e253b428642b7829e0ada1d6c17107a615bc1d64acfa27a1e2a565c1a3033a3d4a564cacb0b8e172c5644acb959e17445654acd95b22b542e18acc93f317442e989f8907b20f473f903f03463d1a41ecb25033220f26c8c6050c0644aa6b2c3ed136d34367558f87032e4122671d0ef1f0e141487e4c878a321a0a62fd67b0ea130ae61590f90be2410a615c5ed0c0a412242bc4ef10ad02d661580b49883310430186052215310682785ff20992fe6a6c801303012eb603b80730ab12dee88291190c4a41f205ac0b517f2321a5b4c8e90dc50056389801496a741d4860831b1ef92c965d68f7c83e707cc3514aed855a0e3c3a943af84ca0fac1d74add89123642562c06d073129ce17f838f068d299e1878173079122ae3579684907b3d1c0ce8e52904f068c73d4815845e))) (q (ReplayFast.packedGroup 6 0x2e92356cd930d9d16765da8b93082e1a9c30b87630d5a13742ce916b0ca6099410a8a5c86231a3c25c83112251478e38a8bd9176a278c2d083d1179e15bc1f08aaea2c72f645da89e30b422cfc4bc83d107c62fb46dd8be1194a23548b191e30ed213dc3f08add160659f44af8a5ca3c7235491188db10ca2ed45f6870b17b2278c2d085bb179e13bc43f94b50a122e4c5d28413247d1b9e02481c68d17510cb7442219e461e645e682210d1608a43d787932cbe2e8a345c3e5136604eca2342218b8e13bc59e89710ebe0f4455682f30e2618c45f286170e56565437386db0d16239c92a888523b6108cb2f8b0114b608845d142db85420b6a8ead1490845473ea1c8697271a0a4a8e4c2f30f8946568ca8aa4a383355420051bf8d8657c26b7cd6f17b122fe02388bea37710ec0154ee5898212ec77251b58bda41827c5c5370df64c5c0e347118eca154438a81050e22005c0c04f6f8ac216ec0bd8f6e862304dc09d83109d63402c758818b1f15469634e84aea3372f543928bfea32f22b48a5848b01891ea631d94d50f51465659a8bc50ade2eaa8c6c9b7138220a44ee43119c960c423f5c45510d9175e2f881d90fd6175a794c8c5024e03c4794518ba9d616ea8b8c0df19b537b607894ee9b0f37e426b45298a5237b264ecc5717a9314e37c8c9c813f113c04f46018c02314a2c4cd8722950c360b9830c886316242184931812624c24d6c6bb1359250e2d88942928b17944a242b984ba0ae208ac14102293f960718fe4a2cb1d3ca90458b8d3a162a8b0c47d2d4d2af635d92c68ce3152ca3f420b8ce2082a133c4831579098e13182669a3f0fec68f44e58d5a139204fc0d5013d01561228054a2bb1c349d2431f98ea0c7a698c7691a6135de1568d769da734047698d6281fb0734acd80fd0055455e1dc896f071e10028a8c2cb0fd1201e403914197b22e6c2e98bc4a273035c06c90bca26333ac0e3512b81be078275ccf97202e062c75c5129a632541c29b4b0fa1be130472241ab97aa2c3c0d5511d97aa4f240d55059a0b2445a7cdc76507be3e6a881c4d70476331282cc58f0b4a16845fe504988c611127cdd0590301285e3b59362877b1dac1de88f90df927f68818a1693f727f47cd8a030b8e27ea7cdc5c50b9a286a510c9e313a217344ec4a17a6762e924feca2113fa174c50b4f6f8ea64a4415683e29dc32764a3c89d29da30d441a78fb6984b08b46474a158d4207d466445938b2630942d6859b1841283e25d84c11da127e68249069034e3d4a465cee11195129e25389f913f6175450744a7942a286c2e78a02858f104c00182c70582129a7a0c61f0c3a1a6434894208fcf1f9c0ec4ed38336060c69b4e579cae3b4c0c4819f1ced3b4e7f581931d1137de4f189d70ba22752171c0e922390b8617182e100f11e866fb8a210f4228526fbcdf70f423dba734d417164906867348ed31fd6068480f4ed3830e06548344e69a092401c0c491009a8f39a46a38ed31ea2061c79c4ed39e8206547944d479cd23e6c0cc8d469cd339a47a28f411f0939a67cd90470306401216bc00905ad37ee7348dfb1fd6063c7a94dfb9bf6066c79d4e69a03e3e8c0c190689a7735a471c81891a75395e762901f030a41a2695cd2b030e068469b4d2b9bbe06246954e499bba061c69a4c35986a35aa465ce57033e3e5a3fcc7f91196392473481a51e5139260c9818f1c91082e105808e9c8b3b4c722818b1dbd39be0c78e6ea24707bc148511f8d8e59e27f2d4f1285d3c6e78d91229eaf11ac2ac4c3787c60a3c1a34c258b2630942ca8c368b2727dc500859313f53d363bc83e285ab569c51282d49e37131478d4f3793c226e44db82af138d39ce7ab81850306393a71ece3d1e6e39cc7f24e3d9c7a39cc0c28e589c7b38f47a6511da9ca01e288dcce91371445e4ec8b890b562eaa186c177061a00aa82cc1fb0209413603783989c9b39348264f9b834e3d040c78fe09c8f2ecc2c68ba889270a1c351406780ce124a403cbd717362f144038baa8f8b1c2c3e248cb91961fe40c4819f1c8d39be0d281a71cdd334e137829295e3334c57846df8dbe512c1494f5ba17a3d6c0668f1a911b22347cd4e879de63a1c8234f5b9eb642f22afc0e50e21141e031805f0abd1266283849913cd223644690591e9922364468f9a917f038438847f9917e1fe27cdd0191f36060c830488d8336062479b482d911a20b488b90b6a1bf3e6c75e818b20313d060cd81a103123cba2cfc59f13a53c8e2cf85891799393675881971f1506767a08f231c9a06747b24f41a06239e40d18f40950f2a3454f8a8704d62aaa7adcfd721be428c78d8f2b828a3d6a791c19703323a4a240c48109613bce7798f231d52061480241a9832a06a47344ef3830e06847794e5fa30a08cc1a34d7b9cbe35ea033cf2b00ce06147264e738306065c73951198d3212b288bc2a9210d227644e8bb2a21309bc6c450f984de32ea6a3c18d1fd1312e37c8c4b1a8d41660c78fe4a09f344c1a2497b81ea25ea825c3c7005540ce2d48baaa04b018c02f85589f5b0d141a086f92a493d6e1a9800680ef01dc7ad4f8986060d1a2aec07100da15727adc0730ab93a0e2bb85ba9cb7056c51c48bf91963ce40c28e5a8feb3d340d18e828eb71d6c3fa88bf2cce3ca2795c0671e553d5e73681971e59) (q (ReplayFast.packedGroup 6 0x2e0c0348b8a98a716842d28b8283ab1df40ea4c51990231442a0853b18d1309627686188beb150429d8bb083ab07542fa817b19992db65eb89d907b22a92103c2070d1d18063b48485221248422fac49717722f645b685f521f6411c88085d50c0243da5b6c49717ae27642d68baa8beb2f5cb0b8b34892f17d424b4221872e0882537cd930ea129162e685cb172d1dce137802a8ee34674ae8876f8d2e415a2cfc59f0b4e16845d9459f8b3e27822fac5e50be918963b4922c845b08145b641d58ee607543b8822d0c4a43ec943910104e21dac05a91ed23ba314c3289327038256cc7e3944b0a32425424a8b1518e6085c5374625845a1dc43b981d5228a4a1c31280b51c6a2ee45e28bd917ae2e245cd876f256d1896138876b18a61944993816b07ca2ee45e28bd9195630a452986ab05ca18c45e9422d8ee637bc3b8877303aa08b4897860320d108b611680b50ed61e841ec86252b9209c4425c1732b6608146be47718ee607548a2884b016a44bc8348e352202180c5cd8bb9178a2f645eb95490edf11d4358872d09ea1dc43b78887110a1ed4454926d07ca098499e477383fe376c3b9822d0beb17d42fe906683ab29140ea8b3c8cff1ebc11441d58cfe29140ea8e2d1bdd08b61168c25190538b65e68bc10a2a4a1c4f0835d07a619f49bb8aac83ab19fc52281d4984b170c6124ddb8bea17f482241d583aa2f3233ec9b30cfa2c02522c67f148a1e6459f4a45948a376c6f7d0fb0c06411a6edc3d70f32278a5bfc72f15f129162c68799179d19fe94386490cfe2ee45e28b3517b207fc9bb8d6f26a6276233fc64903fe376c8a28bb9178a2cd45ec8bd7154a4aa439684f505e61c344598a450f5e19fc3ba4649a50e2dfc9bb81ff16fe45145dc8bc5166a2f645eb92a915fa35bc27a872d0ede0be4324878b1b7623a49c0928c96ff2f5c59a83d515492a167c790d9063641f24c2ca85130a2dfa6e8d0111f1e062c75a4dcda34a50e4af84d4f9ac6061465f4d4b9a963ec2166c26d0d7a0b3414986d103d254548e296e5230933ee4788b3315f609a45e54ca79d223d840cb902c8fcf538c06b87e699333e34807818b1d6531ae0548310935726ac7a98e8903163faa53ec5f1236927164e28f5f053e3b3a4d5c9ab1e76061472e49ab832e060c73b49918d6e21fcb75498993121e6c3ce8c6a931331a43cc8c6692fb1a4407d86cc80b70c1c02d836c92af059c920405b82ce0e6c4c488fb196e016a3d8c7b12ce2471a4a5c6bd26661b3a479cf231c8d136635d84d89193323453e8c8e90ff11ac36a47a395ea0dec54e432186423262107c20f0dee026c3d14829932226ac20b897c90231a644c188ac8f47153c2a8820f0db624323c7ce1b0c0a3582272d5650db5083e272895b0a9e154436d820e8e3313bc92344e589ca083c2a8854f29120bac36d8d5b00921272272d22f09c91c460b88dd089cb083c2a8854f0db655942a78551041e1b6c02484e50e521c54176815f117e1c440e344e58a9e154410784e50db61e644b846db85d60bb403c46ad9b9a0db2107d22f041d1a2e34a86d28b3b104c25c44e58a72458a107c20f0ed6139427b817b242a559467d868a89cb083c272859d07be4e5a2cec20f07be13942ce879317361e645d1459d89ca083c00883d10c620f6c100859d15fa2f5c5e28aa50e5e174c17887c48b3b1e3cb4188850f322c045f28aad0e5e185c17886da89cb2ed48b58bd9041e14e41ed84e48adf19a48d544e593c62f3c00a8aae893b07341dc81c6862350e436942d9994a1a9439d88dc84430e5403c420f8aa2153c1e8859d04421d9438a8631041e252c5978bab05b213dcb67883f17061ab41888b950b9a13741f086d5170611c417784f7175e1cac329867509ca500c21591d70a6e2bdc119812307d2353c4148a4c85b318c45d7872b13a62ea49b0915b24662932107c2210c621ca42c387650f2a1c543b6859d0aa2153c39b8539093a27644ad8b3517a6185c2b784f72d9e20fc5c486ad06222e6c2148bd108e21a9c20b83e1154a043c1078f670f46219c47983a7119220449d0824305b115be4ec87290b0e1c541e883e12329127611087650f2a1c542a8854f093a13dcb67883f01360c44214856f07c21ab45c089d1173a2a7420b810f1f2a17b47c846ad8d7612144d686ac8adf088424e96cf0a9e1d9427b8715107e0c4431887950b3a0f441f086d50852173443f84b7107e0bbc27b854f0ca61d3c33a89570276475c38c842b251605ac2b7967d10765acc4904957a8060bbc6538233088a353c29b863b0802048c7c79105231a043c654487f96562a344e38b37082e4c722b7c5cd0d6218e49298e2d11862e3224ec2210e52161c38a859d07a216e43c9849d17322744596856f07c22a7224ec7290b0e1c542a883d10a720f8424e887f12ae1b543348d930152473c947487facbe1ebc11483eb2d3a26dc2b78a2e893b2a344e38015166508862ce939707c60ab42a8854f04421da427b883f013653ac1938303093a3622403c43b157912762e08f6f1b2602a479f928e84430f8c6dd83d1040216ec1108bd713b22f1459a8bd10e1605c43528ca510fe201c24e88dd17121aec23783a71bdd0886110859d8a9e14e45da89e317b22cfc2d091630eca1c543188be723c613dcb67883f06222f842ce916b8f26) (ReplayFast.packedGroup 6 0xf6c1f283f702d606dc0ea8997134a32ac48e47c7a90a32723cfc17b0ed61aec24293e518ee1bdc35183b71a0e520c47b4405880a1e7c1fb9227078e1f1c6634c8382f61dac202879f07ee59f494f8c82a2c705ec90d86f727c9342e20282772be5320e245848922c51f2e1f98d2919061f2c68551638f8e00aa63bc17b1047525c692470f966a208c5ec45e38e1e178a411cbb9104610a4b4e8f672ac24f245ea8715290621dc1e88aa514a631dc41c88c698ef1d8c5d58aa517a613b4179871318ed455eb73850ca29313d48938854a25f0bcc38391278ec658b2884c17125ed128e27a84a2a1673d344ae482397ae2cd441195eb17aa42cc5ec8bab177243e457e50db85e6436a87cc5ad26fd436e2d69176a16710a49bb917b07c64a34352968d1ece2eac5528a530b5a0aba844c2112241419e27694068aff134c2bf4e739ce6422282fc28d0d16124a7afc82d14a53b1e465905a885310a42ab4ebf8e02185cb2c4ebd8dae5962703c6bd0fd1217eae48b6c8cb3418480c81851d79117622e865910be13a25e8cbd7194a2f426a1cc750d76350c70394450da115162a28d609cff4ee41f18d469a230fac8ea88c6987b092461e4a1d85d62fe2411cbd707ae2cd2300d0672b0110a691789d90c0210a47e98823143a520c39485b90eca07ecab0828d05024ee44d5919d01692876411860108523f4c39485b929060a3438a876505ca52140fd828105121fbc8ce868f2b4e2874a1c9280943b45b481285591a22056c50e8d510d2a3b1a729c2eb0db6356c3734d039ace340c0cb8cc09c1b0ee420048238c0210a47e988230b764aa472b828d0341381e36d8d43aabe2fba411c60108523f4c2dd820129ba4aa44114a0781ca4fecaaf86da9047233c8348fa3051a0664880460193b22eb48b690250ed210a47e986011c1a208c38a94831fd64ed450386bb090a3382503cfd3085240948b68bad0c02383441188b11c7e520c14687151fd6350c60e8a069bcb381c6f28e7f0306394a6a1c7690b0a122c3d294431b26350c0ad81c922a61002706c57f2492307482f48238b82134c23f86fb0dee307441186bb0d7a1b2c79d8d1108ce12bc146828b0fd20d241a5c1cb0696071a411c47f0ed246441408eb70eb518063b4842902f605d40bc88230c021ca42bb85791d7e520c38a8a1d99c21b2c3a94a11880259fa503cbb9212e2e6c5e9842f20ba3e640cb8eba8c035374411916d204a10a47e98a072afe36243008e4327f6394410395a7095918066c4817b07c627ac1998a7305ca18048ab8e5b2cfd281e0bd8769104653742c3857717722f645eb8bab166a0f5c9bf8afd0c920f8c55282f3021e45dc3c48f8693d70f8c1818205068d1fc6170804d277510a67af84291fa614e443f855902b6059c0e390db0e5242cc94885870ca619a47068a11140e27ac3f88a1c9c1b3f4c214887f0ab2056c0e390db216653ec0b085391c1a26aa86dc9d910fe15640b0916d21b6417e924905ea1b721fc2ac816109a6170437b8793212e26ac8c987e8a16716d4ac34feb8dee3faa844cf431cf6062c7ef505f8ff239442c0442988523d7e31887931ebe1b52214c9d9104605e40bd87691fa6417c39496c30aee15e43c9887f0ab2056c318916d204a38fc36a946d0da6510c21486bd08224704b3f4e0d97722e245d5909709da1aeca7f86cf17a2194c706505f904605eca6e916d204a3f4c8448793216618c471f8bb917ae2eac59a8b9b17a616b41eb842f224e43cc2bb905ea1671e4c84bcbb917b217545cd505f82f205ec3b483e323261924062905ea11305ec2e093fb1b12390c1f1826f2bbd41f62dc93fb119d418e0428f9a9d7f1c543b28bad22da40940b385591b1e206423394351e9d343675f8f9d032e418a565cacb1a19419e8a483ae9ebf14e43298bb917b22f145e98f5f1735417e72d840103993a261b081cc90470464411898283e307c440a4acb95963a240cc8e5ca0af02d472b50478c8e4f8ca0646adab361ab263bc61724da57743958c769fd71be44c18f329e0b3c148668fc921663cac84b4fe19e1e436485c8fcf213e3cae0668f2a9f2b0a8415490889edf08940444f67966a2f641f58a529ebf13d44a04f3f8e46456a79dc6ed0ea53c8e2178f129d433ffc7be818b1d413a5674c8f6b03163fda728c7690d2a11fcadb4def8006104c86d43319d2a0cc414c402f806200bc7284de997222f3445c8bc08a8737a45fd8543181936467918d911bdd3c8e6c890670bda417a335c66d0cd601e26e7cb950a762e5a60bcdcf182e553a6e7c6bb09aa553c32f8dce9d9f1de49434e7d8cbe36ca248d6ad05324dd43688491238a07a4b3892049cef1d54377836e9c8f0bfc1a24e35945e2a845578cab1545075e0eb94369c5b1d2c37e4def8bfe17a48314de98a8214ec6024ddb8ed2121487c9210948b29145e185c9174934c61a88c6c800b01f40024ccdaa2e1b5262dcd190689305e23284d6943f199421b930c93f339f40c98fe091e754dc60b8a1f18b51a6e4fc81991f451926156944c8c073554a3d41e58d7a34c20eac1e50c06075437586f90efe1a6c1008ddd0c9223e41e6460383aa1bac3bf81e511e635843018e2883cb07940ea4b158e5a1cbc58a4c838e2a4e2a640c5cb1bd11ff63b187fc8beb17d45d38543177d31ce1e98a9c80d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e3c3da8887110a494c4328a3d0c7621a459b86150d4a22a41519121148521a633484b915da104c5468ef5165d082e0fe886917862e941eb8bcf0b3605c42e789bb22fe1ebc46f8ca51136247c53d820b128719a48bd893b9b6227ca44dc1712d462f841798dbb155d21a60fe889b10d22e5c5db85d316fe0f5c8ad8a4e90d321a44a1893b14a1250e1eb859b0c764d4a49dc5d50e5a0f5c8ad842311ce451c4af8afa91370f5c0fe889b172e22d65db8a4f174e11d42e984ef1329226e43485d50e5a0f5c9b588b111362bb49bb86530a7222d45288f2314ad22d62ea872d0846456c475960d1791226e1eb889b14a228bc8e48a4c9137217c8ad8aa290d30f5c32ec72d17324f6452541fdad3a07f21d4cc6704d22c420fec3a9167a07f41d48bed113a2f044d98a5b2da609945d1958111d6473444d853f960232245f241fd87522cf41d481fd17d9142620b87bb10d2303a1f3c4171de907f65e083e70a122e8c52d85d50e5a217c088842311d2219423888eb154e494c29f85ab17d22f7c0fe932c8a7f31849a586530cb623646314509916a2e421f3c3e717462e445e084712da61cb42ea8a5b0846142447583d3154e2ab46dd8bde8a131754396847104ca0fac2118d1111d647349298aa711361424576865311b219a464a450995c60f8c56f842f09724c1c87944cb8ec60bcc38993d6894b28ec1348a80881309a463f43a9ad3a0ea42048b3f0cba2cc2204c4cb075210042048b3e83fb104c60740598e161aa43ba88db10ca237442783a709da11c420b84bd185a4e8428484a509b6091c0fe853f0fee0162204cb2b0d5216bc5988b07165a2cbc51e84ed0baa1cb45a395811be62ba44748409191221c45468b39055a2bba265c3a916622cfc2658b068cbb11fc2d8894309621fa432e85ad165d197659685d51e3d132e3b483e71656132c1e883d912762a3415682ff26ee4b3c7f58c1d0df9132e2d78b2d08e217543548a3f0cba2ce4217875d147a2cbc385877511ba18e4929960709960a94890465d8b5e1aa451f875d0d6e24ac32f842b15da378c1f1865d0eea237446a8639227a2cb42ea84712b02378426588a9054e28f2589cb3f160f1e5c59d491995f209a45df43a9ad3a0ea21d5c797171d0ea61d483ab17861e5c5df48ef8f2e30ba1d5c3a9149e0f9c1d48bc3172e0fac1eb8b850b5e1b5c5e843a987562f5c1d58a5d0756292c47783a914920cdc95a847f0b624c6c27e84b10c1231f4ad385530416246495243a98d620f5c35485af149a295c38586170eea237446d88d5075227ba477c5d507ae1adc495865f260e250c6f18a490b5e293452a937f082e28dc8778aed07c50ea6b23913d075256021d5c3ab16262c9c5c488ef172622d62d8931b0c12077445a48ef91de2c1a5c4cb270d6e2e2419b92b50d9a51a43164b8997262fac38096590c2a51a45f04b2787ae0fac3cb8601176205ac385948f17a62e3a300c3eb0c012c4e5d28b098f2e2e82583cc691d7e31923e3c2f30f8d130e35b92ff0c210eae45884c307560f9e19b92b508fe16c427e84b10c12569c347828b28d90eae1eb83ab08020f9c35a826507ae0fac2ea95811be623ac5dc89ef0b5a4dfc57943ab87562e4c5da88ef8e16596430b8be687571ad413283d70e5a0fac2ea95811a2223ac47391470756591437289ef15362e341c7880b885e4b12261c80b09864ad423f85b126361bb437d860903be54c46a4894d13e5202e5d283d707d62e2440544c3974a0f5c5ca8b8109862bb43298669097a2e72261c3d707d62e5486d8a9c87cf130c38588ef17a659641f38b2691df37d49c48b06898709943ae8b1318ca302439a83e712be085c35484c290170fac359872d04ca308c584821723b620ec92a925311de202c2114bd794ba1e5c52c4bd387ae16bc75e489d913a2fa25e8cba7170a293c38596589773293457b8b8304ca257c4f7883a97134e2457a4b6984ca2a0a5add0f321e214647e04b15a6ee1e54967488987d62222567cba313762f32531c70b0e1a2a7a4ddc5cf2211269646a922311b61d7427a859b1375247627a81710b9e44bc884485f87a634423e3c10f29991e7e27687fc8cbb1c2c3848b5a8c671c5c984865d0c660d6c97e930704ae36a2293d25310e2149a387d66d22ea2af20ead22f03a918ae2cd859789ea1c9c2e7842f24b63c4c44392530e7e2362293c5272241159ea9284ae83ab27640ea8bd88853520c38a93a30ed60fcc1838d292b22229434b85672c361b4c8e189aa83ff16e439441d58e1e1f1c3cf92a9250e1c3c13881d510be5724ac881ff11622f5c3af8bb912b62f145528afd17a618ac27a870d05e2294caee83ed16d107fe5eb8bb9178a2a946d08b8883ab4aa4943842903fe0ab4991937710ee0fdc0e181d51ada24720eac42913d216f40ea41ff82ee05cc0b58b6d0b2e2ee44ad8bc503fe21543d788df17a2081e10384b9083a00aa2cbcb6d17ae2f145528597171123de23a91e12a91165e38685968f3f1c3c47b879f27922f543e588b11906247247bc70f11ee342c9f88bd504e2458cb1a88b1123923de387817b085240bc47b82ad06025a1c943937710ee24765298bb917362bf46448bd291ef1c3c0bd902f212e09c4641963514c62c545eb8a53154a2e2457e8ea307da2b3c46a478b87da1e2a0ead3232b92) (ReplayFast.packedGroup 6 0x2e0a0b6c3eb17fa311c62a881b2b0104365ca85950b562fca007c1fd001e0f441e9917902da04340b79561154105be1f5872d09da56043da88eb170e52445e3410da90604320b6d5611539003e0b68223116a003c1f582650e5a13b42ea958126a6217c473914723b605bcab08ad282df0facac088eb0e2a05bca4895611512249c5688d49128505be47488710baa1cb45828ab115de0e3c4058c1282db0fac13283af02da2fec623847102e2174c36e913282db0fac9a98ba8821b0fac62683af06da05c43da85d30db9003e382872304d20fac27686010baa14f4ac0816f02da23a4473886510e259ccaed850f10a2148ca9782fd021a10b400743af87d630842ed8c1e83fb5b0c2d9876303fa0ebc53a8a6114d61ca427685ab0ef24bd454182ad14f61c9c29e8a3505e618621d7c1fd0b6655fc97a84271496293452485ab149e29542ea969a83fb07f413285b30ec61f0497a8bb5174a1ad45f58b9317862f842d5850883fb07f43e085b32de64bd40b583af107620e425284c30e461de415686030c022eeca488b848c072e5c54e879f1739130eb79816b075e20ec97a96bb08de130c3008c0d292231e2261cbf7154e30fa252cb950c022e9a204ca7114661cb4179914886db558455f42238cba2e5a0fec3d1114102265e18bcf155e1c9c48e406b80d62cf4044918903f9022603581fd03aa02241b68222863f071c152cceb1a8d088eb0982a52b5e030c26b96130b7e489424187b30c1e0c7c3648a1f044636921b6c1d503fa022409a95af01864894b0984d7090616fc18fd40d0c11094617f834681130224035831f06da235c128832102e212941d486b30b2a2224614840886db0c7c0ea81fd00d60db40ee8701243a35b455e879308ca3c821b6c31f011207540fe836d0d76183c30885bf00ee11ec90e8abd0f261c3caa0950f0cee45d4469828b293d0db63d98dcb0c1e184426185bf02ce04c490e8d6d157a411c060843d1bd50c7e044806b113a07540fe836d03ba0c7a2c1d50f09ad0db60ea81fd011218443d9836d00ee121435d9639006e5504060940d00524f8c65d81c32b310db624287b30d824bfca5484d10262059c060843d0c06247a128c935130902260ea81fd00d60224128866506da10042c1860911ee16fa2c1d2930c0e154c3808667037206d491f9175179a05c480790111f5240242ca858286db0db4326860886db19940ee81df0f66181c2a983910e02199c0de81b906da0dc43778ad50ea5199ea96923e8ccb183c326c58706bb2fb4949835d1782296c6558bcc886f52bc149425183fa075463e831e811302f436096250cfa02241288da4817b10dc332964a811319f40ef80bd0d82589430389f30cce19344ca80890c96205489f923f0e0119f630880bd12320d745f68bc10cfa2f324d2c1cd1472072a48cc6c12c4a19344f98bf10f9d0946333808904a21d62454c2ad115102f624286c12c4a52a426880c1087a10dc48f89951b4a1b04a5480bd090a1344b1280c1087a247c48c89958cce087c044491f9aa632ea48cc9f30c2119363338f6e854b0c8415288d68447088c333864c91af323452f8c8e91132c645948a3b163a0fac2ed470186ba2fb45e08a5b179a2e441f585991955176e0b88caa80d707f48c4806a8a4b18d426b42af8d5216bc3ba406b855e2cfc15781fd03aa01ac3d9891f11e101ae0fe82af11122f0c0ea8975069a14944ba85db1ada2fac55e86bb179e01ac55782ff0d9a1e4c2328f2104ba04c40ee838d0c22411c1b745db87ae24bc5f5870117261aa448c452587ae12dc2b1803711ae10ac5f587270e022e4c5da86a90b5e13b429e877511b6219443895db10a214942ed93c71b7124663ba88d52446128c5e742af83fa075415787b3123e2c1a157c1fd03aa0abc1eb879712ea24645d890f915fd0abe0fe81d5055e222606183fb24c50abe1eb8797055e23dc46b82a3177e29644448bb0855f1e5c1578975177d0abe3cb83d7055e16fc4ca82a3171e2ec42e888fc932b183c0ee81df0f66369a157c7970f6658e447780c112ea2e3c52c8bb10d520fac157870b02224af4156816b1fd6376a4bac7b3123f31f46d748d78f661aec4ba826f11ad23de35d8bf10f6631f4a22921c91df16b42d78b82915308843aa415982b203fa44dc723162d01ae179870102e2166c1eb84f50e4e44bc4d292dd00d504d6622813484c31cb43988be683fb48bcb4e81fc815b10bc30b84f524b6313c47b8887015a0984929908905a50a965e081710cf9082e6f18be083fb082c59e820b03aa07f45f682a5133e2f043968ba313761ebc476842314b50a964cf8c6f14ee1cb421188e723fe2b3a105c1d503fa082c1528b0716ea2dac5aa8b7d0a2a166caa487af11be32945bc94690c562ce2434d12105530aa49b342a5854a21a45e1859b07ae13d45d29549110a1ebc43288df194a2fac3938701123a2abc5f0932d269e2ed2434c2a503fa2f3a152c3d7054a166c0b888690ba61e5c8bf83af14b121a647783d70e5a17443cb915b14c90a960fe82a38f2e2f2a105c1d503fa1cdc10582a3148e2dd45b58b550d6a166c2e78475271e221c3d7863924a6237c28a8ca516f212e4983892b1672185c21788d922424d9c2638241054a02bc4f7845c8547082c598820b147e07f48a2872d165a2ccc27a859b08ea)) (q (ReplayFast.packedGroup 6 0x167477a40af8b9e11d421788d922424d9c2638241015e1172034c059024201a45cb8aa10ba60f643cb8951177e03e45c288b1177a1cac0b78af905e21f145d3416f87e60c1c13e9675174e05cc48d86a5040e2eea07cc5d307b223f45d340698b3613d439685d10f2e05bc9c787b5110e18e49298069022228bc45880f9155101a69c787af11be2214432888724a618e41f284f50b361d842b183d900d23a8c65282ef05e259d40b982af05f622c4154861b09721c5c209841d1dea14049c58af685f729645ee946901f22f8a154cbdb085e44841548a54855f2e3c5c582af15e505be54e85d10e5a13d43b0870d1612292c4588b9f04c62bd4138816e84c71acc1f682f1268e5b320b7c3d90b3656445ca816b0ada22143d7886511be3bd4652841306d903e6217886880d3237c38692f90cf622ca02cc12103aa01645e6964d18ee0f941fb83f32dfe2fb43af8bc117462ab45d98a5b16021cb4ac09475021e13b429f82f111d220044328bdf2bb618cc5f440598242016403496ff179d01a602c81212dfe2e641518bb711622f2413883db2d3a47745288c8915f5016609081d500d22f3cb268c7707ee0fcc17e8bc3174a1d740b78a35156a2b1c4968a8b0b5e1aa407c870b09da1cd402c877482df1c343ae8b93176a2c0c4788ea309da1cd417888db10024d1c5f0863317cd016646e88d515ce0bec929805915c218cc01e8ae480d304840ea82fd00d22e641518bb704c60fdc1f98a5115f632240b742638baa1cb417e88b11792098c57d8c892d3a2942131c8b117920c1c9b58ba909da098c6528bc7055f36dca354263885e237429388da80d31e5c3ae964d18ee0f941fb83f3075e01a45508b85149e2e9c4a78af9177e16bc3548ea3021e1cbc178915d11ba236c46a837906ee213c40b832503ee1a3c5dd8615185a105c40096b509b6137c27884f304c501a6531958111d2239c3d58069055e2a6a034c72d0eba3a8c5248b8f15e632241788b8d0c6601a21d7cb09153a2e5c5ca8b8109da1aa44b68413082e0db625c8b9c86ab2e5c6558a4a85fb0f441ec892315460bd60bd8d74859f1adc35195e30c9509a6397889a84471b0c1674125a7f601b44d24121801e4624035c1d500d6003c1118b3104d255840928b33167e55842e88b3b165e2a34382853d0b2a043c38c8473165616dcae892d302423242134c2690f25088e0079189001e01ac0ea82fd1786309c17a9561176a16543b18aaf05e6043c1118b930b6e54fc0fe8bea84470bcc27a81712082557411182650e6a098452e813516050bf60ea806b001e0bd417e879304d20d54ab08bbf0e4626c455043558f26165427781710e5a174442a87af044623b4211956105ca28ba17ec1d500d6003c17a879304d23134ab082e5174e174417bca4d10be2a7a17ac2f705ea2f3c3c982690ec655841728bb709da1cb45e5870514a22a8c1f583d305e6231c41c87fd2bba558a134d21d04ba1ecc13442f797520bd62d984852d7509a690e8881116231f46c98de70c6a26b20d8c55d28c104962d9914d11421bb47a6400fa45e003c03581d5024a2d545b58b5f09da06c45ba85cf0b2a497c442886510e209a45be95db181e21440878413085e2a6459c82ad2aae521c5a4930316f109a6a9f9483169209a45bc84b908263bd4ab08a9884d3105c77a83e1153106c65af85b32afe5b0cb79877925ea109c5a48175055a2de42d5811f12fe2a62092c00f16620754035800f04d20bf459781251302221c92981b10b6e47c497a84b5051a1b4c36a86b70ca655ca0d8c981110a21c443285950ba206c438d82f5167506c6ab081b085eb303c4288413085e521c59c41b18b2a13bc0d895db021e2a3cb478a9483632d1454b83e716ed04962e885950ebe24fc49e8b510e0a14f41aa85b72aae47c497a8a9107a212d408780970e32576c0fe847908ee218443582f505ee0bc43d3884d0fbe1f4429181b1028604921aac53d0e0a17442778b412d1e0fc49268b4f110e104c38d94872592494c3298c8a85fb0bf45ab8b610b6655fcb6196f30ef24bd42138b4302ea0ab45b285ab023e25fc54942fd85fa175459784ed06da16dcb6191f125ea2dc425a8b6f0a7a2d6459c86b706a90db62ea8b330b665bcc3bc8175055a047c1b685ab16550db67d1810f15190bf65a58b4d0b6655fcb7996c30ef24bd4213817516820ab45a7811f0b5625fc548426984d22cc438a872d0ba213d45968b2f13021654443888524a621c45778b39085e23649898f1284d31f04599400fa45e01ac00781d484470f4c1798713224d07f629e94cd19fa4ee4713416f91622f22056c3d305e62e542ea86b10ec62ea435e88b126a60ec45d783e50d0202b2007d69d001d05b66398b95153a2e647078b9681131c54859407782e213d489784a2801f07f40078a5d149a294403b9561145d01de27785951496260491180770e2a143203bc4ef0b2a05c418983d305e61c4c89387230811003e0fe800f176a05b42db953f182247c41e8807701122faa03bcc3300ee30e20b6cbb504ca309c5c98bcf02e2557417996b880ef310c55d87271361003e03b800e821b16543884077aa7e16dc3be92f5096a0a3436986d50d6e56ac234867700ee1822007c1fd001e161c97a810d02da16542d58c0b0e5a17543bc885f055a2ac20b6c16d0b32) (q (ReplayFast.packedGroup 6 0x1de03481b117d62abc5e188f10e4e5b1c59f83d300ee2e4c1ae8bcf0b1e0c9203bcaaf00d223c4b638b3f07a62f0c5f58727036216941af8077179d0d7e03488f12d8e2cfc3b18bc303622fac2a08979155e04642ef862504e6155c5da8ddb0f8e043cb40435daabe04642ef86252c72155c62882731bb60d7c0da870f050e43d2192c4f502e244bca6d406980d20c940d883770f321e4c4588aad17820b9413085cb14b6217c1ae8b3c86ef1aec23d8765290607ec670879286bb557c35d876b04e2481c47c8def0ca20a343c9406983620c941bb85df03fe06c4192837700d20d741f3cee7151a0f5c556435d87c606c42ef89e90b7a37746ef86bb0f3231d459e95b726ea0d72034d1ed04e21dac1bb86bb00d20fcc69483070d4622944a68c751102364c36d96e880d31e645e68de900d219fa1bbc48506ee0fc4204871529061ca45508feb11620f442c38bbd0e562e9c08786bb090a1da4351837707ce59f41398b31149e376c17983eb10be05ac2f88d3e88130fc43cc8bc087e3102435d88b1090a0ddc38a8feb0ed21a8c39494830eda172c39683e72cfa3384139826f07e21b44a7f96991bb6194c0ba85771e9e10ac8b4887310de494c43188c312c25b22204c48506ee177c817817b130612143b4967d08121e6455644098b961cb43cc8b3d10be296a1f8c2f7165d0f9e138817b28e20f7c37d83cc87c31c5c337841e8763145c28f8fc486ab0d5446d432583620c9459f8aaf17861d8c17988b117ce098430b8dbf17690ebe0eb829486ff42c4795909486ef011c02684d886db29f4467435f890a1da4360919f04de354c21e84d086ab21944b08bb4864b5214192805b80b62fb2192c1b122c609c43b5811917da2abc5e18bcf0e1a170c9a6919d17250c562d3858f191d0bf6103827d824207540d8827c85f72a7c5d8837b15ed0b3e7bc8e9f034a438a157cf791ffa063c871426984d2174c2e88b96833f0abc167819f031239aa167cff5030a3a5a157cfdd206a064c73c42a7ab760a9c0cf81891cd90a9e1538fde85530aa4157819b03123cb2157d5ed1eed0aa67ef903b031e3d0a106c20d1eee40ec0cb8e9c841b08340cd819f1c9d0a9e0c98e7a84fb0f7c13891dd1e922284a429245276a39c43be83e507ee06dc0b5858711e20a9c13e8aca854f4fec2ae861084fb09a42e9835484d35bf45cc41b1840e04849d181d5040e06c409042639d32559c81b4241837213520d8c1b10d761b340fd9245276a46840e18524836309043b5861d0d8222c43c994690f661b340d8825d0cc209c46d2807923424674307861102c2121cadb85870a720f7c92293b523da44dc8ee8acb07ca05ac0fb88f10f0a38d43af82630ba22e145d38b231775098e5db8afb170e2ea45e382f1184909062d9817b2c31081e057803d035f520409040af824202bc01e87b32b9223e435d876b04e20f6cae49207109505be5658789107902be057803d024206bc120816f060e0fccb3a817302d631dc6948bc112e22f3427a85d10d7648743c98653234211bc3508cc90ae64774443828924a64d1450a87f317c905be103839b0ebe2f045568be916020dec0b78bcd09ea17446e389a111d247b452d8069274d05be5568c7704c60fdc0b74241815e2fb20b7cbe50e5a2c043af8a5b00d205bc5e684f50ba21b8c12088e682df1d7ca388bb309d61c4c0b742638d8218744b8876b02f6121468386a284832f9430b91f5176505be10b83ed0d56185c178872d04c622f4a6388210a3e0d7a057c03d024206bc057879702222efc35d83d90e1a458c1518813171e11ec3668abd08ca25f48d040af8f6602bc35d8119155e2f0c47884f507e60c1cb3a816b02de468423d8b9284572a8c57d837b1795081e3968268835f07544ba803c82df0dfc75140af979e34b4478405b87b22aba02cd217024100f609092172d3a00f402c812100b62fb40b78bc12da602ba0b7c56326d502be99195c907ca05ac614405b807a2fb401e8bc1007a016409081d5015e296c2b1899f1746161c138805b00d209c42cc84f517462e4423a85872b02239c8ff857302d62c046448be50c3a1adca3491a10da625c466783cd051a12d202dc4750e5a13d41f9959102d618242b98539110a21c491c85210246355c458805a815f016401e81211746296caa4888b0fbe221c9298639074e1cb427a87b507ca1ebc442847504e25b4c2b1899f0ec21dac4b88aad00d234a413e946b2b220f440b58173015e22c435b8be923421c1c42e822b1d0a2e4416786530cb62f7c35387bb100218a497882a7062a132424d81ae815f2f946ab886880d3296c1f68b00807b5a7402c812100d202bc0908ba526460f6c70995c907e605cc5e18a5d271e221c92983a70232158c5f08b03007a2f9c53c89c90a0207dca25840f0c9e5622057c59b015e2e5c138932307b657248ee83e502d63dfc3d788ed16fe5be2057c59b09ea1cb405787b501f30f9499140af8b364c8cae483e502d60d52034c05900d22f0c5578ba5015e0f642cd938f0f5e237c6528be117d651a43158be6815f166c9c787af11be4be433c870d07b25784652888724a618e42e784750e6e22c40578a7f085e23648908c4f098e0904067845c815f1cdc2cd938f0f5e237c97c867907b232944428865110e494c31c870d2bc213d40578c65192e) (ReplayFast.packedGroup 6 0x33d2344c6ed0a610fc675483f120091a068658f77031a3fea21cccc7095908960268439044a369233fcfab1dbe3fd47958ff08cfb28dc9f78a588cf72c941de8679ab4a19e40c9818f1c9d19e673681a51e5918d61368635052519be23c83bd1e3d199e1cd8665105a3b4451b42038406087c0fa4665a16e3c3486b8fcd1e564272154c2a9077b0ef4115466186a2228a1ccc13b02660e620d4ce871de606a44fc465d97aa1c944c5898f093d196e7f1818f1e8d19463288f1a877b11e42e988f0833704dc29583bd2be9062632d819b03123cd232dcf970306405a328c4bb09823c5a327cee51c31193609d86ac8c9707340e581372be918e63a2964e8c6b4dcc8e582c88c67588c36c8cd3130e12ba287c50f1f5d18ae9ad8e31018918a65968ba12b622bd215fc0e5057e56da18dc31b0be9184e4da8cb683b70a240ed81f489c3116c270927b08b9180e0428181003218068b38cef026e06022faca9d155e174c55145db87f65aba2e7c5510a9e01e22e4c7ef22ce100407e45b58c3a46fa2d5c12b1db116964fe91408b3f010401f8ed88b3b10040e74573a07e3ffc0c18f7c8adb26a4a55455d954a35bc5ec8b9b178a2cd48a083ac8aaf1fa44a945418276148c0e4453f87a62cd229ec1cf026e54e4015452782764f0c3d64525a0063a9c0c58f82829305247a2814d208905260a881491f05148e09d83fb2cf114867aa87f489c7431c7e190af09c63c0228bc8271e85143e79281971cc514367d38edd1e563fba284cefd1f7e3cac84844f3a0023e040c58ea4875b11d41d641e983d2448a278cdef1b99138e795909289bf3b8c7d7902b000e40c21c9c393214d136e1bd8afc89b3043c17d437f9e060dfc7e344c98d364402263d03d032e3a7a0f9c61d2a86041440c8d79126207ca261cb3b06f62ba2252c4c11735128e5c7837b15e5127e22d87b8890f010c01f8eea88f31e8c5d044779fee3dac0c19036823f4ae408f93b9025d11a61f18181010a390a22ec45b0a8d10f64a49154885b3e0c18d9076885301c4afb4423a1963fdc0c78f6a883f14d479e853108ca590220ec5bb04023f1c84a88c12195102687e851b1f910fd68038f8703163aaa141c283286d0fc60c58f84875f05748e186d287273be47dd800721150d6e0ae92d6863301bc56242fd82ae03fa17bcf651d26062c7f9427d82ce1562130d41f02c641320f2c47f13260792105c6bd04da0b941d741fd80ba0e4a056c18b1f3d01a6347828929fd00f603480ad001e485c01e827d015b48bc056416da4ae52d2056c0ad007a01a45228bc302da2efca4288b1177a1caca4183d115422cc4688969d149d05b6056879b1785016e179805a802b2ec400a8bca815b48bc130816d0b9207f40568aaf0d621cb41058aa30b1e0d54215842f12562aa2105c1fd015a2abc0b68261007a2a7c39685c90a761ca445885b515522a6c217917d11a107f613080ad155e1e6c55540ad82da09842ef803d063202b42ab85f505ee17242d0896110c244f40fe872d0f3656041058b3b07d20fac215842f15fe296489a8be283fb043c3b28119167e2fac3b182f307a653340fe8dd9296633e217bcb67176902b618c826102da1724034835b015a14ec4b0801510c22f3c426872d05fa45a2056c5c9176a2ea4597872d0b1e02b417b435b807a1c5418c826102da0fc495f896110c2213427687150b920d6c396820b085e2bbc59c885f2d3a295a1adc96110d620744338639167e2e4c4df930511a20dd45f0835b17cd0fc618c8bb5165e09840b685c90e5a5a7417b431984c205b401e83190a825bd41f880150f362ed21f8c79b179d0c660b68261007a0c645f58bb112c2218489e958106bb0f949224319a90a00f217ec42b085e24ac5e4416d84c201a41ae8b990b8613d42c7876105fa2e842a08a9d0e0e05b401e8b95063225840878b2d10c21c64911868929b6269c0b583f515e90d76130806905fa05b401e8803165a0c6654e82f318e61d8c5d085410bbe1d945ca85570b42043c0fe87c719f237643bb86132c350bf60b68069153a098401e82fd1732170c2c787611b9e2e543898961021e218438c92230d12536c502816b165a0fd457a873506b90bf63638a4b0e2a2a74401879121662cb45ca83e50b0e31cc276915682db01a413085df27d2098403482fd1732163c2ef8a45174a2a7401e8b95063205b44b082f1165a218457a922329b605ac21442fd80d209842ef93e900d22a74130803d05fa0c665d2872d0ebe29145ca820b1b7e10ac30b892b173d0bf617882f315ea1f2c596426180b20bf202dc171296a495cb51403da45e016c5568069007a016c3cc8aae80b701a401e85df250e01a401e8a4500b609843cc8bc118760c641058bb286ab11d4aa48f13110e17fca28426180b601a401e8a45174a2f0c5f38261085e082c5da405b80d200f4522892b0856167c02d879917822ecc396820b92c24d5c8b4405b80d200f435b805b17862fb41058355194901a68c4806886bb0bc46df41298bbe04a20d8c44f09c501de1f98c7680d31aec03481b10bbe4a1c3b281fb00ee1e6c5558bbf0e5a172c1af8bcb07e211eca1f91a106b90fc62e5872d0f36177c9438b8f11721ebc11483e5248a2cec42f920086bf12148b1849f06bb2cec42f8a58864b557c35d8271240e23e46f7828d2dbd)))) (q (q (ReplayFast.packedGroup 6 0x181c29a86d5110652bc14840e9807a064c788803d032603a407e896f2b360f8c0bd88510022485c1c9819b03f203a401e83e301fa25bc1c9819302f6566c0cd83110b7d066e30781330c221b540cd85bf0e4202a4335439381d203f44b783e302f600f40c988510022485c24e886f062216fc0fccd41119e06763c488f081fb00f40c98f11033a00f40c980e907c6214400892170f260aa40fc80fc855300f48de82a91bf507e643781cb076a0a3c43781cb07ee04dc024827100221a2c3088821242a14aca5881f50b7e12aca9d8f14833b00f40c980e907c6214424e81c9007a004490b93990f2603f64d58e73077a1a2c90a40e9807a064c788803d01d2004490b8193033a05dc0b9817b03f20e4c02481c1037e0f1c07e8ce70c1e16fc3c986110e5e52c42558dc88727064c30781f91a0a00f40c980e9033a05ec00892170bbe16fc2478793080a519c30886d50e5e20843f4854909562bc41c984e31e0a0ef481b90c308aa20da1c9d57718d6096403c897107b2248a0fccca1033b00f4074801103261eeca1988510eb621bc0e38049026e35d42df868b0c2212ac29594b10822029c01540e9807a064c78880e882df0b243d440fb9cfe1832074c0e901f6070401e922f027623c48b7813707ce064c0b7816b2bea48cc96c879f0f5207e207dc03d245e03a409d916f0eb621bcb7681ca81d348bc07481c9039a32844378acb107a1e24478849106e103a601e819307ce0f240b58ca11a0a070c2cf83e5245e03ec131802f033a092420e84f725b258e40fc915923ae026c2a687b1032e1b5407487870cd652bc654845529be0c5a0fcc8f105f622745438b070f9a128a07dc1c3245e177c289868b0c222bc436a854901f610742b1876925b24fec03786d32cfa264420081f9069a19141c98f0509c6137c2eb87e71de1107630885490daa070c3c9922f22ce1fbc36986bd0d6e191420084451f150f260e3886f0eb64ee43084193807a21ac2348193041e0f8c4258755036606ec440419388d200f44358193083a42343aa81b303761bbc1e4441d88d207f40c982f5040216ec90b94170f8a1e4c2d2910083270f9c23484292a4e07f401e811f083a04cc0d981b903764a948c58192883b21ac02b803d245e0f9c23484292a4e047c39b8513211a1e4c36a865f0e9212940db9233124208d429491d1083912968c594eb0b4a39a2234c03d10d62224234820f07c6212c4b7875900220efc0bd81bf24c216ec100865f190a125c7af4469911200f408f8469242e05ec2dd87930dbd11a6444803d10d6047c1f3850f027604dc41781c10f22129444d8468894b06fc0e085bb2da218c44a587a9207e43ac77e85f1094a439a287c3e7007a21ac08f87370a2642342a8854f1116566c0e6850f01ba350c3d3967e8a1f0674131883d0492143a445c03d10d642342a78551023e222c7218d43245e1b7c44dc68b23dd1b7e10086de911722240e1803d10d642342a885bb0b8213dcab28d6d0a6e18c48e38c6b1b261b52444c03d10d6047c8c594eb1bf6351c42a820f07c6212c1688759242e04cc2d284651a852206377967490e7136c47885c70b9a08ac8a5847890df1e4c70386d290d748bc9434869a76e0f9a433c3d310cb09940864813902638847df83532121218e2e7886185a232c43ac485f898e1e2481c41979f023a940cb904290bb462c6a34855a3161fe2428d467257114362868e9486b718741ad4087810e124c206802a909f393430285ed20a516d67e58f0b21aa426c79590b483e71d9435b85b503e50c4636986b7062121362a5908c9097083c846431191060c42416c7ef08891ffe71e85ff0c0a1ffa413c5cd0b8e2c2a286c2f70e3214340c58e631c823cac74748218da61b5435b96ca86231b541889517052520760c28ec08d931a24b4f85310de61bdc364481b9d0614c240bc0470a6a14c479e86f30dee1a6a046c1c70a6a388c0464815a2a607240e3840110160c94a7d463b8c7623c2123c24b048e41c2409ce2106a20d3c7da480b85ca1fa2401c035006641fa400c1ef2cb91fce3238db28dbf169426441938cf23a842bd819305ed199e7b681a51d35001e1cd92630dbe199c3328f771df63ef48558a41211e05046fe80068fbf598c34447cba5b608ac2c784da8f8f3dac74c81a5219515ee2bd940e8f8b0f9c3e0c271052915ee86590b11e063aa416dc24905b508de97d857b046d1eee01e811f1a8d1ee629886890df633c233fc67f1ff51e9e35e95710cd61b420c9c249032639bc797419383261ba472044e781ae139a3d1c61d0d6e1b222c4c811244216223cfc4010f0b1ea4860464b845623c42e384db97aa136c55245c983f65b14a7d80850fde192c2e4848d0d7a1c9a397c39b15960ef413145178e461cbc57f426384c656d428b4745a2de4ee4a5192e90a691cd6a93842901c64b44adb4727a8c6468420047199e4a3d747668f2b1ec9131e2638f788a2f145c81b471385f60ef467147119ce60ef44d5470b8f523a82284d0c10a1242b2380c8ad102239420a9c15302963e0a330c14b0cc11b8e02684071aa51b767478f5d032e40aa364c0112be119860a28f248a1f098c68286610a1d14fe29f8aa48467283c7c042239b3a09dc164822304651b0e0158ce72bcd1ad63d991bb09ad1ace29a804d19dd1a6e06084cd04de) (q (ReplayFast.packedGroup 6 0x6540d38f2c820300f402a91bd006e03a401781dd000e039c07d8549063a213491783e708460bdc1b786fb01361b6a07dc0550c1203a202ac007005e03a401e86070a6a013402a84351b4a097490e4055807a03a401786070a6a013402a81b701f6113421984610202299c0bb904a820300f40748527006e21342ef922f000e144c1f3810121923eec7b590c301da1414656410185ca23c41f3863b022213647be40fb807a03a401786070a6a013400381dd0db5032e47887a916a6044202ac03d01d200bc303805527b616fa02ac03d01d200dc01786070a6a013400385df245e144c065844d08ca11843dc86cd0f4a12bc1f386bd10160a2c05381cf08020d3467781e301f601547fb90c91f763dac8618505159901563308101021643fc83b842d0e820152085c7430a8d0406330887d10ea1fdc668812b1e4a04047d940fba1fa401c7e48ce308b1032e3038535009a039c0ee8da5063a09743118f3c806f3514017c0e9000e00bc01b817b02ee032c24e82e505da031419287ce819703a4307802f006e05ec01e801101d2001c428884d245e16fc06583250e5d032e074802f006e05ec01e800710a216fc42686110a9225f4a338405091e161c008876b1a0a48bc0728e1f140e0a0c18e82eb05161b6c447880b1aa21b2c6ca8d8f07ca032c07d90371df2431c86790c51b7a12fc123934881f703ec08581991ee23dcc25d894682170c5c327892481f740f40cc8f78819723c428b8152806f00f4017801101d2001c428884d245e071c8a9881501c2465c4d587f91ce616fc19283bc805f001c07480fb07ce0f8c01e88511a0a21342ef922f02164b64b8382630c2215242a6802f0fe200dcb1c80870876070c326402f832e00bc565803d09ee48bc2898173069a475c04d912905c21e1c6a884550386032c0c9823f04961b746bd898d0fe5064e2cf923d25121f5426085aa82e7021c23c82e705d212ec2608d8f1ab63bfa085c00701d203ec01e94670c22152407ec2ed143903ee1f1803d10a2071c07d875b1016240c2df9467157a10d472940e9807a48bc003886b023e212c84694890aa2153c42e80e902f616ec1008e430992281c2d240e990ba03a472180e527f60bacb508bf881d313942dd408788021ea441e4007807a064c07481dd03be001c2a588610cea1d62003c0e9007a03f43a383e3242e004413880872d2a042c0038049026e45bc0d981b9037633645928679253e35f41de4007821603f41f1803d010e5a541388011242e064c07481df03ba0c443c982931a8a24bc30485490daa05cc12c8079008e19bc00383b90cf1042e01e810b22de021c0c980e9036603f41f181bb253e06e4024828f2d2a004490b879324c608dc1bd86090a92546411c936b21ae3fec85586e91df5042e01e819301d2021c6a280fd051e0f8cb4a8011242e177c43787930c121b4c34586d50d7a1adcb6582af036e5b141bd84ad238e042c9b590e2855f03f407486d30d6e1af401e83e300221b54b6581930a9225f40439695242e1d1c0ef81dd0bbe073c1da82f7055e042c0268cc50cd61c82085c32311e200c4088810b26d6408c7ad90ab1df6450c86e43239eee3dcc507859285ef23c411583bd05f63244088408781fa0f8c138803d032603a40ef81dd0c0e021c19181b305ed0c8e04380e90326181c07e83e304e200f40ef81dd064606ecb3a8173235d0c8e04380e90326181c07e83e304e200f40ef81dd05ef14d40b9c4370da9021e07e83e3010e05cc0bd80e92d8a12a401e81930c0e06cc29a804d11f20bdcaa34087832603a4303803d01fa0f8c19181bb2cea46bc02481370e8e1be494f808703be1c040dc81dd1a8a0a3c00892170bbe144c36a8793246608dc35b8cb1238e08e4447837b090e0e4c1e483cb021e044447843cb91e22bdc1f68a4c87933cb476586e91ec50e4e86990d11eda42a486a80db029a141424f437b91e20ef4088867d150a13644e28c7a864700f40c980e90c0e14d436982f78daa1e4c35b84651e79054e478822b08f223d417d40fd81d200f407e813b22de06cc0dc81bb0f2221a40a9926303364edc31d419b9efa3ffc0c790e882a703a407e81b3037621a48b78193007a144c19186071d2a0bdc0a9819a864703a407e81bb03664edc01e819301d2077c07e804903661c040dd8791037245bc09d81dd07ce181c3c992630daa19ac19184ab0e261e12191c6d52a120084a7396e283f3047c01e40fd81d2064c01e80fd0f8a07e400883932d2a0f240db8323036a1f1c2bd822b0b362fa4556837b16010f260c980e90f8a00f41c981df03ba182436a88830a922b541e593b9037a14321c9c60706ff0dfc0db8177078e1aca1bfc535009a1ee20fcc0fd0f8a064c07481df03ba00f40fc81b7064606d41bf857b0d16182436a91ef0a922fe4497866d09690dfe91781df03ba181c29a85270daa48cc2328ad50f5214220fcc0fd0f8a03a401e81930a26351474a82f70cc2066c8de936b07e1066e124802f0bbe181c29284f30e86116c06d896710f503f60c980e903be077401e80fd03f2066c01e819301d2077c0ee86d511060f3437d8537295e55da0cdc03d032603a46a283e7033507e6b6286d30d6e286466695aa833707740ef80fd10de46f421186090daa1e4c2a48ad509c63c141bf87190b26063c2608edc81fb) (ReplayFast.packedGroup 6 0x2041e887772d3a188437e8d2705de44749f4808717262cfc52e8be7155e2ed426e84712aea043c7c884a11cb1021e2e693c902a5020607d8c2a80b713dc04d813b038e347c8cb4037807a0054008813b006e34543264037807a00541fe801107ca0fec2d28101010100be01e8007002a04ec1fe80110a4e5a7c34483fb0ef60f442d2805a802b00dc00a8193005e00dc0da8015007a35b400381b303fa1d9434485350ef210ec2dc84851022354c1379210806f00f4003810b002a4624017816b000e1d94074949d006e4cac88e88f1279225a45d8856b010e05ec1df88f9179646742e3907c810f2aac0878aff05e24624478851707a2001c59d83e91a7e10c42f8835f19f500de01780e9293a001c00a803d231206ac3bd8263159632744ac864b006e162404340e9802a46240884015800e00f4085802f002a06cc003803d01d21f7c3bc40e9802a598c01e8015005e06cc9ed803d005e00540db8791000e06cc29a8429033a1ddc0da81fd0b7207ac1df88f901d2489c56d86bd05a655443d241eb83e620b20cec77d0ef6547c3444015800e00f4085922f000e00bc088949d0a72447499593e911e200542e693c92d864fec0a9cb8f09ba343200ad11d27d223c49e48015155504466c8911c805f001c01e8111005e054c0c9d4890f25054e0d5918903fa1d940fd93b518ea078409985350d3608ac20082e5059900be0888007007a06740f5802f0e2a054a017c03d022210a401786bf0f2206ecb318f3c805f00f40038111033a07ac0c99663005d064e3bb8d452de619ea074c5a501d100be01e80070eca04442148193033a4ed41058133037606e48e186350d1622b4017420b800e4ed401e8765022210a43bc8193033a07ac0fe853527b63cf4298843f0d6e1bec27d85b904161a84663868b0d9a0a24aa881f4841707ec6978727005f169401741eb800e520c00391790222549c01e877b0dda598c2988133238607aa0cec1fd0852549ca0b92a502661a243bd819d0eca07ec9da828d20be21bc35e859c8223001c01e81112312452c08581ab023e39cc32589aa83571aec3b281fb18ea56dc3c982830ee10446003803d059e45bc0d58e731356042c08841ab8356001c91782d083570b3c01e82f722de01240038d4718964ed4085932b0e0216e49178557041606aa17bc03d000e042c173cd9119390b469da828d2466155a167c03d059e047c739875b1356212c088c8732d2e0442167c1c7039253e488f855722a621ba157c13b0d1214d429884f90ef60a3402a425584624a62123d6c32d3e4cac9fd4233918a130403e80cf229d08aea4b81cf0d3614d20cec6bf1e79064e1ad874482e7152c9bd416d950e11e417d867d10ce130a0a9c20f0ea9044611584db0b8a11e2074d3e901d223c2085c7150eaa083c3bd410181f614fa02dc05b27d103ee080879b01f5040655583d3167503a69e480e917a903ee6138b3e80b702047b380fb179e2974557805b167d03ee3cd8b3b07d62962074c6b10a2e1e6c0748aff0f162962074c8e723fe1e6c5e58981176102069f4808117aa2cd45298bd91e7e2f12040c0810f362aac5e58b3b0b1e0eb2040cbcf14ba2abc59f816d118d00be01787a90f95015636a86d308ca1adc222402fa7d233ec478855d08ea1e6c5558b3b1bae2bfa003c03d000e00bc02480550102152c168875904ba1194065cda51e21020601e8081242e0154017916f026604dc09d8049000e032c0d981b9037631dcb3a929f01d20a341dd80fb0cf6181c8d786db086611943d2853c81f7395435a40e9810200bc06581bb03664eda065c03d00aa00bc0998049000e5bbc36d408180aa00f401781330092001c06580e70102152ca0e8862810300f401780cb03761e440d983e707c645bc09d808107ea06747504081807a00bc06581bb0f2206e40d9800701ce0f9c1f1805522de04ec02485130e020204085819b11e208ac4d987890b364402040c5df01d23fdc86690c721823be406780810982142a074c8f1022213642df8f871ada0ef2065c055007a3c44917803d000e00bc09b916f00aa0f8c09d80cb038203a4565819d107903a607295f525b24fea065c03d000e00bc8b783e307ce04ec0248c4b08ee1d6c6a388f101ca1c0408884d90b7e33b47c38283077a1b2c90e4055805e00f40998049000e0154435820f105e14bc3ac84650db50156003803d005e04cc8e1916f0092032c17a886b0b76015472140cb805e45bc01e813302760124003886b10ba07043c88055010e0b9c174886280ab03941758862806f004447888730b8e05ec115402f800e00f4074802f03ba039c1758037243a1ecc65889650a6900de003805505d600f41f18011005e0a3401b80e701d2213491780cb2d2a19ec0db82f7059e067433390d681970774303853515d632c43d2921506ad0156074802f03ba00f400380fb0a9201543d986da80ab03a401781dd000e039c01e80fb00aa06dc06582eb264e363c8f540cb81d200bc0ee800701ce00f407d8549063a01540db8371036a48bc1f388130196433486390c11df21e242608b0c81970f9c074802f03ba001c073803d01f6152418e8055036e0dc40da8037109a48bc4788479020201346c782e104aa032a080c11109b208cc7c3405581d200f402a8037109a48bc8de810100220bdc085c6810846))) (q (ReplayFast.packedGroup 6 0x4b8ca6286130f2215a416486ef2cea0f9c1f1870a81f703a401e8007002a0dd4289941f04c2567c06f813b00220f9c1f180fb2d3e03f68b286d481f716ec1008fc721ee3aa488095ef04663c0a074c03d000e021c00a816301c6507c2a58091027603a2048c5350d1214c40268c5f127102360d98530810f00540038163248253cc36a4067974a29745e78bb510ca2cfa00ac03d000e0054043854b00cd021e00a8087007a023400392e7002902361079482810f001c00a8167007a021c2a5811f041e1d343a7854f10ba023472186d525c6157c008956501f9023601e8015010e153c003874d0a96059c2dd876909ee5594408808d04b622fc97183991d1102360438015000e1d3c36a4087800e0054033d16512ae1b5200ac611007a001c07d825b073214d43448067002a1d9404387510a621bdc27b84f9290650a4046808b1f3502368a9808c802b019c01e800701f6096c1cc8535009a005408f853110aa1bcc37d84f70116206c35986011c8609ec0ed4067807a001c07d825b07321a241a581010eca019c29884f70ef60f4424e8f4d0b0e36448ca406784b60e6429a804d0d120e6c47d924100225a7c033812f0a62459c04887a30dee35f479e4101800e03ec12d803d0732043c1cd83fd250d03ee308803d000e03ec00a811f0202044438a875104be0e6429a853109f250a4369411190aa070c0df87911036125c4678e151a81040601e80fb002a001c08081110eca1c543a8825f073214c40e686f709ee13ec3bd83b91e9a06042dc86d92be218bca1c411181f600f4087813b007a03ec0878133000e531436a410f820200f408f8015103607344b78e42820300f408f8015000e0d2c12f87510e2a215207dc611010f001c1cd83fd02210056003803d010e0214033839b06324fec07d8611002903ee04281bf03861a2429a85310d661d4437986f709ee13e48b3827b078e50a4266828d2846454200ac03d010e001c042806707360c649fd81f901f65a84301876b0202080424b8b6d091e1cdc289810f051a502424e80530029043e78190f70992052487d84c1019e138207dc08500ce0e6c18c80fb02034fec38a877b2d9e418a07dc81b026603a6a6280c7a5c61b52033c13b00225a7c03340878c22001c01e81f9010e031c0748d47051a21ba074c39b29f6020c4da83190952462c38a862b0ea2205c09994c4818f00f400381f9010e0e6c4da8319038e0d2c024813304be1c043a8871523160c7c6fd83e3242e350c2d240878276150418581c70a6a14c406380470de61a6a033d1670d6500be22d927d08b900568bd86d50d1638b431684ac800f005401e802f000e04ec3c9921d18ea0baca338d831962016e2a48534800f001c0178015007a016c08f801101d2019c0db808680cf00443f7813b2c02019c0e186ac81d322842d980fb1e99019e308854900221fbc8b380fd0276015436986d50c8a3e2a02dc03d002a001c017811f00ce016c043c5270f5a181c377877880b700f40038015005e07ec09d811f0202019c02d81dd07f6021c2a486070ef21bbcac196db25321b6c40087f30da9021e01783e5007a001c00a81fb0276047c080817300ce016c70483fd00224564344853509d61bec27c87790ef64a6402a858707a20ae4112828902a603a42fa8193021e3cb4043816d17d5064e5ca8bb50ba62ea20b6c16d0e56245c0b88b3882db2f2c3da8eac82a7054c5d08b3b15562f2c17981710ff6174c5f541538e861d04870908306363e8202dc1df02761d9415780ab2b6e152430380230d6e016c3bc4067827607240e38d050a4639ccb0080470bbe144c30885490db6019c68b82490fce0b7c730880f0fa63ca2080c13b260216dc377871b2b061a24b6d87ad25321524a55898d020206dc3074101861610e2017c03d000e0054017817301031e4c90e94670f66097404081df12ca32c429a81b909ad02063c9921d04ba1ecca3391890c2215246ad8de705c2361c2968441080219dc24e9178805f00f40038015005e13dc3ee88a10b6638247a691ef2afe1bbcac188790d42354c04081df036614dc34484631b1e080c94540fbab0638242d9957f10f213dc04081b30a6e1a2423186db00a902062d9860e805f00bc07d81b7000e491404040fb800e4ed404040e99d3e3ff40c58f78810300f4003801502e648bcb4e8080810f3dd439f8f7a81031004478862919f61ea40b685d321b1016e22296da805f48bc01740378d7a0b84369402f806e00f40038015194205cc01780810e5e0f7c01e8007002a00dc6508173005e020439792d30eca1fbc24681fb2cfa383402d4081a5a615342a493fb17de172436d806f251e4e5438d899080b723c467d87a902da217a01bc03d000e00540b9802f0a924ee415487110b6e53ec0e5876512fa00dc9da8556806f0afc919402f8c220056003803d021600f400a813b000e1d9401786bb00b600dcb3185270d1206f43bc8d6d0b71016e09d84f7229612148eb809b02ea05e421d88110d86355435181ef253100de01e8015027600bc2ed800707fa06ac35d811f00221d9488e8037267e4abc534805b2be2459c377825480b726ac2f68e3c806f04ec36487fe805f00bcb31802f007a00541fe8007023e00443b2803709ee5b0c8eb809b2a0e4cac99f911d08c620444a2805b02d605d40bc824706da) (q (ReplayFast.packedGroup 6 0x306a038c49b1c3500060298003082601c488c800080e3002c235897c8003177c0278053000638a422b8071197a386c24d80d509d2216c42c88470f7a026c000950519fe01fcab68d348137014c0388cbd000638a422b804f006a026ca178d452ada03d469a8d1b0322554c6ee8937067e370c1228d7e8137014c65e8e290dd61de40018cff02a614140a681a300a61bac005861d0c361de42ef8c031802301460387030d4a1dd446e9253013a10ac1ce809a813b014c714804f00063844201841903660862038c00300a638a43758779009e002c7f296c519fe34d42828071031a28245058797013748bc08c407180a653ec66b803f1c52013c7f28cff029a000c22b80351bba0a341478dab02aa35fc1219230809f013c04d8070809f014c04d821b009e026c005861d0c36014c99f809d1c761e3c0fc409d80165682006c00d001627c2027c0530136002c30e861b009e17cc0fc404f809e014c04d800b186a35ac085871e809f014c00184132232014c04d85f3009e07ec479404f8136002c02985f32336187430d861f1ac238a470d804f02a20274a878465246e144c31392b11b32082c32e409d80a6000c30d809b00162f543928c59082a358471481511c2232d471b409b8c1e014e0298063001625f2038c00b0362013402580490dee186c30e809b0a0e02744ce89971332266c32a884508bd014e4868053022601c48e14113921a014c348878d001606aa053c00b1ae5014e029800b195d014e0fd805280e3002c03a897c80a7014c6f786eb1fd616fa029c11300a61bdc34c86110b0a161c2df80530dee1a642c286910f1a177c0538cc3048204dc08e807082271844348878d0bbe161c37b853102be5b1497585b1022602bc11d807082bf1bdc29886910f1a177c2c386990c3a187c2c280af00e21344a8786cc823b04dc05740fb87ae2cea038c00b0c3a27544ee89d713be165c4e8402d8f2e277a005c0fb001600b4348815f0da5002e038821d009a0124005809d121501c6a6b8071005a1a444b286d280e31bac3aa802d121a039c375816314dd00b611282130df201c41a281f3005901c6016805f003204744868cf3042600b4112800b05b900b648686eb04261d4c038846b044a002c123822b19e600b411981610abe3b22119c0030826446467482330f1e17f466f84991ab108ae37c83450686058493b402d921a084c112800b0006104c34c8cf30456526c016911a845708ac123c90d0dd6084c3a9807108d6155436d423f8006104c88c42338006186c5608ad7156508ae11286eb2a8903ee00580030826446407d420f8a96083a112c90d0006104c412800b01f5084e3208070841708fc11e8d9e821738ec2fb8e3281f7000c30d8cb280e3530c308800b13b100ee44f89d6801700ec00580712912243204ac20f0ab101c6a6b803b00161d3c235807102c2156401d800b0dee1be4375810b041e082c79984d3012901c601d874f00161a4437c80fb068e25ac369403b8dd61d5403886eb0eaa00ec9ff86eb0eaa084c37b800b03f6134a109c03b0016492449b8d2112ba0804724409584023924690403b8dd61d5401d8071812a01c402e8d9724fd0256005941e8077002c00186990dee0254109857d007608ac029853103f6080467f8e371ac2346c28285eb0a323122109c2130016000c20986990c361baca6184af0b7220a47f54213812a002c37b8053298614c40ea409580161bdc37c86eb1e6602540059249087a1512005c6910bbe084c2a5800b0c0e08ca005c6f90dd61bdc005821329ba3ccc2a582250d22091c3c68f4104d20462109c00b0dd618443aa826304aa1bac10942638dd61d543a886f7043a098c29742479ace34e40c28cc08017089400184130d321bdc30e861f048e15f4259803b04f6152ca068729125e054c0da8cbd19fe38dc70d8e110366335c06a800a84f71824123c2250d2209ec2a586070f1a3d0408c8d03048e16cc134424784f61a443c6854b048d09ee37b85df0dd618443a8875504be058c13d800703be4e8c658852f024109ee0018413044a1a6425786eb0eaa1d442df8255043a19c4131c9af1b2d0956348878d048f177c057400b88aa002c68d42338f1a1ca40574225844a152c348878d0bbe07ec057422b8a663572112c5df0d221bdc375878d0ea21d5412f861101c6058c0fd8cb10a5e02ba105c6eb040753749ff875482a71a6437b8585125e34d465e818b19fd033e067815283f3474c5ea41f38032017c08d41ef81ca0a0cadb41eb9a56358c69181951a99076e6808d630332377a0d8c06300c24b420d5c6910d9a3174a61911c834b1af4970419da8963e241174193804a046a0b6c3f9250d054e25f81b0822b4eac08a41498d721b4a097c2ad05fe03fa08fc3a916b904460f78236815b3b04056901c821f1bd4081873c80773e9401d40218042005c00f82731af9040640e906481d31b4c36a86b70ced021e76388cb1e960694740403d8c3a1da424293a8802b368c6658db51b1a3cac6874007807a001c00a8163010e03a407d854b0132077c048813b298903ee01e8007002a507c071808701d21c54130801101f607ec107969f011216e43a88765027614c427d81fd2b3e14d4319862f18d503ee0749483010d03a601e8087023e001c00a816301d203ec2a581df012204ec0dd81b30372) (ReplayFast.packedGroup 6 0x12b404786d50f4a001425880e505d6027a050c13d13c1027e4f98608811f018c00e828b011e1092002c3bb0eb200140b18610800b0eec3ac86d5000a15a437682ad22b24b8a002c8052a7e177c00283b480f7054448240058daa0eec17687590b621b3435e86970f4a487440288b12a7e123c2ef87370c22054425389050db611341f080c508da01ec2559181295a469c1a68aed06d24ef40a9809f01423c7476191250009027e76d8e671faa027c7ec41539f3239747ce809f1da902860768db90d061f4428d87bd1e32028475d40c5894e1d648ba844b24f212bc013828d0516046c062893323ba4b8a062c9b72bea031420081bb069a2bb44e3813d21de3e1c7e4805121f904f61ea89b8818b073c09e8aed138e0f0c5bd89bd21d501ee1f0844d120a129c4db875904b6161c247846d0956106c0a981f7018a06f403d829705b20c3605383c313990b6688793911d690a5e99196752b2238020a9c16b036606dc0a99323061a0dcc971415382a6389428a8a031436289c16c89cc82a7029c0a941f7936e1d641ba83bd15da56441f18297138e07dc1e1889113710f0e1f589e2877b4b8cae487a908023ad465c93f91e1d0eee303854b100a54fc2ef83bb01ea02bc48243bb8a962014a9f85df076b02bc4f043b1800e177c3038535024201649d180ae875b01640bf43a988d601e412f95d8822b0454462439d809242621c1c3dd000d0dc63b191de8397072c0e3813b080105fe0bf80ae867706dcae4432385fe4ddc57688a51ead0b8e30b873120ce2362139c1452a560e0a112c15d1c8d05be1b8816e80d7001c03582ff253105fe003956f00d505f613987728233071c0e483ff018904463cb8bb081eb22c430885530aaa1b6c3b686110a96054407a922f0aaa14e436a868b0ca6364c4d68119022234b42df41198b620462088c6110aa6155407a86d52d3a1d3c3b6854b02a248bc2c386d528da220c02b876d046e27b4088817d0646271c4db89e307d63cda0bec3e313d636cca0a411187ca04441918f3682230f8c4f582ff1b6630dc1b781c505c503fe35d8dd481eb18442aa85530db603fc30885550eda1b543458d9301ea26b436a854b0e92194ca36868b245e14e471f82250b62362ca2a857702fe044420883c702f903d630885550daa364c34589ad0c221b54329922f0a9614e43b680f5044b054408cc9d713a627544ee89e313a213bc4a040f58c22015c36a854b0ca651b407f922f0eda161c2d881191aea0f440a8833b01e904661e18577044903fe30885551b5e18442aa85530eda03fc36d80570daa220ca368d930152014c14a82930c5a0b4c1f140ff8c22152c91785550aa6015cb76811905c203fc3d2876d0b7e0e743a681591aa10e7679d85851cb6354207fc7491e4203fc0e641198c22154c2aa922f2dda1db42df854b1c7e015c36a888328da19d43a4874f28aa03fc11b8ad9023231c408285771e9e27ac14a439b849a0dba1c9cbcf11fa2e4a1bdc66b0d990db6664965500550dae085834486c3444c88285051f1d0d7e6738254824b274c09289c6835706ac4ef435b873e2ae2092c12513bd0d5e5ad83b108110d2e0aa83e2867b27444ea8c8913b90cee69282f507ca0f4419e833b13a90cf64fb89e5097a27fa19dd58111d6239c92987ab11b232945114021855a1d5419382b28003000401041ef800207ba087c001021d04be000812e8653000466242fd80020bf20acc00102b10c9600085668647000458a41d78002075a116c00104590c7e000862486370004908431780021922185c0011d6d0bee000952485ef000424942f18002338207fc00101fd0b7e00095f085bb000474242d38002392a168c0010e790b3e000858a859b000460e42c980021f8215fc0010f290ae600095b68567000441f42af80022062154c0011af90a0e000919284f700048c84269800259f2131c001233909560008a78820b0004082424780020cea120c001099908fe0008328847700041b04237800246c2119c001288108ae0009370844b0004a21421d80024e2a10dc0012371086600088e484270004351420b80021bf2103c42f13b907ee6b289c0827304e435941f9814e26da0d8c6970d9906b60118029091232ea0d5c9c72b622702016c9e1005a278a0a9c9d713aa054c4ee415f97d22c04ad88b3c82ab09b41728ed726e9054e3558c2882a3177c103412584d6270208ec0d503590466a7d81250395044e000833c807b12149f284d509fa1a5c01e4111800215dc50b410b8dde1d5207aca2713ea12f450640a787d6271a01ec03d0b05027670182368137213442540058192001203fc2b3022101c62f28a7c80a70bb463540038a9e000a027c16714d900360a3845080171bb449c40038d12317a000c0530006000410d4003a9ae0004001804f014e336a001c0530006104c88c80530002013c00180711c76002c7f2800d1979002e0298e29000633fc28281fb0016187430d80531c7607e4348878d131101c60298001009e029c0388cdd19fd01c6029807f197a000c03880531c52000c282807f197a013c00586f717fe279c2a1818b011a34d203fc00b0de2013c348873480030004029823e8003014ca5d805300021a6437b836a80030004a6b400d80e2014c027956d1a6a351400580030826186c00681911bba24dc19f8d3d0f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c72287f9031632640048679049e0d447d5815705b6042404b81e10ff1002604b810919320d340d183f10ff2062c0b18009283e001c2ef831306663fb41508ff52b521e4400d817e85430324150824305ad002604b87f901ce0c647b490df06260ccc1508fed0486002432b424f812e042464c8e450ff219e412782db81ce0b6c7b4424f8212025c3fc818b0cf20d447d58157069e3fc40a585df019200fc1a68031000e0b6c7fa831d049e11340ce829b2c661f8c09087c30a26152493287b7015a0df42a3449f9d72144c8c7449d8ff209241218679112e3fb224dc519203d12663bd85ba81b303c402080d92879124e1828342892312442fb85e11ad112466b185eb1c711236189800688b71b143d443b18372184212ec25d0761110ea1786108333116c0c381991e6110fe170826d052a0a4405482090091103e0d981bb276504d67769411226a10fc09a840f0885121e27f802a840f081c4e8447985ca09b41fd8293238a224a23bc00501d111d6a4c81e088db001c4e9446b8e0a1c1c3818ac288d310dc03a842288bf0a1ca13445d9c0a490c32d445b9fc606347a34459aac2001a22bc007139d114636094a083db500c0f68259175a58c2225c38b041209d2222caf7165e56c45d8435b88620d6a21fc13b2c2109beabe81fc84a713dc345858484571104129405f80be08aa00bc01704dd0ea600b83a882fb005c0be436d802e0db21afc01706bd0dee00b837a806f005c01b40f5802e03d20d6c017035910e600b8c5a886f005c4544431802e173a216c01708710bd600b82f48857005c6d24423802e29ba110c0170441108600b86da85c3005c170441d802e565a20cc017209d0b7600b82dc882b005c7a74413802e156a206c0171b5d002e00b800a8813005c4b24405802e364a201c01715b90ffe00b8d8887eb005ca9e42a9802e0aa21f6c0171aed0f9e00b8d5287c3005c68c43dd802e344a1eac01725490f2e00b951c8763005c89d4391802e33da1adc01719e907f600b8ce683e7005c67241d7802e0e42057c01713e501e600b896280c7005c45d4061802e333a02fc017198d017600b8cba809b005c8d6402b802e00aa024c01700f1011e0eb8496802f241400b85df245e01343b683b1003602ba00bc05f00ba078400b4019857e0d1200bc04d0eda0f841ea805d00be01841e5890500c607cc5fc8017009a1db402380490032127405585bf03f907ce0f985df245e01343b689052aca02ba0f9c3e107ba55940ea4019800a177c1e5922f009a1db4482805f00ba011c024806100c6001c05792d9003207cc5fc849d06b5006648280070032005c00882c903010f86917897887bb1e6402643cb808e1b9a1d8d22f079601320fec1f31c85003e1fc800e809b25c402683b10b6607f42d99565204a0f666c881d4876324140fbcc11000d01364828007055a1de402e805f00c207dc0318bf9008e01240e3890500be01740268049076207820fbc1f712090f564b8879912b50f4e29a8500879725e43cb896887931ccc45543c38ca23c7a1d5c3ab172504460888bb484a70f0c3609625270e11ac904825307925c040ad958d00f10f269c383c90cbe55621e4c52b0dda1b04a2d8d5f26b61e34960928687874e1c235920904a615346f340fb93be03ec5f443bd9ba607221ddc4ef099509be1568d130415087e1378212817b5a449048441017a087c69981331abd0ed61f389e107ce0ed41ea89c6876b0f9c4dc439d9c7e506c3a843738516390a1b4c9d913c61e6c4ef4021841e008219bd32b041e45b2175c32f0415025604a856085c7050c9e942d98a32179c71742cf841e2eb214bc24b0ac9087609080af03ef4e8c00341538046103474540cb820a57d2063c52b0415031612f8cb0813f255476d408f800e26e200ec66909721c5c002917b0ade10846a4801d127500e600389e28037152c00d85690dda3c443ac8163055a4564063401b803619cc33a80ca8037152c1ce4005800a19d4339801b0a963c441ce8da4803748bc01c801b000a19cc33a88b12a7e015c0a8809f0096023c05489f2813f012c0478da50c21023e4808911120e24544858c8900f75a744db404b88f61aec1858792807300143398675009618446d280050cd212d4a9f85b1009648bc2ef801d2abe0e74a8880af073a07cc0268047094e242401c89068097001433484b50ce622c4a9f85390a961554303922f0e1e05440258905006d012e2d8953f228a006c00286690ca622c44db804b01ea027c4858911120e245437289408097270c5168a1314023224515401b800a19cc33a86692a7e006c0258da51e22054425a80f513c1012e02680492a7e553403d401b80361844047955f0096007402480050cd2194c458953f0a96542cad3836f066e0bbc183925102a2027e489890b1222243c48489070e120b8a047c01b0c1e54fc00d86110a9603d40a889e08037001433986750036369201cc0391a121414892401b813e1b4c0028669003a006c30395112b55006e026801900360074024809f11060014334953f26ee023c494874b0c1216c4148954d07c6140410e409f800a19cc33a88b10bbe027c4b180490036012c062854b2a1615c4917830700d62412062c0050d96015c18582cf0c11027e00286cb00ae1d240f78608811f01240258e76800b1b543d280050962) (ReplayFast.packedGroup 6 0x10600382ff038a0cd41b7403581d6061c00494fb01ba020c0de8007038a0404ae4800f08020d3408c95870626351c0d0812705c61f5c3fb8013212a4efc83c83390516432c06890b08027112c3f482ad06ca01f40f486850462086c1428390801f046400494fb01ba020c07581bd000e0714080958707f6030c16182bd05820b1cabe842d001e0a446a381a10672082408b8013089a049c0218041006a40b2021c043006a40ec1a9812c806b061c85890ed21ee17ec8658035056d049e7e381871f61003e00480eb037a53ec0e28119058e0af4161829b000e0a3c401800f0086049c7d88fd71fb63f447dc81830bde115479382b7066a3ef2093c0070626049c81a905520c2409c22a80db10da05140a0903b066a3d42093c007062644e40a1812b047a049c8c393bf210904ae83790bd0fd642ea093c1830086200c0038313047a461c9df908120fe3d642f78455066a0adc839400fa0da421c7db902d21424294851824301ae01040a195230bde1f5400785131bd9046600494fb01ba020c0de8007038a0404ac395c9062607ac7698d631a76347414683351b5a3714068834d06a610041618d9a81d7002404180dd037a07140758101a3120462075c101001234dc0de8fe9038a3eac0a18041203e001cae494fb0802454c16182c71fea44e47f8957d202a10b480c823d01d617bca91800f0faa546a080c0091a6e07147d594fb2b0e407c0de8fe9000e0ab40418ac902023fec11d83652afa07f400781130bde2232080c34d06260dd40688ff505160a3413a40d18286035c1248381105648ec66887e5025632040ec407da9f60fec3f4847b0d760c2a004c14b00fa002469b81011fd2001c0d483351ff6053c19f8fed048a39d4068831303b21f9491d838918ae0afc308400f824e003a0a5c07d203e04047f485ef203104b657d8af50ba62c0a08accb7193e15240484101801201f40038d3701a70574156824680fb01f4096810101a600246758659022a0b6472b412d801201f46a782be824f06bc0bf400f801e05fa069c60f00fb06f403e40ad8de614c203ec00700fa0024759818520a233ac7e680f1032243a419f833521ae02b41a68353213a00246758fcd028a057488a812d024e034c0c98fe681a741ec1228eb301a642da096c513075a17b488640d381a648343eb40ad80fa00247598ceb1f9a0644874833521ae051419f907b048a0c4c0788d8518d901f60568009035201f449b82a680fb02b4004807d22de045407881a906a2051469887d7106604b40a5838704920a240cf414b815a002403e814a825b02b4004807d22de04540788d310fae20cc0a28351025a09141c3814b8e864ee4080407d815a06a40048313067e0cd4153812d048a01f46758114825b409c0c28e8c822b39940c28fb081df083c3aa40ed99d60722056c00901be057400381b9055a07842ef803f0f2202b43c480d511e200448d9833502261dfc28a8dde81ab152c04840b3804a50ba056c3131d8a3f6c0c89101067e0cd484290e3048a01f204bc769046501f60788351028a36146984031a17e079c871400980121fe406f81b900620d3403e80f1037a32641a883590cf2058ca0f85df007e144c04b8cb7089a152464f80ad0e6e1a0a04bce9103163d8203ecf270316399201fc0072b920482018c7f9006206f464c403180121fe406f803f00fa07842ef81b9075a2c9479385130f1203c4018812c80fb1fe40ab816302ca3c9c33c80ad01e201f201fc0090ff203bc0c5803f02ae058c0b28e650cf202b403ec743091a09ca01fc00903161fe406f81e10bbe06e41d68b251cca144c3c48db900631f5c3ec8841108617640b883ee80131fe406f8e751a6e3ce4004803f00fa177c0de80070372326459282ad1f5601040a080311b7202b43ea87d910860eb486f87890a26152406a85dd009212dc25d82391d72548c19488e306060c1489491c70902349a03ec03f22561fe201fcf391cea1fe40ab81651f5602b4018c14d0212025c3fc80df0012068c1f8818b000e36e459283130fae146441981150062058c0ee86792d1246641c28ff5048a0a247f640318212025c18980091b721f443e4943b11c61f5c41987d5008205340d183f10ff2062c01881e10bbe00fc33c833308263fb4810929501aa406201fd1991fea0974810824b281618e2004c109012e1fe40c5834d0012037c03e8c99007e02b40598fab01da0d441ac86791fe2058ca0f8cb70bbe113464f8b250e6e321a059c109012e00240dc87f8807f1fe401f81b91f5500fe03e8c99007e0d4433c407d837a1fe201fc7f901be0594a0f81bd0bbe32641d683590a9232dc7f840098212025c3fc818b1c8a00240dd8fab029605040c58109012e01f41a68e45019200fc3e187d3118a144c059849b015902ce08480970ff2068c1f8818b0062437c05980e72b8a3da43a7849d2c7a4082059c2a1283d01f608480970ff20024722818b0cf201f40dd8fab049e1f0c3e980b3118a02b42898cdb0543177c1d6424f8212025c5928e45161e5402059c18b06a63fc4064803f069a025c08480310fa65094462863d0165052ea808b0f203d02ce24f902080fb025c08487f921be039c037867902960024722807d019200fc1a6818b00622c9400381bb161e3eac33f80b31f26397c3e18eb92036191c81040098212)) (q (ReplayFast.packedGroup 6 0x50626084bb1e0d04f65f485af171d03f65d28b091745020e0418bce811316cc044408581fa0142030c7c100c255dc09e86d480c3021413883cd0dde1dec138806103760dfc04295c9000e0fe41e686ef0f82038c0a081dd084600b20a0c06107f209c404283cd060e572494395770ade07b2042c1b700c31f04138876b078e4edc991932703660214b628291061e018416e802b000e485c922802d000a0c6c35b86fb282e10a4a9386b308924584a01413d84b20f2a07ac60701e904e6ac783f32895047e08f8320825f2b2c2f885ed0fea30aa04fc3ab17210146308801b00a2027c07380df182d027e35d8163080a1b32028c61102c604e4002801b0c12518420295350daa1e9412d8121027a05040a185bf0b0a06cc0bd89d50baa027c1a6838f07c60ed47c390fd1f920d5c0288aeb21dd027e308860928c2058c2029535027a1b5403181410286048400d8005027216fc3d2858502f627542ea81b5036606dc12d922f136a0c4c04f8aeb025e1ea41b089d2813f027c65c8d09275a052e1f489c6828704844e841418e2a108a09ed22f13c6048600d85df02a20484a41413980ae044a09ac9e3067a26da099c5870e5204cc5d98133000a23bc4e94133800a161c3949474825f1af410a928f080904b621086d08257006c2ef922f024e520c2d9812d025e04ac09089d4825b04b43c9412f894e04861c18120825715542a98127006e520c095872d290a0f44ab08007011e26dc68889c6825b22c42a98555003604ba095c1270b6648bc29c8005025604b2097c0ff1e424872096cbe1179e2ed48728b928257049c6db9482824f049c30380f513c1049e00d81508233015c15f401f803e009409c4117827646cc003411580965742083c4410456135c1d885348203520c107917b0e521c543b283770d7616e4b4584852296099c109810502f903b63cc89d881d706d400440dd857e4dda001c0030441036e15f8e4681b3427c85c829f1e1d035e06b910f0bd2442a06bc5ff0bda444a068c4fd0821030e3778752817b0ab423440b38dde07c2041c2a3179900f68a5803c80fb0014188405f833215ca018d39f0061016e3768246809f0bfc09a404d87ae04f2023c02908a1010e2358782808310c4027403f8b8a0d5201ac009161d00c61fb822280270bdc7d6400f82161bbc2048752801b102430440098012003c146828f001a53ec00383132646004c0dc9587006200d43b38ed31ac634ec6c08dad066a035c1218dc5029e00fc09d87a90536030c61e84e7104e2dca01fc5f1007d00d60048013001e001c0069323055a0a3c6758035007e177c0208159159229cc76740418372304461b812f02b6125a01ac009001e001c00981b9001a00c4675932318220a1c147808329f604ec099803500861bec0fe83472afa01041ca804d0d8e0b14023860b1add013606e87e9017a08d2021c009001e001c0098133010600d406e852f0066005a01ac1b929f6020c295820f002e11f460a860f0ac100c600981b9001a33ac22e40138012003c00681c90026403c7e69115006200fc2ef803480630a3c83d91151f9a020c06e8031006b00d48864031851a42dc7e68df1000e0ab418981dd008600c41054041804a55f408d8a31073e30da018c5131be2091c0fe8f8d03c623149f688b680270104061800d03920024a7d9587001e001c9918c1106260a34143808301ba00c42ef81dd007e010c009804d196e1524359822703ba0452026c2ad2afa0b2c0fe86930415004e00480dd0106001c00681c9001e0a341898c11264653ecac38041018600c42ef803f00860ab41478347016607f41058d37002636b2021c6fb07ba00cc29b4031a82e0784a0f815d13d61b1c35980b50062407a020c00d03920024003932329f603743f480410086507c8d9845a8087072400385df03ba48fc01f86c50f520bfc8d99213071632dc57584670a6901060068009001e0a1ca7d8df104c500d6a0b82d9222100c60188fda8067101c0a940139a3a079c6e2400f801e002400693b70066004c02080350ece1ea46f84041801200cc00986bb0fd100d6a7d87e908f6001c156808301ba087c17d80350bbe077491f92c7007e2bac1b6856d092500d60f0941f02ba3eb2009c6bd001253ecac38007182200349db80dd0372004c34e87671a6e37c46ef8e39006a0e9428a81dd0c6e2d8a009c1b929f6001c0098c11055a037402f821b000e0c141a28107283e13ec0a84035800e078421f85df2346016c01f4033801a03b46a34013a6420aecabe400f801e06e4152400f8012003404180dd0392001c00781e1283e0892007c00708960bfc2ef842b007e152429886b30de608b2006c00929f6020c06e80eb000e06f40e295c90202046400787e9080200d48348fb1001a351c009844b05fe11ec44c91a3009a0dba006c0f1069a53ec23d828f050e0a3417b9027048240d4ad590610066090c82d80db0a3e00342279065101a119c09f814519aa0e2c81d4035801203ac00394fb01ba020c0de8c11038a0404ae4800f08020bfc3f4847b0232561c1568183006a0a1c17b82412b560104021820b04360afc20583d2808730dc1b28f608083002400787e929f6046401a80dd050e0904146828f01d6060c04181bd000e071408095c908020d3410880411b823abc0c4888d1e4e08f4227814301b1) (q (ReplayFast.packedGroup 6 0x2c99b868d0d1e02c2053c03909a502662a88436811f2c6c2e18b1e811306347a94081841e02f203fd22f13c501a6193810a80cf53746c840658f52100462040398072023a021ccb902823c242629106807f1adc024866302590066917879907461db428a829b074600643d4879912ee25cc581879d04ca1d744af883b107249548e6925311c2010c5f386af042e1ccc3708065106a0f2415888490492114c0668145279a0a5c3848831007e0e22021c8f10bbe1db435b849500fe378c5f08ca50b1a4fd413d8bce807f4a1417986af04ca085c39986e100ca4d1c41a83c910920ac46b8824906f203cc066851d08a659a200cd22f007e00640c587990eda177c943829b07462ed402b876d0a2a278c2dd8393000e045419183e500cd00663cc876d0bbe4a1c02b813b13c6001c17f838f26ee026c00c403f8f32177c14d876d245e4a1c3b489e3000e0ab416482ff071e2bb49bb8d490ce6197c15f916d00920d1c705839a8073010c18980810626001c01c8715007e4afc4e7922f13c627644e98ee100d228844e8847109ba520c45889dd0e56053c4ea820f0ea245ec32985e313b501a601c8715007e4afc77089d3139e48bc4f1875f13b202244ea84ed0e5a14eca4186bb00d2276c30c82f3290a271a044c039020100fe01c81ff011200fc1bb89d08113161c394403f93ae48bc4f1803f2d06274a01fc039245e278c4ec88870f5e494c114803f13aa022445889dc81130f9491789e30e2a520c10787510ca618fc1088893290a07e201fc6b1096e00e44ec872d007e22c410340438086485c18981a10626010c236800704d60ff44e040438626001c39b8369007348bc02185b70246010c2db91f10072558404480a709de0264391845913b60f7c4dc8765138e117c3fe826311d25a744e889b707d65be204cc0992ac2020600389de80875584003809913be273c044803913a6029c4ed968f13aa010cb3085d30ef627443768793243a041c0408ca322b1010e1ef956108ae55840d080892ac200e4236859108e613bc053809900861d84003808f0356276c4ef82f30c2a5a3c39187ed115e275430c8895154e04ec29c91d9136e4f0cb0889dc8073558401c4099aa7e026422c89ce813311644e980a708b2276c22c80892ac2158c0b980991bed05ce38a8278813302640b9825f0a9618440ef839901a905ae0b580488313077c215816b94620622006c60f0d1600343d2412383ee274a044c089024616cc608803882472f3c044c0890fba4e8c0914089aac2001c4eb8007014e1d94b6185b3011222844dc89c7139e06ac1e88f4d1c120bcc4ed86ed02d61854353914d0afa274423786950d622adc9478265057211e44db41a1800e271a053d561034600e43af917907a24bd42d994690342001c4dc969d136e029c4eb81af0e461c1c4e389dd13a60bcc463861710ad06be51489cb1412185c39583ba83470f7c8bc41a18cd204ac0a6411182222eca0afc25f2a25054e0958610827b0b240744123800e275a074d22f2d3a4b64a33801b027a183c30885490b6606840d184210daa194c441817902ea13dc3b480e907c60ab40a988210d6e55f4091829327be0cb4194841482471004a7d81cd02460acc17788f102be1e5c70e40e9884200b436a888329ba001c1d4806f2bca03a20d1d4670342152427b858504a61e941708f21039506862a4817b0842094a09ed467027a16cc8f786090d2a15240a9413d834206dc0da92d902f606bc0d1801b2c7223c4314815f0f2e1ac40af81ab01f62cec5c78aff027a0fa423886a90dae0dc49318a58834306840d7c01b28ce13dc09b81bb0366103c41181ad0b0a3824675848b00561a2cad489eb0872001c01641a3a7b6181c95641a1a37a181c9ed419fa8fe10ec27b914b033305e400b408faac2023a0c9c19901b1061e199933503e9059e18091e482730ab4175412f859a134a063c0c712f5049e093812f0c220b9a093c127025e0c0444183cd0daa53741a2950b10120044a89412f824e0c0436a876b025e049c44191b706020f3436a865f0ce607043c98f3d029504be3a78018824f049c180876b025e0f3413f8113068504be093812f055a080a097c127060204bca6e92e4825f48bc3088192824f48bc1808349024e09fc1e64127a64604bc6c88611024e0c040e0834927462764145881b1c8504be0938301068a070c1a4818727460ab43b5820b0652440c27b812f2a263c44100849906e60f0c4e8412f8022049e1808345078a061c9d1814b02ce04bc307812723ba0e7a097c14b03860c041a48345030e563c1f9813905160754a898495025e1d3c3d29579026906667ca8eef053a3bda0c9d3a3250d04d609a89c0831732045db85c71785062607c836e830f096c1d94183868a0d2412b82212a25052e30883d881f30e2c1c68048809f038c15c403b81f2060c0a5838f005a278c07c818302960e3c0ef89df014e26dc3b2804f13ba061c4ed86550f123044aab85b3139e00ec4e9418782c61af41bd40f981f2060e0c4818303be0d740c34189ad3a0c344db4187805a075c2a98050830706140c1814b93c6052c4e0418583f6278a0c1c16307ca540c9718277245505fe20286d48097121435d876904c62af4025821f0dc60aaa0a9c4210da5053e27688d1085e14ec429414d80a21d620a1c73908ed) (ReplayFast.packedGroup 6 0x1a41054005825201fc0768077003200144eb401980362752002c019005a02744dc870d04e2001403f875d0e5a13d42e889cf256e4d3444283d110e247744e088ff025e276c4ee871715dd00b60c68018803701fc3c0802d003603b204cc163018901de03b80990c0e02840a686730cea10aa050d22f0141035664d88090da902669178099001a1602058c0f323c901de05880e9027a01dc0b740b18bbe183c02c801902a6063204cc09902f60062050c0990059026e4788aff0f2e04d2030c59b0b5e2e1a018c02f01ae0752017c031039200bc06a81ae805f07240e780df00c2144c01881d103a61e4430381dd0a6a1a2407a802d000e020c2c380d90136123c04e811502e2402c80680a101f6268c3ed8fa9028e047401740a18e7e1d0c80980c51ff1018601885df035d00c601891bd00c2445405891730062152c05040b18062144c0308fcf202203c488a81c9222614443e887c90a063e3c0ae80b10142016c93340b180621e440a780bc806307240e780610062404488a80df03c205747c7818f0032208c8b9403180620612030c1c900c2177c3c880b1043a00c400c40b1839201840ee81cf0a2646f4050854b24d208dc075816f062602c47e6800906ce3e32050d1bd0a2607240e7818d02de0c4c15680a1015a04647e6800906ce08cc7c64119a37a02c2050c16f0f2201448d981ab0012024605081bd0b2a047a030c791017a07240e78061023202420a7c1c90122073a08cc1c922e2073a075c689278607cc1e740618f2203ac03095872c3204640a781a3170a168c81941a38b9617545d585a917e9018603081d481d707240e780eb0f4231dc00c40618f4201842e581a2833f0034258418d813a001c90b802c813f027c041418582a2006208bc69f022d00fe1d0803e82ff51fc8e384af020d05be003801882bf314c88b41338ed2067a035c01100d502fe1fd80be80c3177c030405d8aee0172092c74f02bd016e379805a81a3122406840cf87ca05ba022c045019d045e09c833081cf52ac8d484ae81670d8c05940bf8f22177c003821d05fe57fc08b915f2426014405f822703fa4562066c19b1f1a063480740af91621122042d217017901c603880cc80c7177c21585490439014609280510a92018c36a825f085501460b28051010a5714ad48132810b04943a7855300c61b52028c3fd00a204942ef821d07e60062028c12500a202143c885df043a0612042c1250aa60e3c031808480a304940b2805101ce096c05795a880a3049436a805102bd04ce36a817f02bd04ae3c880bc824b059409280bd2ab22012092d41f0e9e039c36a41159626045207ad3c30565027e2cc809e81e70a241a340518e9e014206dc2cf267d024606f8090819b25148348605225902862d695848133177c003813d04390046008821c80f70ab411d836504dd00ee1f287a905920c8a00cc019005a0ff400c8124803b01d403680988033271c01d89b7003a276400c8128809b015c15680cd26ee0e3c07780da807704a400e89d90f321b1c4f1401d825225d400e80050266271c4e889cf13b600ec30a870901ea013402893650141007638b801c80771aa400d89d5000a04cc4e3803b003a276c30a8709009a0f44050881f07fe275caa48887074e1cecac589b6809b1aa43ba88d50e3a01ea01dc9c70dfe0ab438b80f3009a274c4ed95e1082e275c876957f084d0076002805709721a3c334917b08ce1d4c00e9319047d00c63c8803b025600c40ea81dd03be00b420280c32ce900ee01d812ba646001a01dc03b0063177c018403b82c61e4463b81d5007604ac253840d005904ae016813300a204ac88a41d9892238aa0ebc33b264506163c8802c8233061460c9033023100e6a6e803880b3016410e41d3a45e02f206ac1df01a9005e20082c1058602fc0fa8769090e005a097c75d26a100e601c812e823f00e408f40fd807203f204fc039013d028601c80a0838b00e41a540fb807203ea0a8c03902a100b601c802c837b00e446441bb807207920d7c0392315068e01c8314834300e44f54193807215fa0c2c03927e505ce01c8c3682db00e4a75414f807230c20a2c039125d050601c8b90826b00e4580413180722c62094c03913c1048e01c85ba823300e4649411580722cf2088c0391799041e01c85c0820300e42de40f380720f8a06cc0390b7d033606c80f305fe04c445283fb019903ce9bb80d9071e03cc723828910fe1562079c11926ed03669bb838f05fe04641a340cd85fe0e3c1b782ad019a093473e86b712561d5c06c8e4705121b4206cc463114d0336184961e810700e404140b180724daa04ed3232b920f6c0db8126813700e40884061807204a40e9858d142500c601882712b22470c0ab959f291210a404d83f9037a018435d957909ae1b3424180bd0cbe4234223409b84e2567c1e78791001e02f2030c1cf07f20fdcae48007017a22c479e8134806300e4a93868b1106564405885812b92001c04d8061019a00c40b689b7253e1e4404e89fb0325033601c81bd0f224a1a04dc76b0635018636a865f245e02c4ae4800711065644130868b0b02549c4fd80f3000e00c40c289b7046a03640dd809b00c102c636a80b10199026e04d813481e706f406f83cf283e336c08540cd829202f601c9286816300e42dd80a70aea462c2148e170b82)))) (q (q (ReplayFast.packedGroup 6 0xf2023c00b00221ea4200845c807b002c008937d008a1ea4146805e805f1dbc01e802f00161fe40a98123020e000c71e40458016004420087a91bc900f6017800b000e048401e88832b3e4d0a01ec281110500be350869f002200f4017818d04d256fc3d4403d83a6002c008922f007a01141e080071572059c64f95c503061842022d22f0d2e004420082b50da500f600883b704da1002017c12b001600bc016922f0d421a5c34f807705ee3264258809e805f1a8434b869f00161b4c03b81ef036237940ee81df04ba12bc06c400bad3a002c017812100ee48bc2c38109002200f430881d1008a1ea400881150136020c17c81712b6203ec69f4045805e001c0a89467009900f6017815128ce016c0038255005e002c3038ceb03925a74917803980221002017c007005e0cac15680390032082a01cc6f3022500be003802f07c2002c01c82ad1e6641ac0e9402f8246002e017800b016e00bc0058fe5005e177c917821d000e002c071815d002200341fa86bd19d6075c012402f805e04842ef922f043a46f40088ceb038e00240c68090805f0044017897b038e002ca7d8009005e07542d385a1087a58640dd87e8805f074c0038057003a08da005d22f007a001c01781a9066a002cae880452b0e415a022c007055a03bc0e9403d8c1e00be005819f001650641d7400b801600bc898400b807a002c0228ddf1a6e064465f404581a6001a005c03d005e01140ae815103be011c024800b000e0c4c156922f067e0cbc19a804b009b016c12a404b802210043d48025084237c478690d71d66427483d80c7089a032483a91108017002c003404980220c74b05918324c64602023c007067e057402d8046808b057400391c300b6011419f804782721a7c1494045800e057402d8117052900f600382ad012e01840888599028100be004814500ee057a016c19b019a06540d38f30804b10043d4802e803f004422240178a42065a008c01f07fa177c10e813b00ee001c17f802d062e13ec00885350c22062423284610c120364012801f07fa177c10e813b0a6a001c17f831709f618440c48465002e0a3436a4025a8721b32008c017003e0ff42ef8011043a001c016831709f613e40be8025027601dc17f85490a9a06240b583bd007a094403d80a305da0a4a01ec01f07fa177c10e8007005a0c5c27d813b002201dc17f854903120ef41fd854d02d6005c1568333040a4a640fe824d01721e8c0e5402d800e005c00f83fd0bbe0874008802502760bfc34986f30a6e00b41a3960f25320a2436781a10fe500b600f83fd0bbe087409d80ad0a921a4c003928f01f1009609d82ff055a0cd4016960f253200f434980ad02c2152408d80250fe604b201ec2bf0466184201dcb2102e5007e003804d03a5005e0038017259e007c1fe80bc803f001c17f801706920d141c682ad0bbe01dc1fe821d0022007c2a4805101f200ec6a38e430fde032c14586930d3a1b3c51284ad028a076a01dc00706920d1412b80770bbe08740288549055a036401b803b0eb61fbc2788a251b6100ee66a80e5014a072c3698693055d007e1fe85df043a04ec29a800705fe005c1a4834504ae0e3430881df15d604ec29a82570c2210ac21a81df0132456427c80770d9a0154304828b2872036200bc0170bbe0ff410e803b003e110a01dc01707fa177c10e813b005a0afc0b094dd0d26046c05f8025007601ac3f986cc8077005c1fe85df043a0afc34994dd0a9204ec003805101f2071c07086d2805b14d41668536802f005c00cc05703a5005e0e980dd000d002eb1981c48007002c002847f245e001c15680bd0006052c0b6947f07da04cc3aa80450866471c01e8220800748bc00580bd000a001c156847f0ed200e400b802d02f615dc0bc8175062e52c4022840700320abc01d801d008e030c001949b0da9011e1d4803d815212ba01dc005000e118c156847f0ed209f43438341064a190c025839c8033118c0028007004209f42bb803908fe1da400c803b018617e41a3828f01cd00ee0028007062e118c01d80af244a011c07f403b800a001c15684af05ee190c267839c805b118c01c80bd000a001c0d783e1035a064c13e94fd1e760d1401e80c10059005e01c800b000a001c00b803b0956034402281af00b237fc61585ed0c0a0222022c7690aee066201dc005000e00e4917800b017a005c96782f50eb62b2c2bb85ed00b214dc0e08d6f1079005e01c922f001602f40028007066e036c00b84ab08ce0884024813f00ba029c0bd8005000e1da401081d50c0a233424782d30076070c2f684c71dd241748148245008900ee0028007004207549178007109e5a7401d405d8df613f416a8346802f48bc00580bd000a001c01081d50072034400c86fb0aee017400b8347051e17b44d5405dab92001a016c5770df602f4002800708fe0174ae48005000e00840d08017855a1da41c781590666072400b81c68033001400387690332029a005c02d0852385c00280072a4e1da40e9807f001615dc15684370eaa006403c80e3047e0a62005ce17000a001c9bb82ad0ed2064c00582fd01be073a03fc42908fe06dc0d681930016038c8bd8425095d00b623f801b09ee0234456401b80360cdc66d401b80a213dc002847f115a05e400381b300721064a0b80290a6e1b8c2574019855a) (q (ReplayFast.packedGroup 5 0x54abe8019083e00041ad4019801a05bc1cb8791019e16d47f085e903a9003691781d30032008c0048165036a06cc0b7860700ee00343f781df02a2018cabc94dd01aa1bec29b803f2091008e00480192ada00440048019036605bc0e985df043a07740ef8535278603549988cb101621b5200cd22f0031007e09180708033074c005c009000e002c00c83b9024d0066005815128ce18442a480370071002e307807702a203640058d6d28ce18442a48037000e00440a98df9039a14ac12a87a9004d002e03b815128ce18442a48007055a0024a6e81c301164c8c0c0810301aa356c369869302090026b4e8007001257249178011008a00f420087932d51002600395c900460064917801100ee05440ee81df001200fcb4e8025037204dc00591812afa00aca9d80d8801700640088151245e001cae4969d004a06e420087a90052008c3c98055004d002600395c9245e0044b76800b0022006491780072b9200a403b80910012498c3d4802d19320a341e89115003e1e4c017402982420062011c007003248bcae4802302a201dc01480d92d3a201c0e587e9008900a601195c9245e5a740234023803201dc01880d90045009e02180fc80470064090815100ee00c40ef8023015600ec004800b164a00a401380350d6a00ca01dd22f013d00ce00c8121245e03f2018c01903be01dc0a881212b9200a4013922f0022201c0488031083a00cc00483c30c5100c600c81dd006212ac20d842100f900c600c8151100e008cb4e95c9002248bc20087a90052181c09080770016007c0fe81dd265a37241b0843308561084104814306820f44017c0110f52026c08a80fd010609ac08685d316d1006600c8123009a012400381d70852012c008922f28e611fc20087a91c2e00bc99b803103c100be0088049000e075c025922f0f52100400c804d0006002c2558eb080330134ac3804f000e00bc02c803b05260ccc00c403b80b2013c024800703ae012c0058011029200ec200812b282e01a200cc059005e006402682630092001c15681d70096002c00881d3245e03bc20087a9016a374202cc04f0092001c017800b052a038ca0b81d3283e0daa027c049000e002cacf9489009e0d1408581d2809f0124a44959f000e002c144834700d2074a018c15700610136083804d0092001c0eb804b0016004491784010f52057c64c404d8092001c0eb95270852012c00c801107aa013ca7d81570d721672025c2e500321a2c134404983a6015c025802f009a084c024868a809b48bc00395c90d7a041c023404ba45e001cae4802f0022098c02586bd0aae0112025c6d30093001cae482e5245e) (ReplayFast.packedGroup 4 0x40d0800f00260f9c2bc8577182a0252009c123001f0034001820f03aa068446783ff0315000e0b783450606000400480110006003c72181b3036e06d4a44952707fe1a2c91984750f52067482c8664801f05bc1a28303060a00241ff95f4800705bc1a28305001224c418186fb06820004091810702f20f9c0018c150ab2003c20a801300a652ba009c16f0d0e0032007c4ab0036005a000c00d02de0e5c91780010026002c0ae800f0045004e008922f00020b943d4937d001a05bc1cb82ad001200643658057003a05940b0802305be1bec201801305e220f200ec00d000200240b7801d072e042c011815d00ce0752011c34705120d1200cc16f001a0e5c3434001a45e003400a863100010056090800c800300040368011002a056c00c8123020e1e4c1418a10803301b4000801502b600640b78073001a0e5c00881611cbe55f42a881d500ea00241ff87ef021e45cc223834502e6352c653820d119e021c1a9851f011e1e640984015800201cc0048011002a075401181bf038206940324023802a0754006816f072e01b4004816901ee0064011812305a245cc0ec4023803205bc004801102f2019410c81548033004435e86bb14210056006801d02dd0006006816f072e01b40398009002206cc0db816502ba06d43c88e5f019e))) (q (ReplayFast.packedGroup 3 0x3c00982b309ee008418180b308060ffc24a8017084604cc0bf80a9020d005e917801108021ea40b7800d002a000c1ca8051024a010441e80e50da9004e91780150006004420087a90002002451c81d501ae014409286d503620c7c6a8400f82de0ab4004810501960604049808b2af2003c006816f245e00540018395002200248b3822f092a10043d49059020244546a080b5036610a40288f3c801f0054004816f055a0414065916702461072001c003001a4d940b74003801a000c1078fd3001a000c10780090002004451c81a102de003c0b99409050e1bd437d83050552100c13484010fd20732007c0030012) (q (ReplayFast.packedGroup 2 0xc000921700160214000800902ee0c0415680030022049c1df83b9001a0d7c04080ef041e01bc43b81870d7a0ba405d400d8002485c10e800300160004004817b003e000e00081d7000d0006004800301ee000408d4003801a015c00186bd0002003436992810841000e917801500060004006816f055a) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36771 : (runProg 6 (evenMask 217) (s36771,get4 s36771 0) p36771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h86 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7356 u104 104),(R u1 Z4 1)⟩,⟨Z888,(R Z4857 u78 78),Z888,Z888⟩,⟨(R Z1601 u96 96),(R Z5666 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2472,Z6612,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R Z7553 u104 104),(R u1 Z186 1)⟩,⟨(R u86 Z1104 86),Z5310,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1907 117),Z5815,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6786,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3992 u78 78),(R Z7763 u111 111),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2947 57),(R Z6995 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4526,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u111 111),Z6388,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3211,(R Z7131 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7393,(R u65 Z29 65)⟩,⟨Z948,(R Z4888 u78 78),Z948,Z948⟩,⟨(R Z1760 u106 106),(R Z5709 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6664 u104 104) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z251 u22 22),Z3786,Z7608,(R Z251 u22 22)⟩,⟨Z1137,(R (R Z5343 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u117 Z2751 117),Z6839,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4262 u32 32) u96 96),(R Z7812 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1311,Z5496,Z1311,Z1311⟩,⟨Z2210,Z6234,Z2210,Z2210⟩,⟨(R Z2998 u106 106),Z7038,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z668,Z4620,Z668,Z668⟩,⟨(R Z1446 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2361,Z6454,Z2361,Z2361⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7165,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3611,Z7445,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z5227,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5745,Z1808,Z1808⟩,⟨Z2639,Z6721,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z322 79),Z3839,Z7688,(R u79 Z322 79)⟩,⟨Z1169,(R Z5375 u106 106),Z1169,Z1169⟩,⟨Z1986,(R Z6018 u111 111),Z1986,Z1986⟩,⟨(R u117 Z2844 117),Z6874,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,Z5521,Z1335,Z1335⟩,⟨Z2248,Z6296,Z2248,Z2248⟩,⟨(R u64 Z3070 64),Z7070,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1484,(R (R Z5623 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R Z2400 u78 78) u106 106),Z6514,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3384,Z7250,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3707,(R Z7475 u104 104),(R u68 Z162 68)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5777 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2698 120),Z6749,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R Z7724 u111 111),(R u68 Z366 68)⟩,⟨(R u86 Z1209 86),Z5407,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2052,Z6112,Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z6934,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4450 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,Z5551,Z1368,Z1368⟩,⟨(R Z2294 u106 106),Z6334,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7103,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u86 Z1544 86),(R (R Z5642 u32 32) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2455,(R Z6557 u111 111),Z2455,Z2455⟩,⟨Z3469,Z7297,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3542,Z7363,(R u1 Z13 1)⟩,⟨(R u86 Z901 86),(R (R Z4865 u78 78) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u65 Z1692 65),(R Z5671 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6630 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R Z7575 u111 111),(R u65 Z208 65)⟩,⟨(R u86 Z1113 86),Z5319,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1914 117),Z5829,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),(R Z6790 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,(R (R Z4012 u78 78) u106 106),(R Z7779 u111 111),Z440⟩,⟨(R u121 Z1276 121),(R Z5454 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z6176,Z2157,Z2157⟩,⟨(R u57 Z2951 57),(R Z7003 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,(R Z4555 u106 106),Z656,Z656⟩,⟨(R Z1420 u32 32),(R (R Z5591 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2349,Z6410,Z2349,Z2349⟩,⟨(R u64 Z3221 64),Z7135,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R Z7408 u111 111),(R u65 Z33 65)⟩,⟨Z956,(R Z4895 u78 78),Z956,Z956⟩,⟨(R Z1764 u106 106),Z5717,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,Z6674,Z2582,Z2582⟩⟩,⟨⟨(R u86 Z270 86),Z3799,Z7634,(R u86 Z270 86)⟩,⟨Z1146,(R (R Z5347 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1959,Z5974,Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6844,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,Z4286,(R Z7833 u104 104),Z517⟩,⟨Z1316,Z5508,Z1316,Z1316⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨(R u57 Z3003 57),Z7053,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z672,Z4650,Z672,Z672⟩,⟨Z1458,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1458,Z1458⟩,⟨Z2365,(R Z6472 u104 104),Z2365,Z2365⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z7450 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5235 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5754 u106 106),Z1816,Z1816⟩,⟨Z2658,Z6733,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z335 4),Z3859,Z7692,(R u4 Z335 4)⟩,⟨Z1176,Z5382,Z1176,Z1176⟩,⟨Z2001,Z6062,Z2001,Z2001⟩,⟨(R u117 Z2848 117),Z6889,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,Z5531,Z1339,Z1339⟩,⟨Z2273,Z6308,Z2273,Z2273⟩,⟨Z3092,Z7074,Z3092,Z3092⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4820 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1496,(R (R Z5627 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2406,(R Z6522 u111 111),Z2406,Z2406⟩,⟨Z3413,(R Z7254 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3713,(R Z7483 u111 111),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z5267,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R Z5787 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2703 120),Z6764,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z384 u104 104),Z3883,Z7737,(R Z384 u104 104)⟩,⟨(R u120 Z1218 120),(R (R Z5418 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2056 u56 56),Z6126,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2931 121),(R Z6943 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,(R (R Z4460 u32 32) u96 96),Z595,Z595⟩,⟨Z1375,Z5557,Z1375,Z1375⟩,⟨Z2306,(R Z6340 u111 111),Z2306,Z2306⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7114,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4841 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R (R Z5650 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u64 Z2460 64),Z6574,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3473,Z7303,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R Z7367 u111 111),(R u65 Z20 65)⟩,⟨Z917,(R Z4869 u78 78),Z917,Z917⟩,⟨Z1706,Z5680,Z1706,Z1706⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6638,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3757,Z7588,(R u65 Z218 65)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5329,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1925,Z5851,Z1925,Z1925⟩,⟨(R u117 Z2742 117),Z6814,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z461,(R Z4032 u78 78),Z7787,Z461⟩,⟨Z1282,(R Z5471 u106 106),Z1282,Z1282⟩,⟨Z2162,Z6202,Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z7009,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,(R Z4564 u106 106),Z660,Z660⟩,⟨Z1429,(R (R Z5596 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2353,Z6422,Z2353,Z2353⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7146 u104 104),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z7424,(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z5202,Z966,Z966⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨(R Z2607 u118 118),(R Z6680 u111 111),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z302 u15 15),Z3806,Z7648,(R Z302 u15 15)⟩,⟨Z1155,Z5355,Z1155,Z1155⟩,⟨(R (R Z1974 u104 104) u118 118),Z5998,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u53 Z2820 53),(R Z6850 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4320 u32 32) u96 96),(R Z7846 u111 111),(R u79 Z525 79)⟩,⟨Z1322,(R (R Z5512 u32 32) u96 96),Z1322,Z1322⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6270 u104 104),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),Z7059,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z678,Z4692,Z678,Z678⟩,⟨Z1472,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨Z2376,Z6497,Z2376,Z2376⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,Z7457,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5760 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6738,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,Z7697,(R u4 Z345 4)⟩,⟨Z1180,Z5391,Z1180,Z1180⟩,⟨(R (R Z2024 u104 104) u111 111),Z6076,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),Z6894,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4436 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,Z5539,Z1347,Z1347⟩,⟨Z2278,Z6316,Z2278,Z2278⟩,⟨(R (R Z3099 u123 123) u128 128),Z7078,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z4827 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1500,(R (R Z5632 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2413,Z6538,Z2413,Z2413⟩,⟨Z3424,Z7268,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3719,Z7512,(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5282,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1874 53),Z5795,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,Z6770,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),Z3889,Z7749,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5430,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z6138,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2939 121),Z6972,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z609,(R (R Z4464 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1392 u123 123),Z5563,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2320,Z6362,Z2320,Z2320⟩,⟨(R u64 Z3173 64),Z7121,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4846 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,Z5654,Z1590,Z1590⟩,⟨(R u64 Z2464 64),Z6588,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3489,Z7328,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R Z7384 u104 104),(R u65 Z25 65)⟩,⟨Z938,(R Z4881 u78 78),Z938,Z938⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6656 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z237,Z3778,Z7597,Z237⟩,⟨(R (R u86 Z1128 86) u118 118),Z5339,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z1935,Z5872,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6829,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4204 u32 32) u96 96),(R Z7794 u111 111),(R Z487 u78 78)⟩,⟨Z1300,Z5479,Z1300,Z1300⟩,⟨Z2196,Z6214,Z2196,Z2196⟩,⟨(R u121 Z2976 121),(R Z7019 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z664,Z4600,Z664,Z664⟩,⟨(R Z1441 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2357,Z6434,Z2357,Z2357⟩,⟨(R u64 Z3267 64),(R Z7155 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,Z7435,(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z5214,Z970,Z970⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨Z2622,(R Z6692 u111 111),Z2622,Z2622⟩⟩,⟨⟨(R u79 Z309 79),Z3830,(R Z7657 u111 111),(R u79 Z309 79)⟩,⟨Z1160,Z5367,Z1160,Z1160⟩,⟨Z1978,(R Z6008 u104 104),Z1978,Z1978⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6865,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z535,(R (R Z4370 u32 32) u96 96),Z535,Z535⟩,⟨Z1328,(R (R Z5516 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2242,(R Z6282 u111 111),Z2242,Z2242⟩,⟨(R u64 Z3058 64),Z7064,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1476,(R (R Z5618 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2396 u78 78) u106 106),Z6506,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3355,Z7234,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R Z7468 u104 104),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5768 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2692 u56 56),(R Z6742 u104 104),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R Z7702 u111 111),(R u4 Z352 4)⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),Z5402,(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨(R Z2029 u111 111),(R Z6090 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2917 57),Z6907,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4442 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R Z5544 u106 106),Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R Z6326 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3103 u123 123) u128 128),Z7091,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4831 u32 32) u78 78) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1519,(R (R Z5637 u32 32) u96 96),Z1519,Z1519⟩,⟨(R Z2424 u15 15),Z6549,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3430,(R (R Z7280 u104 104) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3727,Z7527,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z5291,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),Z5804,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2721 53),Z6781,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3970,(R (R Z7756 u104 104) u111 111),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6149,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6982,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4468 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1397,Z5576,Z1397,Z1397⟩,⟨Z2330,(R Z6378 u104 104),Z2330,Z2330⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7125 u111 111),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z873,(R Z4850 u78 78),Z873,Z873⟩,⟨(R u79 Z1595 79),Z5661,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2468 64),Z6604,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,Z7357,(R u1 Z6 1)⟩,⟨(R u86 Z891 86),(R Z4858 u78 78),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u1 Z1663 1),(R Z5667 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),Z6614,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3735,Z7559,(R u65 Z202 65)⟩,⟨(R u86 Z1105 86),Z5311,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1909 117),Z5816,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),(R Z6787 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7772,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2149,(R Z6158 u111 111),Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z6997,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R Z1417 u32 32),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2346,(R Z6390 u111 111),Z2346,Z2346⟩,⟨(R u64 Z3216 64),Z7132,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7400,(R u65 Z30 65)⟩,⟨Z950,(R Z4889 u78 78),Z950,Z950⟩,⟨Z1761,(R Z5712 u106 106),Z1761,Z1761⟩,⟨Z2560,(R Z6666 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u86 Z257 86),Z3787,(R Z7619 u104 104),(R u86 Z257 86)⟩,⟨Z1140,(R (R Z5344 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R (R u117 Z2752 117) u118 118),Z6840,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z493,(R (R Z4264 u32 32) u96 96),(R Z7819 u104 104),Z493⟩,⟨Z1312,Z5500,Z1312,Z1312⟩,⟨Z2212,Z6236,Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z7042,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z669,Z4622,Z669,Z669⟩,⟨Z1447,(R (R Z5606 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2362,Z6460,Z2362,Z2362⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z7167 u111 111),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R Z7447 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z5232,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨Z2645,(R Z6725 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z327 79),Z3840,Z7689,(R u79 Z327 79)⟩,⟨Z1172,(R Z5376 u106 106),Z1172,Z1172⟩,⟨Z1990,Z6022,Z1990,Z1990⟩,⟨(R u117 Z2845 117),(R Z6875 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4422 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,Z5523,Z1336,Z1336⟩,⟨Z2254,Z6298,Z2254,Z2254⟩,⟨(R u64 Z3071 64),Z7071,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4811 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1485,(R (R Z5624 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,⟨Z3385,(R Z7251 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3708,(R (R Z7476 u104 104) u111 111),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),Z5261,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R Z5781 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2699 120),Z6754,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R Z7727 u111 111),(R u68 Z371 68)⟩,⟨(R u86 Z1211 86),Z5410,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2053 u56 56),Z6114,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2927 57),Z6936,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4452 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1369,Z5552,Z1369,Z1369⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7107,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z811,(R (R (R Z4837 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2456,(R Z6560 u111 111),Z2456,Z2456⟩,⟨Z3470,Z7298,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R Z7364 u104 104),(R u1 Z14 1)⟩,⟨(R u86 Z903 86),(R (R Z4866 u78 78) u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u65 Z1694 65),Z5672,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6632 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3741,Z7578,(R u65 Z212 65)⟩,⟨(R u86 Z1114 86),Z5326,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1917 117),Z5831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6791,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z452,(R Z4016 u78 78),(R Z7782 u104 104),Z452⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2158,Z6194,Z2158,Z2158⟩,⟨(R u57 Z2952 57),Z7004,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,(R Z4561 u106 106),Z657,Z657⟩,⟨Z1422,(R (R Z5592 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2350,Z6414,Z2350,Z2350⟩,⟨Z3237,(R Z7139 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7413,(R u65 Z34 65)⟩,⟨Z958,(R Z4896 u78 78),Z958,Z958⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨Z2585,Z6676,Z2585,Z2585⟩⟩,⟨⟨(R Z276 u78 78),Z3801,Z7639,(R Z276 u78 78)⟩,⟨Z1151,(R (R Z5349 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z6845 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4310,(R (R Z7834 u104 104) u111 111),(R Z518 u15 15)⟩,⟨Z1317,(R (R Z5509 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z7056,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z675,Z4652,Z675,Z675⟩,⟨Z1469,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨Z2366,Z6478,Z2366,Z2366⟩,⟨Z3331,Z7184,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,Z7451,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5236 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R Z5755 u106 106),Z1817,Z1817⟩,⟨(R Z2660 u123 123),Z6734,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3860,Z7693,(R u4 Z339 4)⟩,⟨Z1177,Z5383,Z1177,Z1177⟩,⟨Z2003,Z6068,Z2003,Z2003⟩,⟨(R u120 Z2892 120),Z6890,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,(R Z5532 u106 106),Z1340,Z1340⟩,⟨Z2274,Z6310,Z2274,Z2274⟩,⟨Z3093,Z7075,Z3093,Z3093⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4823 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1497,(R (R Z5629 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2407,(R Z6524 u111 111),Z2407,Z2407⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3715,Z7492,(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z5276 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R Z5788 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2704 120),Z6767,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z387,Z3884,(R Z7738 u111 111),Z387⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5423,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6960,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R (R Z4461 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1389 u123 123),Z5558,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7118,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4842 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R (R Z5651 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2461,(R Z6578 u104 104),Z2461,Z2461⟩,⟨Z3475,(R Z7304 u111 111),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7368,(R u65 Z21 65)⟩,⟨Z926,(R Z4874 u78 78),Z926,Z926⟩,⟨Z1712,Z5682,Z1712,Z1712⟩,⟨Z2507,(R Z6642 u111 111),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R Z7591 u104 104),(R u65 Z219 65)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5331,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1929,Z5852,Z1929,Z1929⟩,⟨(R u117 Z2743 117),Z6819,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z462,(R Z4044 u78 78),(R Z7788 u111 111),Z462⟩,⟨Z1288,(R Z5472 u106 106),Z1288,Z1288⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z7010 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z661,(R Z4584 u106 106),Z661,Z661⟩,⟨Z1430,(R (R Z5597 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2354,(R Z6426 u104 104),Z2354,Z2354⟩,⟨(R (R Z3261 u111 111) u128 128),Z7148,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,(R Z7428 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,Z5205,Z967,Z967⟩,⟨Z1793,Z5724,Z1793,Z1793⟩,⟨(R Z2608 u118 118),Z6682,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z303 u15 15),Z3808,(R Z7649 u111 111),(R Z303 u15 15)⟩,⟨Z1156,Z5356,Z1156,Z1156⟩,⟨(R Z1975 u118 118),Z6002,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2821 53),Z6852,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4328,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1325,(R (R Z5513 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2239 u123 123),(R Z6272 u104 104),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),Z7060,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4704,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1473,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1473,Z1473⟩,⟨Z2377,Z6498,Z2377,Z2377⟩,⟨Z3351,Z7205,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,(R Z7458 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5761 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6739,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R Z7699 u104 104),(R u4 Z346 4)⟩,⟨Z1181,Z5394,Z1181,Z1181⟩,⟨(R Z2026 u104 104),(R Z6078 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),Z6897,(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4437 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨Z2285,Z6318,Z2285,Z2285⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7079 u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1506,(R (R Z5633 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2415,Z6542,Z2415,Z2415⟩,⟨Z3425,(R Z7269 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3721,Z7518,(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5283,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1879 53),Z5797,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2709 120),(R Z6773 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z402 1),Z3890,(R Z7751 u111 111),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5431 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z6142,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2940 121),(R Z6976 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4465 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1393 u123 123),Z5564,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2321,Z6366,Z2321,Z2321⟩,⟨(R u64 Z3174 64),(R Z7122 u104 104),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4847 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1591 79),Z5655,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2465,(R Z6589 u111 111),Z2465,Z2465⟩,⟨Z3491,Z7333,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R (R Z7385 u104 104) u111 111),(R u65 Z26 65)⟩,⟨Z940,(R Z4882 u78 78),Z940,Z940⟩,⟨Z1739,Z5695,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6658 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z243,Z3780,Z7600,Z243⟩,⟨Z1129,(R (R Z5340 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1937,Z5903,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6830,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4226,(R Z7797 u104 104),(R (R Z488 u78 78) u106 106)⟩,⟨Z1302,Z5480,Z1302,Z1302⟩,⟨Z2198,Z6218,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R Z7023 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4604,Z665,Z665⟩,⟨(R Z1442 u96 96),(R (R Z5601 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2358,Z6436,Z2358,Z2358⟩,⟨(R u64 Z3270 64),(R Z7159 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,Z7440,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z5220,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5736,Z1802,Z1802⟩,⟨Z2623,Z6694,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z315 79),Z3833,Z7663,(R u79 Z315 79)⟩,⟨Z1161,Z5372,Z1161,Z1161⟩,⟨Z1982,Z6010,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6866 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4372 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1329,(R (R Z5518 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2243,(R Z6284 u111 111),Z2243,Z2243⟩,⟨(R u64 Z3059 64),(R Z7065 u111 111),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4790 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1478,(R (R Z5619 u32 32) u96 96),Z1478,Z1478⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6510 u104 104),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3691,Z7470,(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5772 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2693 120),Z6744,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,Z7708,(R u4 Z353 4)⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),Z5403,(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨Z2031,(R Z6092 u111 111),Z2031,Z2031⟩,⟨(R u57 Z2920 57),(R Z6914 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4444 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R Z5545 u106 106),Z1363,Z1363⟩,⟨(R Z2291 u106 106),(R Z6328 u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3105,Z7095,Z3105,Z3105⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u86 Z1531 86),(R (R Z5638 u32 32) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2425 u15 15),Z6553,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3451,(R Z7287 u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z175,Z3729,Z7535,Z175⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5806,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),Z6782,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3986 u78 78),Z7759,(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6150,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6988,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4486,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1398,Z5584,Z1398,Z1398⟩,⟨Z2339,(R Z6380 u104 104),Z2339,Z2339⟩,⟨(R (R Z3206 u118 118) u128 128),Z7126,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z879,(R Z4851 u78 78),Z879,Z879⟩,⟨(R u79 Z1596 79),(R Z5663 u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2469,(R Z6606 u104 104),Z2469,Z2469⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,Z7358,(R u1 Z9 1)⟩,⟨(R u86 Z895 86),(R (R Z4860 u78 78) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u1 Z1674 1),(R Z5669 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2474 64),(R Z6618 u111 111),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3737,(R Z7561 u111 111),(R u65 Z206 65)⟩,⟨(R u86 Z1108 86),Z5312,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6788,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7773 u111 111),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5446,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨(R u57 Z2949 57),(R Z6998 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨Z1418,(R (R Z5589 u32 32) u96 96),Z1418,Z1418⟩,⟨(R Z2347 u111 111),Z6394,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3217 64),Z7133,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7401,(R u65 Z31 65)⟩,⟨Z952,(R Z4892 u78 78),Z952,Z952⟩,⟨(R Z1762 u106 106),(R Z5715 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,(R Z6668 u104 104),Z2576,Z2576⟩⟩,⟨⟨Z258,Z3789,(R Z7627 u111 111),Z258⟩,⟨Z1141,(R (R Z5345 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1949,Z5970,Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R Z6842 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4272,(R Z7824 u111 111),(R Z514 u15 15)⟩,⟨Z1313,Z5501,Z1313,Z1313⟩,⟨Z2213,Z6242,Z2213,Z2213⟩,⟨(R u57 Z3001 57),Z7043,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z670,Z4624,Z670,Z670⟩,⟨Z1450,(R (R Z5607 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2363,Z6462,Z2363,Z2363⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7448,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z5233,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨Z2646,Z6727,Z2646,Z2646⟩⟩,⟨⟨Z330,Z3841,Z7690,Z330⟩,⟨Z1174,(R Z5379 u106 106),Z1174,Z1174⟩,⟨Z1995,Z6044,Z1995,Z1995⟩,⟨(R u117 Z2846 117),(R Z6878 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4426 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,Z5529,Z1337,Z1337⟩,⟨Z2264,Z6300,Z2264,Z2264⟩,⟨Z3072,Z7072,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1487,(R (R Z5625 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2403,Z6520,Z2403,Z2403⟩,⟨Z3386,Z7252,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,Z7479,(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z5265,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5782 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z6760,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7730 u111 111),(R u68 Z372 68)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5411,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R Z2054 u56 56),Z6118,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2928 57),Z6939,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4458 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5553,Z1372,Z1372⟩,⟨Z2299,(R Z6337 u111 111),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7108,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5645 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u64 Z2457 64),Z6562,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3471,(R Z7301 u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7365,(R u1 Z15 1)⟩,⟨(R u86 Z908 86),(R (R Z4867 u78 78) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u65 Z1698 65),Z5677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6634,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3754,Z7579,(R u65 Z213 65)⟩,⟨(R u86 Z1116 86),(R (R Z5327 u32 32) u96 96),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1919,Z5835,Z1919,Z1919⟩,⟨(R u53 Z2735 53),Z6802,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z453,(R Z4022 u78 78),(R Z7783 u104 104),Z453⟩,⟨(R u121 Z1279 121),Z5463,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,Z6196,Z2159,Z2159⟩,⟨(R u57 Z2953 57),Z7005,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z658,(R Z4562 u106 106),Z658,Z658⟩,⟨Z1423,(R (R Z5593 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2351,Z6416,Z2351,Z2351⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7141,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7419,Z35⟩,⟨Z961,(R Z4903 u78 78),Z961,Z961⟩,⟨Z1776,Z5719,Z1776,Z1776⟩,⟨Z2601,(R Z6677 u111 111),Z2601,Z2601⟩⟩,⟨⟨Z281,Z3803,Z7643,Z281⟩,⟨Z1153,(R (R Z5350 u32 32) u96 96),Z1153,Z1153⟩,⟨(R (R Z1971 u104 104) u118 118),Z5986,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u53 Z2818 53),Z6846,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z519 u15 15),Z4311,(R (R Z7837 u104 104) u111 111),(R Z519 u15 15)⟩,⟨Z1319,(R (R Z5510 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2224,Z6258,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z7057,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z676,Z4654,Z676,Z676⟩,⟨Z1470,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1470,Z1470⟩,⟨Z2367,Z6480,Z2367,Z2367⟩,⟨Z3335,Z7191,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R Z7455 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5758 u106 106),Z1818,Z1818⟩,⟨(R Z2661 u123 123),Z6736,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R Z7694 u111 111),(R u4 Z340 4)⟩,⟨Z1178,Z5389,Z1178,Z1178⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),Z6891,(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4434 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,Z5534,Z1341,Z1341⟩,⟨Z2275,Z6312,Z2275,Z2275⟩,⟨Z3094,(R Z7076 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4825 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1498,(R (R Z5630 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2409,Z6526,Z2409,Z2409⟩,⟨Z3418,Z7261,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,Z7497,(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5277,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1865 u104 104),Z5789,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2705 120),Z6768,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,Z7744,(R u1 Z389 1)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5428,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u57 Z2086 57),Z6132,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z6967,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,(R (R Z4462 u32 32) u96 96),Z605,Z605⟩,⟨(R Z1390 u123 123),Z5559,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2318,Z6350,Z2318,Z2318⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1571,(R (R Z5652 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u64 Z2462 64),(R Z6580 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3486,Z7316,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7373,(R u65 Z22 65)⟩,⟨Z930,(R Z4875 u78 78),Z930,Z930⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6644 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3775,Z7593,Z225⟩,⟨(R (R u86 Z1126 86) u118 118),Z5334,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R Z6823 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,(R Z4048 u78 78),(R Z7791 u111 111),Z464⟩,⟨Z1296,Z5474,Z1296,Z1296⟩,⟨Z2193,(R Z6210 u104 104),Z2193,Z2193⟩,⟨(R u121 Z2973 121),(R Z7013 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z662,Z4592,Z662,Z662⟩,⟨Z1435,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨Z2355,(R Z6428 u104 104),Z2355,Z2355⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7149 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z7430,(R u4 (R u1 Z39 1) 4)⟩,⟨Z968,Z5207,Z968,Z968⟩,⟨Z1796,Z5725,Z1796,Z1796⟩,⟨(R Z2611 u118 118),(R Z6689 u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z304,Z3809,Z7655,Z304⟩,⟨Z1157,Z5362,Z1157,Z1157⟩,⟨(R (R Z1976 u104 104) u118 118),Z6004,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u53 Z2822 53),(R Z6853 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z531 79),Z4364,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1326,(R (R Z5514 u32 32) u96 96),Z1326,Z1326⟩,⟨(R (R Z2240 u111 111) u123 123),Z6278,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),Z7061,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4708,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1474,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1474,Z1474⟩,⟨Z2382,Z6500,Z2382,Z2382⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3684,Z7464,(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5762 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6740,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3873,Z7700,(R u4 Z347 4)⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6080 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R Z6898 u111 111),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4438 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1353,Z5541,Z1353,Z1353⟩,⟨Z2287,Z6322,Z2287,Z2287⟩,⟨(R (R Z3101 u123 123) u128 128),Z7080,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1507,(R (R Z5635 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2418,(R Z6546 u104 104),Z2418,Z2418⟩,⟨Z3427,(R Z7275 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3725,Z7522,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z5284,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5800,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2710 120),Z6775,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3891,(R Z7754 u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R Z6146 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6978,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4466 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨Z2326,Z6370,Z2326,Z2326⟩,⟨Z3183,Z7123,Z3183,Z3183⟩⟩,⟨⟨Z859,(R Z4848 u78 78),Z859,Z859⟩,⟨Z1592,Z5656,Z1592,Z1592⟩,⟨(R u64 Z2466 64),Z6594,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3493,Z7339,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z7388,(R u65 Z27 65)⟩,⟨Z941,(R Z4883 u78 78),Z941,Z941⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6660 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z249 u22 22),Z3782,Z7601,(R Z249 u22 22)⟩,⟨Z1134,(R (R Z5341 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1939,Z5915,Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z6835,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4228,(R Z7800 u111 111),(R Z490 u106 106)⟩,⟨Z1305,Z5486,Z1305,Z1305⟩,⟨Z2204,Z6220,Z2204,Z2204⟩,⟨(R u121 Z2979 121),(R Z7028 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4612,Z666,Z666⟩,⟨(R Z1443 u96 96),(R (R Z5602 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2359,(R Z6440 u111 111),Z2359,Z2359⟩,⟨(R u64 Z3276 64),(R (R Z7160 u104 104) u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,(R Z7441 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5222 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5737,Z1803,Z1803⟩,⟨Z2634,Z6716,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z316 79),Z3835,(R Z7674 u104 104),(R u79 Z316 79)⟩,⟨Z1163,(R Z5373 u106 106),Z1163,Z1163⟩,⟨Z1983,Z6014,Z1983,Z1983⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6870 u104 104),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z543,Z4377,Z543,Z543⟩,⟨Z1330,(R (R Z5519 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2245,Z6286,Z2245,Z2245⟩,⟨Z3062,Z7066,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z739 79),(R Z4793 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1479,(R (R Z5620 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2398 u78 78),(R Z6512 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,(R Z7471 u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5773 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,(R Z6745 u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z361 68),Z3877,Z7714,(R u68 Z361 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5405,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2032,Z6106,Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z6922,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4446 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,(R Z5549 u106 106),Z1364,Z1364⟩,⟨(R Z2292 u106 106),Z6330,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7097,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1533,(R (R Z5640 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2426 u15 15),Z6554,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3730,(R Z7536 u111 111),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z5305,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5809,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),Z6783,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3987 u78 78),(R Z7760 u111 111),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6153,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6992,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z644,Z4488,Z644,Z644⟩,⟨Z1403,Z5585,Z1403,Z1403⟩,⟨(R Z2342 u111 111),Z6382,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7128,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4852 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u79 Z1598 79),(R Z5664 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u64 Z2470 64),(R Z6608 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3501,(R Z7350 u111 111),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7359 u111 111),(R u1 Z12 1)⟩,⟨(R u86 Z897 86),(R (R Z4861 u78 78) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1689 65),(R Z5670 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6622,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z207 65),Z3738,Z7574,(R u65 Z207 65)⟩,⟨(R u86 Z1110 86),(R (R Z5314 u32 32) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1913 117),Z5822,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6789,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,(R Z4008 u78 78),(R Z7776 u104 104),Z436⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,Z6170,Z2154,Z2154⟩,⟨(R u57 Z2950 57),Z7002,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z655,Z4552,Z655,Z655⟩,⟨(R Z1419 u32 32),(R (R Z5590 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨(R u64 Z3219 64),(R Z7134 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,Z7407,(R u65 Z32 65)⟩,⟨Z954,(R Z4893 u78 78),Z954,Z954⟩,⟨(R Z1763 u106 106),(R Z5716 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2581,Z6673,Z2581,Z2581⟩⟩,⟨⟨(R u86 Z264 86),Z3792,Z7633,(R u86 Z264 86)⟩,⟨Z1143,(R (R Z5346 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1957,Z5972,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6843,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4284,(R Z7827 u111 111),(R Z515 u15 15)⟩,⟨Z1315,Z5502,Z1315,Z1315⟩,⟨Z2215,Z6250,Z2215,Z2215⟩,⟨(R u57 Z3002 57),Z7049,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨Z1455,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1455,Z1455⟩,⟨Z2364,(R Z6470 u104 104),Z2364,Z2364⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,Z7449,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z5234,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5753 u106 106),Z1815,Z1815⟩,⟨Z2649,Z6732,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3854,(R Z7691 u104 104),Z334⟩,⟨Z1175,(R Z5381 u106 106),Z1175,Z1175⟩,⟨Z1998,Z6050,Z1998,Z1998⟩,⟨(R u117 Z2847 117),Z6888,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4428 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,Z5530,Z1338,Z1338⟩,⟨Z2267,Z6306,Z2267,Z2267⟩,⟨Z3076,Z7073,Z3076,Z3076⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1495,(R (R Z5626 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2404,(R Z6521 u111 111),Z2404,Z2404⟩,⟨Z3412,Z7253,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3712,(R Z7480 u111 111),(R u68 Z165 68)⟩,⟨(R u53 Z1039 53),Z5266,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1859 68),(R Z5786 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,(R Z6761 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R Z7735 u104 104),(R u68 Z377 68)⟩,⟨(R u120 Z1215 120),Z5416,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2055 u56 56),Z6125,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2929 57),(R Z6940 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4459 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z5556,Z1373,Z1373⟩,⟨Z2300,(R Z6338 u111 111),Z2300,Z2300⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7110,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z833,(R (R Z4839 u78 78) u106 106),Z833,Z833⟩,⟨Z1564,(R (R Z5646 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2459,Z6570,Z2459,Z2459⟩,⟨Z3472,Z7302,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7366,(R u1 Z18 1)⟩,⟨Z914,(R Z4868 u78 78),Z914,Z914⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6636,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7584,(R u65 Z214 65)⟩,⟨(R u86 Z1119 86),Z5328,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6808,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z459,(R Z4028 u78 78),(R (R Z7784 u104 104) u111 111),Z459⟩,⟨(R u121 Z1280 121),(R Z5466 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z6200,Z2161,Z2161⟩,⟨(R u57 Z2954 57),(R Z7006 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z659,(R Z4563 u106 106),Z659,Z659⟩,⟨Z1424,(R (R Z5595 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2352,Z6418,Z2352,Z2352⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7142 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7423,(R u4 (R u1 Z36 1) 4)⟩,⟨Z964,(R (R Z5195 u32 32) u96 96),Z964,Z964⟩,⟨Z1782,Z5722,Z1782,Z1782⟩,⟨Z2602,(R Z6678 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z291,Z3805,(R Z7646 u104 104),Z291⟩,⟨Z1154,(R (R Z5351 u32 32) u96 96),Z1154,Z1154⟩,⟨(R (R Z1973 u104 104) u118 118),Z5994,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u53 Z2819 53),Z6848,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z523,(R (R Z4318 u32 32) u96 96),(R Z7843 u111 111),Z523⟩,⟨Z1320,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1320,Z1320⟩,⟨(R (R Z2236 u111 111) u123 123),Z6262,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),Z7058,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z677,Z4656,Z677,Z677⟩,⟨Z1471,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1471,Z1471⟩,⟨Z2368,Z6494,Z2368,Z2368⟩,⟨Z3337,Z7192,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,Z7456,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5759 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u123 123),Z6737,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3864,Z7695,(R u4 Z341 4)⟩,⟨Z1179,Z5390,Z1179,Z1179⟩,⟨Z2022,Z6074,Z2022,Z2022⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6892,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4435 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z5536,Z1346,Z1346⟩,⟨Z2276,Z6314,Z2276,Z2276⟩,⟨Z3098,Z7077,Z3098,Z3098⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1499,(R (R Z5631 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2412,Z6534,Z2412,Z2412⟩,⟨Z3422,(R Z7262 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,Z7508,(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5278,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2706,Z6769,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R Z7745 u111 111),(R u1 Z392 1)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6134,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z6968 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z607,(R (R Z4463 u32 32) u96 96),Z607,Z607⟩,⟨(R Z1391 u123 123),Z5560,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2319,Z6358,Z2319,Z2319⟩,⟨(R u64 Z3171 64),Z7120,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4844 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5653 u106 106),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2463,Z6581,Z2463,Z2463⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7379,(R u65 Z24 65)⟩,⟨Z935,(R Z4876 u78 78),Z935,Z935⟩,⟨Z1729,Z5691,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6654 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3776,(R Z7594 u111 111),Z228⟩,⟨(R (R u86 Z1127 86) u118 118),Z5337,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z1933,Z5856,Z1933,Z1933⟩,⟨(R u117 Z2745 117),Z6825,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z469,(R (R Z4202 u32 32) u96 96),Z7792,Z469⟩,⟨Z1299,Z5478,Z1299,Z1299⟩,⟨Z2194,(R Z6212 u104 104),Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z7018,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z663,Z4596,Z663,Z663⟩,⟨Z1436,(R (R Z5599 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2356,Z6430,Z2356,Z2356⟩,⟨(R u64 Z3265 64),Z7154,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,Z7434,(R u68 (R u65 Z62 65) 68)⟩,⟨Z969,(R (R Z5209 u32 32) u96 96),Z969,Z969⟩,⟨Z1797,Z5730,Z1797,Z1797⟩,⟨Z2613,(R Z6690 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R Z306 u15 15),Z3823,Z7656,(R Z306 u15 15)⟩,⟨Z1158,Z5364,Z1158,Z1158⟩,⟨Z1977,(R Z6006 u104 104),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6859,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u79 Z532 79),Z4368,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1327,(R (R Z5515 u32 32) u96 96),Z1327,Z1327⟩,⟨(R (R Z2241 u111 111) u123 123),Z6280,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3052,(R Z7062 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1475,(R (R Z5617 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2388,Z6502,Z2388,Z2388⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R Z7465 u111 111),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5766 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6741,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7701,(R u4 Z351 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5397,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6086,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2916 57),Z6904,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4440 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,(R Z5542 u106 106),Z1355,Z1355⟩,⟨(R Z2289 u106 106),Z6324,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3102 u123 123),Z7087,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1510,(R (R Z5636 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2423 u15 15),(R Z6548 u104 104),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3428,(R Z7279 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3726,Z7526,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z5290,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5801,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2716,(R Z6776 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3923 u32 32) u96 96),(R Z7755 u104 104),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R Z6148 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6979 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4467 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1396,Z5574,Z1396,Z1396⟩,⟨Z2328,Z6374,Z2328,Z2328⟩,⟨Z3203,Z7124,Z3203,Z3203⟩⟩,⟨⟨Z864,(R (R Z4849 u78 78) u106 106),Z864,Z864⟩,⟨(R u79 Z1593 79),Z5660,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2467,Z6602,Z2467,Z2467⟩,⟨Z3495,Z7343,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7392 u111 111),(R u65 Z28 65)⟩,⟨Z947,(R Z4887 u78 78),Z947,Z947⟩,⟨Z1750,(R Z5708 u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6662 u104 104) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z250,Z3784,(R Z7602 u111 111),Z250⟩,⟨Z1135,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z1940,Z5927,Z1940,Z1940⟩,⟨(R u117 Z2750 117),(R Z6836 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4252,(R (R Z7805 u104 104) u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1310,Z5487,Z1310,Z1310⟩,⟨Z2207,(R Z6222 u111 111),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7031 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z667,Z4616,Z667,Z667⟩,⟨(R Z1445 u96 96),(R (R Z5603 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2360,Z6450,Z2360,Z2360⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7163,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7444,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z5224,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5740,Z1805,Z1805⟩,⟨Z2635,Z6720,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z321 79),Z3837,(R Z7682 u111 111),(R u79 Z321 79)⟩,⟨Z1164,(R Z5374 u106 106),Z1164,Z1164⟩,⟨Z1984,Z6016,Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R (R Z6871 u104 104) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4379,Z546,Z546⟩,⟨Z1331,(R (R Z5520 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2246,Z6294,Z2246,Z2246⟩,⟨(R u64 Z3069 64),Z7068,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4799 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1481,(R (R Z5622 u32 32) u96 96),Z1481,Z1481⟩,⟨(R (R Z2399 u78 78) u106 106),Z6513,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3382,Z7248,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3694,(R Z7474 u104 104),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z5256,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5776 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2697 120),Z6746,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R Z7719 u104 104),(R u68 Z365 68)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z5406,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2034,Z6110,Z2034,Z2034⟩,⟨(R u57 Z2922 57),Z6928,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4448 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,(R Z5550 u106 106),Z1367,Z1367⟩,⟨Z2293,Z6332,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7098,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u86 Z1535 86),(R (R Z5641 u32 32) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,Z6556,Z2454,Z2454⟩,⟨Z3458,Z7296,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3732,Z7542,(R u1 Z180 1)⟩,⟨(R u86 Z1103 86),Z5306,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1905 117),Z5814,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),Z6784,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u78 78),Z7761,(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z6994,Z2946,Z2946⟩⟩,⟨⟨Z645,Z4522,Z645,Z645⟩,⟨Z1404,Z5586,Z1404,Z1404⟩,⟨(R Z2344 u111 111),Z6386,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3209 u118 118),Z7129,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4853 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u79 Z1599 79),(R Z5665 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2471 64),Z6610,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3503,Z7353,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36771 ok36771)
