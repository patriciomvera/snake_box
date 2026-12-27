import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1044959921273897028) (lf 90117)) (node (lf 127005875314855) (lf 981880385204600878) (lf 7010483408616565243930) (lf 127005875314855)) (node (lf 8486466157489772093574) (lf 6715398563727063498796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122610245099727) (lf 1117004865827799116) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187973) (lf 3227961) (lf 7674566187574735667212) (lf 1187973)) (node (lf 34637904994343) (lf 112159112200268) (lf 7969849211738563002400) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 6862999539014284247086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608413863) (lf 1135024762163855446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 3391845) (lf 7674593210272011567118) (lf 14026940557)) (node (lf 134702591025301) (lf 1117019160485757030) (lf 8560262124484747264048) (lf 134702591025301)) (node (lf 48933972369477) (lf 9371864822732938641460) (lf 48933972369477) (lf 48933972369477)) (node (lf 909359) (lf 1022439170734014478) (lf 909359) (lf 909359))) (node (node (lf 14564139161) (lf 12214919222) (lf 8117360107336654782484) (lf 14564139161)) (node (lf 34638576148527) (lf 12482936890) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961242) (lf 8486511180285328752694) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 1130500274231050272) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597573) (lf 3211543) (lf 1044959922616074328) (lf 1597573)) (node (lf 3825541157) (lf 963869285229969460) (lf 7674638252865355120666) (lf 3825541157)) (node (lf 15638012103) (lf 8486313016404165951532) (lf 15638012103) (lf 15638012103)) (node (lf 53332689952801) (lf 9371909873022863589454) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624254603) (lf 3260741) (lf 7231916387398939181068) (lf 13624254603)) (node (lf 131403384938639) (lf 1144027563976278094) (lf 8117540257918819696672) (lf 131403384938639)) (node (lf 131406606508239) (lf 7600896323561772761134) (lf 131406606508239) (lf 131406606508239)) (node (lf 136904835915945) (lf 9372081016405773746266) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161207443) (lf 3506539) (lf 8191327224318187470862) (lf 14161207443)) (node (lf 105015642841255) (lf 11543412780) (lf 8560262132181328658494) (lf 105015642841255)) (node (lf 48934106488855) (lf 8265123228703135580212) (lf 48934106488855) (lf 48934106488855)) (node (lf 7315726417) (lf 855765299705135124) (lf 7315726417) (lf 7315726417))) (node (node (lf 2214813709) (lf 14630821978) (lf 8117459186528457113620) (lf 2214813709)) (node (lf 1144019321196298414) (lf 136353133035596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555817045) (lf 8265069188806141919290) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 1022425978070679588) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1155205) (lf 3227941) (lf 6493920523659648335884) (lf 1155205)) (node (lf 3154485291) (lf 100064484294710) (lf 7969930273233320935450) (lf 3154485291)) (node (lf 14698537163) (lf 8264979109117012951084) (lf 14698537163) (lf 14698537163)) (node (lf 123710025179297) (lf 981902372551442516) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 8117504218126684389388) (lf 7527046280383705464964)) (node (lf 11879702697) (lf 981902375437156438) (lf 8560172045895129923620) (lf 11879702697)) (node (lf 5436465229) (lf 9371909855430677545006) (lf 5436465229) (lf 5436465229)) (node (lf 1958125) (lf 1022395190134030348) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3473785) (lf 7674539170375017906196) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 11677761582) (lf 8560289158177139441734) (lf 12416639129)) (node (lf 999917878962176150) (lf 7896044233139708969014) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 679987) (lf 1022408384944848918) (lf 679987) (lf 679987))) (node (node (lf 15100813457) (lf 17046757502) (lf 6493974572352735019030) (lf 15100813457)) (node (lf 14161584323) (lf 15435874388) (lf 14161584323) (lf 14161584323)) (node (lf 68725718556749) (lf 1008908577824047162) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072701) (lf 1022418282294476848) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335879) (lf 3457327) (lf 6125012663782550487052) (lf 335879)) (node (lf 11068532859376786292772) (lf 102263507550266) (lf 6789149504627947126816) (lf 11068532859376786292772)) (node (lf 100344827939109294114897932) (lf 1035922479140995116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811043) (lf 126450683117652) (lf 811043) (lf 811043))) (node (node (lf 1140973581) (lf 3277145) (lf 8191029986742780477454) (lf 1140973581)) (node (lf 12550824083) (lf 1035951068658057312) (lf 7674674293757002055728) (lf 12550824083)) (node (lf 1008921229322190992) (lf 819754094939258932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893005) (lf 1022439170599796748) (lf 893005) (lf 893005))) (node (node (lf 5972893719) (lf 3539327) (lf 6493992585651732906004) (lf 5972893719)) (node (lf 12550824091) (lf 138550545711156) (lf 12550824091) (lf 12550824091)) (node (lf 136904298930391) (lf 9298086854736732602422) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131061) (lf 1130500273828397082) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791237) (lf 8191183113528157863958) (lf 88255274378863047984037892)) (node (lf 112163408068740) (lf 15033204832) (lf 112163408068740) (lf 112163408068740)) (node (lf 53332690001999) (lf 1144026463994544204) (lf 53332690001999) (lf 53332690001999)) (node (lf 1040509) (lf 1022435875017654328) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 90119) (lf 3211529) (lf 1022438074980466758) (lf 90119)) (node (lf 127005875364007) (lf 1035923580733145134) (lf 8117288053041151606810) (lf 127005875364007)) (node (lf 5436416071) (lf 7895990184446622285868) (lf 5436416071) (lf 5436416071)) (node (lf 1008928926708973774) (lf 9372062994310682837068) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1253521) (lf 3391803) (lf 8560009903114404757516) (lf 1253521)) (node (lf 34637770711055) (lf 981896877879017548) (lf 7674728328156437577760) (lf 34637770711055)) (node (lf 44535523106831) (lf 8264952088618760306734) (lf 44535523106831) (lf 44535523106831)) (node (lf 1044962122311188646) (lf 9372062999808240975958) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 8560081961807954444302) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1135043454465704056) (lf 7674701319752812838968) (lf 34638441930791)) (node (lf 51133264076821) (lf 963869282075836468) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735119) (lf 1022401787740766228) (lf 8523735119) (lf 8523735119))) (node (node (lf 6107127827) (lf 13690830853) (lf 7969822183543728963604) (lf 6107127827)) (node (lf 1432213954964701238) (lf 12483067962) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 122610379350227) (lf 1144014369366769718) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986667575) (lf 1022425977802244128) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3326231) (lf 5682236762817187397644) (lf 1204363)) (node (lf 7046897705) (lf 1008905281503756340) (lf 7969822186842263846938) (lf 7046897705)) (node (lf 14564335817) (lf 819749695819005996) (lf 14564335817) (lf 14564335817)) (node (lf 53332555800609) (lf 9150566958536455831630) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476885643) (lf 3211591) (lf 8191147079233580695564) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 119852807913477) (lf 8560289137286418513952) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 837765194913890350) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117020816129196200) (lf 9371981940512506298464) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1220629) (lf 3441009) (lf 6493929535256949604372) (lf 1220629)) (node (lf 828762948696850582) (lf 136350985551916) (lf 8117504248913009967172) (lf 828762948696850582)) (node (lf 103366625961301253300994070) (lf 9371927873127721943092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 860209) (lf 936830092997951508) (lf 860209) (lf 860209))) (node (node (lf 6241345549) (lf 819205) (lf 8191291198819703324692) (lf 6241345549)) (node (lf 12819308705) (lf 117661569302606) (lf 12819308705) (lf 12819308705)) (node (lf 51133398294605) (lf 9371873833230728282170) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905574121656) (lf 1022439172210409508) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1105927) (lf 3211559) (lf 7674512144379207122956) (lf 1105927)) (node (lf 11745468587) (lf 1008906381015384118) (lf 8117540254620284813338) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 7896125292435443646508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 123709890896033) (lf 1117010363385823316) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 43433863553039) (lf 3342673) (lf 8560280119092047478796) (lf 43433863553039)) (node (lf 797232803100295312) (lf 1035945570965700694) (lf 6789194543922755797030) (lf 797232803100295312)) (node (lf 6510223437) (lf 9371954891426951331886) (lf 6510223437) (lf 6510223437)) (node (lf 1941675) (lf 1022405085738827788) (lf 1941675) (lf 1941675))) (node (node (lf 118207768879251) (lf 3391869) (lf 8559982885914686996500) (lf 118207768879251)) (node (lf 12416622761) (lf 139649654702126) (lf 8560280156475442823248) (lf 12416622761)) (node (lf 1777753) (lf 9150422830154240180278) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 1022424877619511318) (lf 2007251) (lf 2007251))) (node (node (lf 11476967587) (lf 819749699107340332) (lf 8117288050842128351254) (lf 11476967587)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 123709890977997) (lf 9372062984415078187066) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980484317) (lf 936845486160740400) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 335877) (lf 3260721) (lf 7305604284502109274124) (lf 335877)) (node (lf 11611234469) (lf 1008908577555300357) (lf 6789194540624220913696) (lf 11611234469)) (node (lf 121510062301381) (lf 8265105209906579554348) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731139018789) (lf 1117019159478976596) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3391835) (lf 7010456380421731205134) (lf 2214731789)) (node (lf 29140480991253) (lf 1144037459715145824) (lf 8117423173124600873008) (lf 29140480991253)) (node (lf 5839167571) (lf 7527109350565335220276) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 1022405085873045518) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825475609) (lf 1089543) (lf 8117306064141126238228) (lf 3825475609)) (node (lf 1532085) (lf 113261912113206) (lf 1532085) (lf 1532085)) (node (lf 136904298930377) (lf 1008906378532257846) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564565) (lf 1022425977399590938) (lf 7852564565) (lf 7852564565))) (node (node (lf 810740302977712260) (lf 94564711235591) (lf 7674737329858134196246) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69825364451415) (lf 9371909871923351961676) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040481) (lf 1022424880303865918) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 1022438075651555408) (lf 548875)) (node (lf 8486322024707362447494) (lf 1144009971790233646) (lf 8117306067439661121562) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 9371729710346070769708) (lf 5973286981) (lf 5973286981)) (node (lf 1144036915530088654) (lf 1035941170838667342) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1646745) (lf 3522875) (lf 8560027917512914272268) (lf 1646745)) (node (lf 105015240155303) (lf 112159112331340) (lf 7674737335355692335136) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 7527091332868290822190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500755045) (lf 9371954915616207143002) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422740499) (lf 3457383) (lf 7674728318260832927758) (lf 3422740499)) (node (lf 65424633159703) (lf 1144052852743716988) (lf 8560280143281303289912) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 1116991671688134708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 1022408384810631188) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868939) (lf 13825531982) (lf 7674701299961603538964) (lf 120409073868939)) (node (lf 17114325179) (lf 139650460008506) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 9372080996614564446262) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440164409) (lf 1130524463487221792) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597587) (lf 3522845) (lf 7010402336126691033100) (lf 1597587)) (node (lf 15637749927) (lf 1116991671687872517) (lf 8117423161029972967450) (lf 15637749927)) (node (lf 5302231115) (lf 8486322023603420708908) (lf 5302231115) (lf 5302231115)) (node (lf 6510288977) (lf 9371954909019137376334) (lf 6510288977) (lf 6510288977))) (node (node (lf 5167489035) (lf 3342663) (lf 7674701295563557027852) (lf 5167489035)) (node (lf 1450033) (lf 6711574533) (lf 8117360116132747804708) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9371864819434403758126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893003) (lf 1144040757645852772) (lf 893003) (lf 893003))) (node (node (lf 5704687637) (lf 3359091) (lf 8117243013746342936596) (lf 5704687637)) (node (lf 66524279136309) (lf 100067235512366) (lf 8191345268403510935620) (lf 66524279136309)) (node (lf 122610110882003) (lf 1116991671688265780) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 1022438071625023508) (lf 974965) (lf 974965))) (node (node (lf 6241296397) (lf 15436144742) (lf 8560262109091584475156) (lf 6241296397)) (node (lf 1450145) (lf 126457662455886) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 102261292957754) (lf 6241869901) (lf 6241869901)) (node (lf 1024123) (lf 1022421580158320678) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3375405) (lf 8559955859918876213260) (lf 581639)) (node (lf 12550791339) (lf 1116992772072472630) (lf 8560280126788628873242) (lf 12550791339)) (node (lf 44535388872717) (lf 9298077842039919706156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1013431976714764448) (lf 119853479051348) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 113811198713999) (lf 3490133) (lf 6493920524759159963662) (lf 113811198713999)) (node (lf 3557187619) (lf 119855693725786) (lf 7674674288259443916838) (lf 3557187619)) (node (lf 114912858316945) (lf 9372080992216517935150) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859787) (lf 1022418279878557708) (lf 1859787) (lf 1859787))) (node (node (lf 963853893275631750) (lf 3506557) (lf 7010483405318030360596) (lf 963853893275631750)) (node (lf 9150418326558640242840) (lf 113261777895476) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66526963769431) (lf 8043699250522946633782) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 1022438071759241238) (lf 2056371) (lf 2056371))) (node (node (lf 8338730055520019054755) (lf 918828890909671468) (lf 7305658333195195957270) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 138552827412566) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160135155916) (lf 9371873843126332932172) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523604031) (lf 1022435874480783408) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598033) (lf 3473717) (lf 8191048000041778364428) (lf 598033)) (node (lf 11879686285) (lf 1116994970222804997) (lf 8117360113933724549152) (lf 11879686285)) (node (lf 121510062301325) (lf 9150566939844758159404) (lf 121510062301325) (lf 121510062301325)) (node (lf 107598678076771388835266596) (lf 1144052852273938516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3539291) (lf 6493974567954688507918) (lf 5436088337)) (node (lf 11363716797751741530132) (lf 136348368306276) (lf 8117450194722365145136) (lf 11363716797751741530132)) (node (lf 6107619411) (lf 8043618184630142189620) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 1022418280012775438) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 11543830572) (lf 7010510426915794632724) (lf 10805780631)) (node (lf 16980074677) (lf 123157516910646) (lf 16980074677) (lf 16980074677)) (node (lf 1117015867454570648) (lf 8043744286519220420662) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114357) (lf 1022435873004388378) (lf 16712114357) (lf 16712114357))) (node (node (lf 30239724216359) (lf 1135001673023848492) (lf 8560226081394077073430) (lf 30239724216359)) (node (lf 127007486189767) (lf 17046683748) (lf 127007486189767) (lf 127007486189767)) (node (lf 12913288357932669026390) (lf 9150566957436944203852) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 991329) (lf 1022435875420307518) (lf 991329) (lf 991329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 1130531063778312272) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 918833285130780677) (lf 7674593216869081333786) (lf 3288670247)) (node (lf 7047159881) (lf 810742496564248620) (lf 7047159881) (lf 7047159881)) (node (lf 53332690018385) (lf 8265105228598277226574) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812062219) (lf 3547567) (lf 8117315066942334484492) (lf 1812062219)) (node (lf 131403519221903) (lf 1144026464464650316) (lf 7969930276531855818784) (lf 131403519221903)) (node (lf 114912858300559) (lf 819750796404375598) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121032805) (lf 9298194960918998990938) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013707411) (lf 3359083) (lf 7969885230639977381902) (lf 12013707411)) (node (lf 101717107957911) (lf 100067101294636) (lf 8117504245614475083838) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 8265105214304626065460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040714415) (lf 792714906532446228) (lf 16040714415) (lf 16040714415))) (node (node (lf 119859250946186) (lf 14362001413) (lf 8117450179329202356244) (lf 119859250946186)) (node (lf 105015911309487) (lf 119860458373196) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029609626) (lf 8265060181606887161914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8120901689) (lf 1022413883442593828) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 106501) (lf 3277089) (lf 5682263784414951669772) (lf 106501)) (node (lf 12416589993) (lf 1144013269854748677) (lf 8191237158922709663770) (lf 12416589993)) (node (lf 13758980291) (lf 7600896322462261133356) (lf 13758980291) (lf 13758980291)) (node (lf 123710025212121) (lf 9298194954321929224270) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 8560172032700990390284) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 136348368306260) (lf 7674701308757696561188) (lf 11215841098488869093392)) (node (lf 8781650092566125265038) (lf 981880382318870574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811083) (lf 9298276032309361573990) (lf 811083) (lf 811083))) (node (node (lf 98966046916740) (lf 3506547) (lf 6125012668180596998164) (lf 98966046916740)) (node (lf 11511308765289616048152) (lf 11677630510) (lf 8191291226307494019142) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 9372080995515052818484) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 1130531059751780372) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 16912449541) (lf 5903651740395191353366) (lf 1318945)) (node (lf 5033746499) (lf 14362001492) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 963872581550260282) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 1022435873809694758) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3506477) (lf 8191029985643268849676) (lf 1630343)) (node (lf 6862972516324592599178) (lf 918836583665713157) (lf 7674584212968361459744) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 9371873825534146887724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859683) (lf 1144034160575987796) (lf 1859683) (lf 1859683))) (node (node (lf 7600842263877932630150) (lf 3473751) (lf 8117234003248553295886) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1144034161046044762) (lf 7674728331454972461094) (lf 12550856883)) (node (lf 123709085556881) (lf 819754093865517108) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224444023323630321834) (lf 1022431474018287628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1253401) (lf 3408255) (lf 7969714097152671875092) (lf 1253401)) (node (lf 11585104751532957843482) (lf 123157382692916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103972048106303450790821912) (lf 9371864823832450269238) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1126034062429536434) (lf 1022405086678351898) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 29140078370853) (lf 94563637493767) (lf 8117360108436166410262) (lf 29140078370853)) (node (lf 97926681115943860034904068) (lf 126458467762266) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1826911) (lf 112156897607756) (lf 1826911) (lf 1826911)) (node (lf 140204511707326) (lf 1022421581366280248) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1187975) (lf 3424567) (lf 6493974566855176880140) (lf 1187975)) (node (lf 15906218125) (lf 1144016568860000314) (lf 7969822190140798730272) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 9150620983040286703660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108203214782563847118798886) (lf 1008923970986836054) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456911) (lf 3318163) (lf 8117288046444081840142) (lf 11879456911)) (node (lf 12148170917) (lf 139646433263621) (lf 8117504237917893689392) (lf 12148170917)) (node (lf 14698569923) (lf 918833285667848244) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 1022431474152505358) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 12080021509) (lf 7010555462912068419604) (lf 12416393365)) (node (lf 2072749) (lf 138550679928886) (lf 2072749) (lf 2072749)) (node (lf 1794139) (lf 9371909859828724056118) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 1044959918455324698) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811120682653817520134) (lf 837765192095219717) (lf 6051252716781923729434) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 138555109113976) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202833862875) (lf 9150593979034708475980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 1022431477776384068) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1044942873944719428) (lf 155653)) (node (lf 100617059360931) (lf 1008901980485435397) (lf 7305631313796454940698) (lf 100617059360931)) (node (lf 8486466157489704943750) (lf 6862972516317008347180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140202699612375) (lf 1144026463994675276) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1253509) (lf 3277113) (lf 7969714092754625363980) (lf 1253509)) (node (lf 26941189316623) (lf 963882479369502796) (lf 8117423164328507850784) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 7527082325669036064814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407143297191) (lf 1144031961552814166) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3424613) (lf 8117315068041846112270) (lf 11879587985)) (node (lf 12148056213) (lf 1135033558861054054) (lf 8191345257408394657840) (lf 12148056213)) (node (lf 48933972369429) (lf 8265069185507607035956) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 1044959917650018318) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 8191147083631627206676) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 117660227125306) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357895706) (lf 9371954895824997842998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 1022418281220735008) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1138823) (lf 3227927) (lf 1022439175968505948) (lf 1138823)) (node (lf 7046766629) (lf 981883680853491717) (lf 8117360110635189665818) (lf 7046766629)) (node (lf 14027399365) (lf 9371756731943835041836) (lf 14027399365) (lf 14027399365)) (node (lf 6510338081) (lf 8265123242996786741326) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403045515) (lf 3293509) (lf 7305703363693911605260) (lf 10403045515)) (node (lf 131404458745999) (lf 117653516222469) (lf 8191327234213792120864) (lf 131404458745999)) (node (lf 122609573945487) (lf 7896044228741662457902) (lf 122609573945487) (lf 122609573945487)) (node (lf 136355080093896) (lf 1035951066443448416) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013756563) (lf 3539307) (lf 8191345238716696985614) (lf 12013756563)) (node (lf 105015642841239) (lf 119858310889516) (lf 7674737355146901635140) (lf 105015642841239)) (node (lf 47834326425623) (lf 981883681524891700) (lf 47834326425623) (lf 47834326425623)) (node (lf 893009) (lf 1022421578950361108) (lf 893009) (lf 893009))) (node (node (lf 6241394715) (lf 14630838362) (lf 8560181044298291658772) (lf 6241394715)) (node (lf 1564857) (lf 138552156323916) (lf 1564857) (lf 1564857)) (node (lf 53332555817037) (lf 927843784531230778) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641107641) (lf 1022431475628900388) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3260709) (lf 6789068428839538032652) (lf 1220741)) (node (lf 3959791659) (lf 963870384741597238) (lf 8117504225823265783834) (lf 3959791659)) (node (lf 13893197963) (lf 9371783753541599313964) (lf 13893197963) (lf 13893197963)) (node (lf 123710025113761) (lf 1008923970718318676) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891447050372) (lf 3490127) (lf 8560226075896518934540) (lf 918828891447050372)) (node (lf 11879702673) (lf 1008923970718318597) (lf 8117504231320823922724) (lf 11879702673)) (node (lf 5436465225) (lf 8265123225404600696878) (lf 5436465225) (lf 5436465225)) (node (lf 1941731) (lf 1022398488668962828) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 7969687075554907602964) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 126455514972206) (lf 8117540284307098763344) (lf 16711622839)) (node (lf 972895731106496662) (lf 8043618185729653817398) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 111830139851395718072385586) (lf 1022413882503069718) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 783720902088310828) (lf 6789122477532624715798) (lf 123156108083344)) (node (lf 13624729795) (lf 16643981396) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 8486511182484352008250) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 855780692867924016) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598023) (lf 3522863) (lf 6493947545257412608012) (lf 598023)) (node (lf 11068532859376786292748) (lf 963872583764852794) (lf 7674593220167616217120) (lf 11068532859376786292748)) (node (lf 121510062301387) (lf 1116987273641623596) (lf 121510062301387) (lf 121510062301387)) (node (lf 1892579) (lf 136347495727188) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3293529) (lf 5903651735997144842254) (lf 2214731791)) (node (lf 6863008549520194945170) (lf 1135030260460388448) (lf 8117396151526836600880) (lf 6863008549520194945170)) (node (lf 1008921229322158224) (lf 8486322028001467220020) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 892973) (lf 1044959917515800588) (lf 892973) (lf 892973))) (node (node (lf 2214797333) (lf 3244417) (lf 6789140490831622602772) (lf 2214797333)) (node (lf 12550758555) (lf 139650057355316) (lf 12550758555) (lf 12550758555)) (node (lf 123709622509721) (lf 9371873831031705026614) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566565) (lf 1022418280818081818) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414891845003001860) (lf 1008900883457245228) (lf 7674701301061115166742) (lf 88255274414891845003001860)) (node (lf 112163609419908) (lf 126458870415456) (lf 112163609419908) (lf 112163609419908)) (node (lf 69825498701911) (lf 8043744298613848326220) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849825) (lf 1022438074040942648) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 286727) (lf 3227913) (lf 1022439174492110918) (lf 286727)) (node (lf 6715398561535624495238) (lf 1035923578652311559) (lf 8191075029336124031002) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 8264925065921484406828) (lf 5973286983) (lf 5973286983)) (node (lf 1144037465621479638) (lf 963883575726997582) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1384593) (lf 3440955) (lf 6493992581253686394892) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1008918473160097797) (lf 7969876233336327274528) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 810743597149618222) (lf 52232238784527) (lf 52232238784527)) (node (lf 1071983720075411622) (lf 9372081014206750490710) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 3359079) (lf 7674674275065304383502) (lf 1204243)) (node (lf 34638441930775) (lf 1144050653250650117) (lf 7674728341350577111096) (lf 34638441930775)) (node (lf 48933972254741) (lf 981883680853753908) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735087) (lf 720657310883774484) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959644171) (lf 13691297868) (lf 8117396136133673811988) (lf 3959644171)) (node (lf 1432213954964668462) (lf 126456320278586) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 122610379350219) (lf 9150620988537844842550) (lf 122610379350219) (lf 122610379350219)) (node (lf 2039929) (lf 1022431475360464928) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3375389) (lf 5903597691702104670220) (lf 1335435)) (node (lf 11342766245) (lf 98962757812229) (lf 8117396139432208695322) (lf 11342766245)) (node (lf 15638077641) (lf 7896026213243641315372) (lf 15638077641) (lf 15638077641)) (node (lf 6510321745) (lf 9298140911126400680014) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624369291) (lf 3227975) (lf 8560081960708442816524) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 119855693643860) (lf 8560036937906308562980) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 9371783754641110941742) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117020816129196200) (lf 9372063005305799114848) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3556941843) (lf 3457393) (lf 6789077440436839301140) (lf 3556941843)) (node (lf 855785096552431766) (lf 138550008840236) (lf 8191291225207982391364) (lf 855785096552431766)) (node (lf 103367511432038939215151126) (lf 1008905279289163828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047094321) (lf 1022431474555158548) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214764557) (lf 1089636) (lf 8560226080294565445652) (lf 2214764557)) (node (lf 12819243169) (lf 119860592590926) (lf 12819243169) (lf 12819243169)) (node (lf 68725718605909) (lf 963872580610719802) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905573990584) (lf 1044959919126413348) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 122887) (lf 3227943) (lf 7969660049559096819724) (lf 122887)) (node (lf 11611234467) (lf 100064484425782) (lf 8191327230915257237530) (lf 11611234467)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 123709622460577) (lf 1135024762163740756) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9961448974183116652550) (lf 3375445) (lf 8560289126291302236172) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1035945571099918422) (lf 7674638259462424887334) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1144009971320258606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958115) (lf 1022407284762116108) (lf 1958115) (lf 1958115))) (node (node (lf 118209782161559) (lf 3416479) (lf 6125039689778361270292) (lf 118209782161559)) (node (lf 16711622837) (lf 100067638165556) (lf 8560289163674697580624) (lf 16711622837)) (node (lf 53332287348821) (lf 9297996782744185028662) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 1022425977131155478) (lf 2007219) (lf 2007219))) (node (node (lf 11476983971) (lf 837764092583575557) (lf 8191075027137100775446) (lf 11476983971)) (node (lf 55530505150531) (lf 123159664394326) (lf 55530505150531) (lf 55530505150531)) (node (lf 139103322218715) (lf 9372080998813587701818) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 1022431476434206768) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 598021) (lf 3309873) (lf 7674539165976971395084) (lf 598021)) (node (lf 11611234445) (lf 1008908580038639674) (lf 7231916398394055458848) (lf 11611234445)) (node (lf 130306155323589) (lf 8486466138791496826924) (lf 130306155323589) (lf 130306155323589)) (node (lf 107598678076773038304280644) (lf 1144040757645852756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3440987) (lf 7674539167076483022862) (lf 3288473613)) (node (lf 31339638464533) (lf 126452763508836) (lf 8191210149419573297200) (lf 31339638464533)) (node (lf 6107603027) (lf 7600896326860307644468) (lf 6107603027) (lf 6107603027)) (node (lf 8389501005) (lf 1022407284896333838) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972959257) (lf 11543085061) (lf 8191093040436098662420) (lf 5972959257)) (node (lf 1532077) (lf 12214501430) (lf 1532077) (lf 1532077)) (node (lf 136904298930329) (lf 100062269702198) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564533) (lf 936833391532834842) (lf 7852564533) (lf 7852564533))) (node (node (lf 810742502000967812) (lf 1116987273641295877) (lf 8191246163922941165590) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 15435874404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825364451407) (lf 8265123241897275113548) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024121) (lf 1022425979815510078) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 1130524466708447312) (lf 286739)) (node (lf 8486322024707295297670) (lf 819754097153851444) (lf 8191093043734633545754) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 6715425585324827770924) (lf 7047028805) (lf 7047028805)) (node (lf 1843297) (lf 1135020364117213262) (lf 1843297) (lf 1843297))) (node (node (lf 1646761) (lf 3162431) (lf 6494001588452941152268) (lf 1646761)) (node (lf 97318524477583) (lf 1035940073407561804) (lf 7969885240535582031904) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 819750795330633774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 57731273498665) (lf 1035947767908565082) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5570224147) (lf 3506535) (lf 8191237152325639897102) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 1144052852877934716) (lf 7674728344649111994430) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 1135006070466052148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 747678910258659348) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 688133) (lf 7969849205141493235732) (lf 102264984453258)) (node (lf 12819292335) (lf 113263388508236) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 7600977394952135344186) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131097) (lf 1022439171941974048) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1597603) (lf 3178785) (lf 7674485122781442850828) (lf 1597603)) (node (lf 11879653541) (lf 1116991672560844852) (lf 8191210137324945391642) (lf 11879653541)) (node (lf 6107537483) (lf 9150404810258172526636) (lf 6107537483) (lf 6107537483)) (node (lf 53332287299617) (lf 1117005965339426894) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3020038157) (lf 3375437) (lf 8117423153333391573004) (lf 3020038157)) (node (lf 3288719405) (lf 8926298196) (lf 8560081973902582349860) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 927837186387722286) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 892971) (lf 1135043453861691492) (lf 892971) (lf 892971))) (node (node (lf 810731505810817156) (lf 3391859) (lf 8191029990041315360788) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 102266258800686) (lf 8560280149878373056580) (lf 11511025036863824265240)) (node (lf 119311441748119) (lf 1144013269855141940) (lf 119311441748119) (lf 119311441748119)) (node (lf 958563) (lf 999880487781253140) (lf 958563) (lf 958563))) (node (node (lf 1279072873855795220) (lf 16643981317) (lf 8191345242015231868948) (lf 1279072873855795220)) (node (lf 12416589985) (lf 136353267253326) (lf 12416589985) (lf 12416589985)) (node (lf 8389369947) (lf 1116994970223018042) (lf 8389369947) (lf 8389369947)) (node (lf 1040507) (lf 1022424878693253158) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3391789) (lf 5903633720499123699724) (lf 1171591)) (node (lf 11745452171) (lf 1135007169977434117) (lf 6493992592248802672672) (lf 11745452171)) (node (lf 51132727140365) (lf 9371864818334892130348) (lf 51132727140365) (lf 51132727140365)) (node (lf 1013431976714698912) (lf 1035947767908483156) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 113811198697611) (lf 3539285) (lf 7010429358823966933006) (lf 113811198697611)) (node (lf 3959873587) (lf 119855827943514) (lf 8560118003799113007142) (lf 3959873587)) (node (lf 123709085573321) (lf 6863008549512073887796) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859755) (lf 1022421578413490188) (lf 1859755) (lf 1859755))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7231844334202947633172) (lf 7896026202252887867526)) (node (lf 1531963) (lf 12080283700) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8265060179407863906358) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 1022439171270885398) (lf 1859795) (lf 1859795))) (node (node (lf 1351717) (lf 918828891043889196) (lf 7674593214670058078230) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 139652339056726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553499295962) (lf 963882476215369804) (lf 138553499295962) (lf 138553499295962)) (node (lf 115457101795695841518534718) (lf 1022438073504071728) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598041) (lf 3506485) (lf 8559982881516640485388) (lf 598041)) (node (lf 15906250925) (lf 1116994971095728186) (lf 8191147090228696973344) (lf 15906250925)) (node (lf 130306155323533) (lf 9371927868729675431980) (lf 130306155323533) (lf 130306155323533)) (node (lf 1892455) (lf 8265123247394833252438) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3162463) (lf 7305631307199385174030) (lf 5436219409)) (node (lf 93091568007182266614972436) (lf 136348502524004) (lf 8560172052492199690288) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 8264979113515059462196) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1022424877082640398) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393367) (lf 11677319173) (lf 7674593213570546450452) (lf 12416393367)) (node (lf 16980074669) (lf 12214632502) (lf 16980074669) (lf 16980074669)) (node (lf 1117012018962432152) (lf 8265105215404137693238) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549813) (lf 1022438072027676698) (lf 16980549813) (lf 16980549813))) (node (node (lf 56628540203047) (lf 1144008872278605868) (lf 8191327228716233981974) (lf 56628540203047)) (node (lf 127008023060679) (lf 136354877866086) (lf 127008023060679) (lf 127008023060679)) (node (lf 12913288357932668993614) (lf 9298140910026889052236) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1729451534465302624) (lf 1022438074443595838) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 990910671921840216) (lf 1138821)) (node (lf 3825541159) (lf 918833288956182580) (lf 8117315074638915878938) (lf 3825541159)) (node (lf 13490512069) (lf 7896017206044386557996) (lf 13490512069) (lf 13490512069)) (node (lf 6510338137) (lf 963883576666538062) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3178821) (lf 8560036924712169029644) (lf 9597722763)) (node (lf 96218744414351) (lf 113258623828046) (lf 8117504229121800667168) (lf 96218744414351)) (node (lf 122609573945543) (lf 9297978763947629002798) (lf 122609573945543) (lf 122609573945543)) (node (lf 7047258153) (lf 9371981937213971415130) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161191059) (lf 3391851) (lf 8117459183229922230286) (lf 14161191059)) (node (lf 105015777091751) (lf 102266124582956) (lf 8191291221909447508030) (lf 105015777091751)) (node (lf 1761367) (lf 963869283015376948) (lf 1761367) (lf 1761367)) (node (lf 1144045712428351662) (lf 1130500273425743892) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983751221386) (lf 14362386518) (lf 8191237155624174780436) (lf 981886983751221386)) (node (lf 140200551866551) (lf 123158993305676) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224362949183415074970) (lf 918836585276473402) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 66527500640313) (lf 1022418281489170468) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 172037) (lf 3293473) (lf 5903624713299868942348) (lf 172037)) (node (lf 15637815465) (lf 1144013270325116980) (lf 7674737332057157451802) (lf 15637815465)) (node (lf 14698520779) (lf 837764094328520748) (lf 14698520779) (lf 14698520779)) (node (lf 123710025212113) (lf 9371981930616901648462) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835723) (lf 3359055) (lf 8117459182130410602508) (lf 112711552835723)) (node (lf 97318524526761) (lf 138547391594580) (lf 8117423166527531106340) (lf 97318524526761)) (node (lf 8781650092016033906830) (lf 1008901980485746734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811051) (lf 9372063008604333998182) (lf 811051) (lf 811051))) (node (node (lf 98966248267908) (lf 3539315) (lf 6493947549655459119124) (lf 98966248267908)) (node (lf 12416639157) (lf 117659421818926) (lf 8560226107782356140102) (lf 12416639157)) (node (lf 122609976631447) (lf 7527109351664846848054) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 1022401787874983958) (lf 974931) (lf 974931))) (node (node (lf 6509830161) (lf 16912523388) (lf 7305604289999667413014) (lf 6509830161)) (node (lf 5570617411) (lf 14630469716) (lf 5570617411) (lf 5570617411)) (node (lf 68725987057741) (lf 9371909862027747311674) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089211) (lf 1022438072832983078) (lf 2089211) (lf 2089211)))) (node (node (node (lf 57349) (lf 3522861) (lf 8559964867118130970636) (lf 57349)) (node (lf 1417261) (lf 918836587491065914) (lf 7969732118148251156512) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 963864884029325356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 827491) (lf 123152013983828) (lf 827491) (lf 827491))) (node (node (lf 927837190414786694) (lf 3490135) (lf 8559955861018387841038) (lf 927837190414786694)) (node (lf 12282388643) (lf 123152013983749) (lf 8560172046994641551398) (lf 12282388643)) (node (lf 1008921229322191048) (lf 7896026217641687826484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941613) (lf 1022435872064864268) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3441023) (lf 8117288049742616723476) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 12080414772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 103972048137830297584074776) (lf 927841584434233398) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 1022407285701640218) (lf 2007157) (lf 2007157))) (node (node (lf 55528357437477) (lf 963864887183458348) (lf 8191147084731138834454) (lf 55528357437477)) (node (lf 918844288368394372) (lf 136354072559706) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690034775) (lf 1035940071327039564) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204511576254) (lf 1022424879901212728) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1253511) (lf 3473719) (lf 6789122472035066576908) (lf 1253511)) (node (lf 8707655931444491223180) (lf 927853682350473292) (lf 8117396142730743578656) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9371981911925203976236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214782563297027211302) (lf 9371954913417183887446) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940559) (lf 3342687) (lf 8560009904213916385294) (lf 14026940559)) (node (lf 12416622757) (lf 139646903238756) (lf 8191291214212866113584) (lf 12416622757)) (node (lf 14698569875) (lf 7896125296833490157620) (lf 14698569875) (lf 14698569875)) (node (lf 909415) (lf 936826796073680910) (lf 909415) (lf 909415))) (node (node (lf 14563877013) (lf 12080685108) (lf 7231916391796985692180) (lf 14563877013)) (node (lf 16980025517) (lf 139650191573046) (lf 16980025517) (lf 16980025517)) (node (lf 52233044189211) (lf 8265123229802647207990) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 1022407286104293408) (lf 8121147479) (lf 8121147479))) (node (node (lf 88859811120685952419553286) (lf 837765197128482862) (lf 6125039693076896153626) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 139654620758136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025162959) (lf 9298167931624653324364) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326211) (lf 1022435875822960708) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 1022431477910601798) (lf 286725)) (node (lf 127005338427555) (lf 1008901982968873006) (lf 7674566195271317061658) (lf 127005338427555)) (node (lf 1646665) (lf 7527055302971760164908) (lf 1646665) (lf 1646665)) (node (lf 140202699612367) (lf 9150621000632472748108) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1384581) (lf 3309881) (lf 8117288045344570212364) (lf 1384581)) (node (lf 34637904994319) (lf 963882479503720524) (lf 8560145022098342395936) (lf 34637904994319)) (node (lf 1695823) (lf 810743596075876398) (lf 1695823) (lf 1695823)) (node (lf 1071984270166999238) (lf 9150621006130030886998) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14027071633) (lf 3457381) (lf 7674638246268285353998) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1135033558995271782) (lf 8560280138883256778800) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 927840485996347444) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927759) (lf 675621314609987604) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 12483338298) (lf 8560081965106489327636) (lf 1269787)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584816600607743361050) (lf 1035927976699265078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798679) (lf 1022421579755667488) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204359) (lf 3277079) (lf 1044959922884509788) (lf 1204359)) (node (lf 3825606697) (lf 981883683739484212) (lf 8191147086930162090010) (lf 3825606697)) (node (lf 14564270277) (lf 6863008545114027376684) (lf 14564270277) (lf 14564270277)) (node (lf 53332555800657) (lf 981897975176052814) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476787339) (lf 3342661) (lf 7674638245168773726220) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 117656670355540) (lf 8191345248612301635616) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 8043618181331607306286) (lf 131405666967695) (lf 131405666967695)) (node (lf 136355080093864) (lf 1144037459110953056) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14161240211) (lf 3285391) (lf 8560289127390813863950) (lf 14161240211)) (node (lf 855785096552530086) (lf 123156845821996) (lf 8191246189211708604484) (lf 855785096552530086)) (node (lf 52232641372183) (lf 8486484157588052852788) (lf 52232641372183) (lf 52232641372183)) (node (lf 892977) (lf 1022424877485293588) (lf 892977) (lf 892977))) (node (node (lf 1812111373) (lf 15033475168) (lf 7969930269934786052116) (lf 1812111373)) (node (lf 1564849) (lf 139651667968076) (lf 1564849) (lf 1564849)) (node (lf 68725987057755) (lf 9150512904345811009594) (lf 68725987057755) (lf 68725987057755)) (node (lf 136904835801273) (lf 1022435873675477028) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1351813) (lf 3309861) (lf 7010429357724455305228) (lf 1351813)) (node (lf 3959808043) (lf 981884783251111990) (lf 8191291202118238208026) (lf 3959808043)) (node (lf 14698504387) (lf 7600977387255553949740) (lf 14698504387) (lf 14698504387)) (node (lf 123709890961617) (lf 117654455763028) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 918828891648401540) (lf 3178833) (lf 8117540246923703418892) (lf 918828891648401540)) (node (lf 11879686313) (lf 1008923973335646294) (lf 8560226089090658467876) (lf 11879686313)) (node (lf 6510223439) (lf 9150566940944269787182) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 1022399588180606988) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044238889312262) (lf 3219847) (lf 8117261028144852451348) (lf 10256777044238889312262)) (node (lf 136901614297257) (lf 136351119769646) (lf 8191327260602071187536) (lf 136901614297257)) (node (lf 999917878962077846) (lf 8264979114614571089974) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056437) (lf 1022418280549646358) (lf 2056437) (lf 2056437))) (node (node (lf 2617548835) (lf 810742494416699397) (lf 7305631311597431685142) (lf 2617548835)) (node (lf 14161600707) (lf 16912449620) (lf 14161600707) (lf 14161600707)) (node (lf 8389369941) (lf 9371954898024021098554) (lf 8389369941) (lf 8389369941)) (node (lf 16980549869) (lf 1022424879364341808) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 139269) (lf 3211569) (lf 6789095450437302304780) (lf 139269)) (node (lf 11068532857727317475340) (lf 981886979388424197) (lf 8117315077937450762272) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 1144008871808499756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859779) (lf 138546787418196) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3342681) (lf 6125012664882062114830) (lf 3288473615)) (node (lf 1482805) (lf 1144037459110920197) (lf 8191183127821809025072) (lf 1482805)) (node (lf 1008921229187940496) (lf 9297978767246163886132) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389501029) (lf 1022398488803180558) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410069) (lf 3309953) (lf 7231862348601457147924) (lf 3825410069)) (node (lf 105015911276699) (lf 102266795671606) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 963870381587464246) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566549) (lf 1022421579353014298) (lf 8389566549) (lf 8389566549))) (node (node (lf 6641602578041397330052) (lf 94564711235589) (lf 8191237156723686408214) (lf 6641602578041397330052)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 69825498701903) (lf 963882477154910284) (lf 69825498701903) (lf 69825498701903)) (node (lf 1040505) (lf 1022439173552586808) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 1044959921408114758) (lf 155659)) (node (lf 8486285992611741450374) (lf 1116988374025961518) (lf 8560009910810986151962) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 8486285994806401679404) (lf 7047028807) (lf 7047028807)) (node (lf 1144037465621479630) (lf 981897974504915022) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1646737) (lf 3473723) (lf 7674584201973245181964) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 1008918475643289676) (lf 8117450185926272122912) (lf 91277957880799342247591950)) (node (lf 52232104534031) (lf 9371756733043346669614) (lf 52232104534031) (lf 52232104534031)) (node (lf 1908841) (lf 9150593986731289870426) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3408231) (lf 8117423154432903200782) (lf 1543675923)) (node (lf 31339772698647) (lf 1144050653720461432) (lf 7969930289725995352120) (lf 31339772698647)) (node (lf 51132995510293) (lf 1008905279020630068) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449731119) (lf 1022405086275698708) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107389979) (lf 13691314252) (lf 8560117993903508357140) (lf 6107389979)) (node (lf 12819325111) (lf 136351925076026) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 9371981917422762115126) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147481) (lf 1022435873407041568) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1597579) (lf 3440925) (lf 6124958620587021942796) (lf 1597579)) (node (lf 11879653543) (lf 98964972798004) (lf 8191183115727181119514) (lf 11879653543)) (node (lf 15638143177) (lf 8043600165833586163756) (lf 15638143177) (lf 15638143177)) (node (lf 53332555735073) (lf 9371927887421373104206) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7674674273965792755724) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 123154228576340) (lf 6789194542823244169252) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 918829987132964910) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355079848104) (lf 9372081019704308629600) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 3556974613) (lf 3482023) (lf 7305586274501646270484) (lf 3556974613)) (node (lf 855784546461073558) (lf 139649520484396) (lf 8560226106682844512324) (lf 855784546461073558)) (node (lf 103367511405016791359471638) (lf 8486511179185817124916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 663601) (lf 1022435872601735188) (lf 663601) (lf 663601))) (node (node (lf 6241394709) (lf 15435874309) (lf 8117540251321749930004) (lf 6241394709)) (node (lf 1515697) (lf 123159127523406) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 981886979388637242) (lf 6241869909) (lf 6241869909)) (node (lf 1121530463204868280) (lf 1022413883576811558) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 188423) (lf 3260711) (lf 8117234002149041668108) (lf 188423)) (node (lf 11611234443) (lf 100062269456391) (lf 8560262112390119358490) (lf 11611234443)) (node (lf 44535388921869) (lf 8486421102795223040044) (lf 44535388921869) (lf 44535388921869)) (node (lf 1013431976714764496) (lf 1144031961552699476) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961593089371192508422) (lf 3424597) (lf 5903624714399380570126) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 1135024762163740677) (lf 8117360117232259432486) (lf 3691421747)) (node (lf 114912858317001) (lf 9371981913024715604014) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958091) (lf 1022408384273760268) (lf 1958091) (lf 1958091))) (node (node (lf 118209782145171) (lf 3441021) (lf 6493974571253223391252) (lf 118209782145171)) (node (lf 16711622825) (lf 102266661453876) (lf 8191345279398627213400) (lf 16711622825)) (node (lf 66526426882133) (lf 9371783759039157452854) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 1022431474689376278) (lf 2056419) (lf 2056419))) (node (node (lf 12013854883) (lf 837764097616855084) (lf 8560009908611962896406) (lf 12013854883)) (node (lf 55531042021443) (lf 14362116182) (lf 55531042021443) (lf 55531042021443)) (node (lf 139103053766861) (lf 8265069198701746569292) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 936845487771353136) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3375413) (lf 7969687071156861091852) (lf 204817)) (node (lf 11879686309) (lf 102261292744709) (lf 7305703374689027883040) (lf 11879686309)) (node (lf 114912724033677) (lf 9150548925446248644652) (lf 114912724033677) (lf 114912724033677)) (node (lf 107598678076773038304280612) (lf 1135043453861691476) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3473755) (lf 8117261024846317568014) (lf 5435957261)) (node (lf 64324987297813) (lf 126452897726564) (lf 7305793455477668479024) (lf 64324987297813)) (node (lf 5704933443) (lf 837768492375031860) (lf 5704933443) (lf 5704933443)) (node (lf 8389500973) (lf 1022408384407977998) (lf 8389500973) (lf 8389500973))) (node (node (lf 5973155865) (lf 11543814188) (lf 8560027921910960783380) (lf 5973155865)) (node (lf 2072763) (lf 117659958689846) (lf 2072763) (lf 2072763)) (node (lf 1117015867454570696) (lf 1035927976699134006) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852433461) (lf 1022431474957811738) (lf 7852433461) (lf 7852433461))) (node (node (lf 810742502202318980) (lf 1116987274514333740) (lf 8117504223624242528278) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 16643981412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69825364418639) (lf 981896875664425036) (lf 69825364418639) (lf 69825364418639)) (node (lf 8389599329) (lf 1022431477373730878) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 1022439175163199568) (lf 548883)) (node (lf 1384489) (lf 837768490630152197) (lf 8560027925209495666714) (lf 1384489)) (node (lf 5973352521) (lf 6862999537914772619308) (lf 5973352521) (lf 5973352521)) (node (lf 53332690051153) (lf 1144027563506171982) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7379454317793767374980) (lf 3309887) (lf 7010510422517748121612) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 1117004866700378188) (lf 8117459193125526880288) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 8043600166933097791534) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121032807) (lf 1117012562409193562) (lf 8121032807) (lf 8121032807))) (node (node (lf 10134659219) (lf 3539303) (lf 8560172033800502018062) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 8117450202418946539582) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 1144013269855010868) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718415) (lf 792714904921833492) (lf 17114718415) (lf 17114718415))) (node (node (lf 119857170497674) (lf 1089620) (lf 8117423157731438084116) (lf 119857170497674)) (node (lf 17114325175) (lf 13690896460) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 918836584202731578) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121032793) (lf 1044959918857977888) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 8117206980551277395980) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1135006070465789957) (lf 7674728324857902694426) (lf 12416524453)) (node (lf 6107553867) (lf 9371765739143089799212) (lf 6107553867) (lf 6107553867)) (node (lf 6510288929) (lf 1144027563506303054) (lf 6510288929) (lf 6510288929))) (node (node (lf 5167521805) (lf 3440973) (lf 7674728317161321299980) (lf 5167521805)) (node (lf 3288719401) (lf 126452763508820) (lf 8117396144929766834212) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 8486430111093989425198) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909387) (lf 1144050653250650212) (lf 909387) (lf 909387))) (node (node (lf 83572884127876) (lf 3424627) (lf 8559964871516177481748) (lf 83572884127876)) (node (lf 94300641405253634983526424) (lf 112161863598126) (lf 7969930297422576746566) (lf 94300641405253634983526424)) (node (lf 122610110881991) (lf 9371981916323250487348) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 1022439171136667668) (lf 958547) (lf 958547))) (node (node (lf 1279072873453092876) (lf 16644087928) (lf 8560280123490093989908) (lf 1279072873453092876)) (node (lf 104465954111648) (lf 138552290541646) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555767885) (lf 1144016568389894202) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007707) (lf 1022425978204897318) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3440941) (lf 6493929530858903093260) (lf 1237127)) (node (lf 12550758563) (lf 1135007170581987382) (lf 6789140497428692369440) (lf 12550758563)) (node (lf 51132458639373) (lf 8265069181109560524844) (lf 51132458639373) (lf 51132458639373)) (node (lf 1013431976446263456) (lf 1117012562409111636) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 783705509597364358) (lf 3359063) (lf 7305577264003856629774) (lf 783705509597364358)) (node (lf 12282405043) (lf 1035947769988956250) (lf 7674701309857208188966) (lf 12282405043)) (node (lf 123709085573265) (lf 7527091336166825705524) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056395) (lf 1022424876948422668) (lf 2056395) (lf 2056395))) (node (node (lf 963870386017198214) (lf 3359103) (lf 7305631310497920057364) (lf 963870386017198214)) (node (lf 11585104751532957909034) (lf 117659824472116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426865737) (lf 918834386253217846) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 1130525562327777302) (lf 1859763) (lf 1859763))) (node (node (lf 29140078338083) (lf 94563637493765) (lf 8191102048734865047574) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138553297944780) (lf 981896874993287244) (lf 138553297944780) (lf 138553297944780)) (node (lf 140203773386943) (lf 1130524464560963632) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598057) (lf 3522869) (lf 6051252709085342334988) (lf 598057)) (node (lf 11611185293) (lf 1135009369605242938) (lf 8560081971703559094304) (lf 11611185293)) (node (lf 121509793800333) (lf 8486511174787770613804) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731273252903) (lf 9298140915524447191126) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731956877) (lf 3244383) (lf 7674566188674247294990) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 138546787418117) (lf 7674737344151785357360) (lf 11363716796102272647188)) (node (lf 14430134467) (lf 837768493448773684) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1022425976594284558) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 11678031918) (lf 8117315071340380995604) (lf 14563877015)) (node (lf 1482925) (lf 126456051843126) (lf 1482925) (lf 1482925)) (node (lf 9150593986187843141784) (lf 8486466144289054965814) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 138555110105268) (lf 1130524463084568602) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 88858040197222780681601030) (lf 810743599364210734) (lf 8560280124589605617686) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 138553901154406) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025195735) (lf 9371927886321861476428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 1044959920871243838) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1022438076188426328) (lf 1204357)) (node (lf 7046766631) (lf 98961684070405) (lf 8191102050933888303130) (lf 7046766631)) (node (lf 14027399367) (lf 8043591158634331406380) (lf 14027399367) (lf 14027399367)) (node (lf 53332690018337) (lf 8486466157483194499150) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10403029131) (lf 3195205) (lf 6789194529629104635916) (lf 10403029131)) (node (lf 105015105904783) (lf 981897977390645326) (lf 8191291205416773091360) (lf 105015105904783)) (node (lf 131405666967751) (lf 9371765740242601426990) (lf 131405666967751) (lf 131405666967751)) (node (lf 108807751456828358694338600) (lf 9298276025712291807322) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403111059) (lf 3441003) (lf 8117504219226196017166) (lf 10403111059)) (node (lf 105015777091735) (lf 112161729380396) (lf 8560226103384309628990) (lf 105015777091735)) (node (lf 52232775721031) (lf 9150548929844295155764) (lf 52232775721031) (lf 52232775721031)) (node (lf 909361) (lf 828743701940862996) (lf 909361) (lf 909361))) (node (node (lf 981886983751221386) (lf 14362001415) (lf 8560172037099036901396) (lf 981886983751221386)) (node (lf 140200551866543) (lf 13691027532) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956382669815962) (lf 9371864826031473524794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643491687329514818043960) (lf 1022421580024102948) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3178789) (lf 6051198665889813790732) (lf 303109)) (node (lf 15637881001) (lf 837769595174993974) (lf 8117459189826991996954) (lf 15637881001)) (node (lf 13758980235) (lf 7896044227642150830124) (lf 13758980235) (lf 13758980235)) (node (lf 123710025212065) (lf 9298276019115222040654) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774698310208405636) (lf 3408207) (lf 8560181039900245147660) (lf 774698310208405636)) (node (lf 11879702701) (lf 139646903238740) (lf 7674728330355460833316) (lf 11879702701)) (node (lf 1712209) (lf 95664223191086) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 9372081023002843512934) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 3252619) (lf 6789095454835348815892) (lf 1237015)) (node (lf 136901614297269) (lf 119858445107246) (lf 8191327255104513048646) (lf 136901614297269)) (node (lf 122609976533143) (lf 7600896327959819272246) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 1022405086409916438) (lf 811091) (lf 811091))) (node (node (lf 1297089471455625232) (lf 16912539772) (lf 8117261029244364079126) (lf 1297089471455625232)) (node (lf 13356277955) (lf 15033172052) (lf 13356277955) (lf 13356277955)) (node (lf 6510321741) (lf 981886980059775034) (lf 6510321741) (lf 6510321741)) (node (lf 2056411) (lf 1022439172344627238) (lf 2056411) (lf 2056411)))) (node (node (node (lf 139271) (lf 3408175) (lf 5903651734897633214476) (lf 139271)) (node (lf 24741897609229) (lf 927843786745823290) (lf 8117306070738196004896) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 981879282807242796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 843875) (lf 1135030259721961556) (lf 843875) (lf 843875))) (node (node (lf 927837190347636870) (lf 3178841) (lf 7305586271203111387150) (lf 927837190347636870)) (node (lf 12282388627) (lf 123154228609120) (lf 7674737338654227218470) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 8043600170231632674868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893029) (lf 1022438071088152588) (lf 893029) (lf 893029))) (node (node (lf 2214797335) (lf 3473791) (lf 8191075026037589147668) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 126455917625396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297449857048) (lf 8043708257722201391158) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131109) (lf 1022408385213284378) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894341157) (lf 981879282806915077) (lf 8560081966206000955414) (lf 55528894341157)) (node (lf 918844288368394372) (lf 138553095848026) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690034767) (lf 1117004865827668044) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148555359906676926) (lf 1022425979412856888) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384583) (lf 3178809) (lf 7010483400919983849484) (lf 1384583)) (node (lf 1433647) (lf 927853682484691020) (lf 8560118000500578123808) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9372062976718496792620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777095) (lf 1035945568885309526) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 3514795) (lf 7674584203072756809742) (lf 10805715085)) (node (lf 12416622741) (lf 139647037456484) (lf 8560226095687728234544) (lf 12416622741)) (node (lf 981902380672499858) (lf 8043699249423435006004) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1040495) (lf 1022435872199081998) (lf 1040495) (lf 1040495))) (node (node (lf 12416458905) (lf 12080701492) (lf 7305703368091958116372) (lf 12416458905)) (node (lf 138550948823212) (lf 112162668904506) (lf 138550948823212) (lf 138550948823212)) (node (lf 52232909840411) (lf 8486484158687564480566) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147447) (lf 1022408385615937568) (lf 8121147447) (lf 8121147447))) (node (node (lf 100617059377319) (lf 918829990421299246) (lf 6493974574551758274586) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 139654889193596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202833862871) (lf 9371954907919625748556) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 1022438074846249028) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 1022435875957178438) (lf 548869)) (node (lf 127005875298467) (lf 95666437914670) (lf 7969714100451206758426) (lf 127005875298467)) (node (lf 4899528773) (lf 783720898799976492) (lf 4899528773) (lf 4899528773)) (node (lf 140202699579599) (lf 9298276018015710412876) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1646725) (lf 3359035) (lf 8191075021639542636556) (lf 1646725)) (node (lf 25841409253391) (lf 981896874993221637) (lf 7305793446681575456800) (lf 25841409253391)) (node (lf 52232238784583) (lf 8043591159733843034158) (lf 52232238784583) (lf 52232238784583)) (node (lf 1071984270166999206) (lf 9298194958719975735382) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14027202705) (lf 3506533) (lf 8117360104038119899150) (lf 14027202705)) (node (lf 1499191) (lf 1135043453861691397) (lf 8560289146082511536176) (lf 1499191)) (node (lf 51133264076869) (lf 9371873829932193398836) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927727) (lf 1022399588717477908) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959644179) (lf 12483354682) (lf 7674674278363839266836) (lf 3959644179)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825607806998102042) (lf 1116992771199893558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 1022424878290599968) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3293463) (lf 1044959923018727518) (lf 1597575)) (node (lf 7046832169) (lf 1008905279020367877) (lf 8560081968405024210970) (lf 7046832169)) (node (lf 15638012101) (lf 7527091331768779194412) (lf 15638012101) (lf 15638012101)) (node (lf 6510321753) (lf 8486484171881704013902) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 3162439) (lf 8117360102938608271372) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 117656804573268) (lf 8560280130087163756576) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 8264979110216524578862) (lf 113813078204559) (lf 113813078204559)) (node (lf 128108541313192) (lf 9150621011627589025888) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 5903633724897170210836) (lf 7748434236364146507923)) (node (lf 855785096552530070) (lf 11543543852) (lf 8560181070686570725444) (lf 855785096552530070)) (node (lf 103367511432038939215151174) (lf 9150566944242804670516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 860241) (lf 1022425976996937748) (lf 860241) (lf 860241))) (node (node (lf 6241345557) (lf 15033491552) (lf 8117504222524730900500) (lf 6241345557)) (node (lf 1564833) (lf 13825114190) (lf 1564833) (lf 1564833)) (node (lf 6510321755) (lf 9298086856935755857978) (lf 6510321755) (lf 6510321755)) (node (lf 136905574121688) (lf 1022438072698765348) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1613957) (lf 3162407) (lf 7231790286609372577804) (lf 1613957)) (node (lf 3959775243) (lf 1008906378532012037) (lf 8560226083593100328986) (lf 3959775243)) (node (lf 14698504331) (lf 918828887621337132) (lf 14698504331) (lf 14698504331)) (node (lf 123709890961569) (lf 1035945568885194836) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1171471) (lf 3244369) (lf 8191345237617185357836) (lf 1171471)) (node (lf 11879686289) (lf 117656804687958) (lf 8560280132286187012132) (lf 11879686289)) (node (lf 5436465169) (lf 9371927869829187059758) (lf 5436465169) (lf 5436465169)) (node (lf 1941707) (lf 1022401787203895308) (lf 1941707) (lf 1941707))) (node (node (lf 100615582834835) (lf 3375485) (lf 8191048004439824875540) (lf 100615582834835)) (node (lf 136901614297241) (lf 138550143057966) (lf 8191345275000580702288) (lf 136901614297241)) (node (lf 999917328870719638) (lf 837769592960401462) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007267) (lf 1022421579084578838) (lf 2007267) (lf 2007267))) (node (node (lf 11208532131) (lf 810742499852582956) (lf 7969714098252183502870) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 17046683732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389369933) (lf 1144016568390025274) (lf 8389369933) (lf 8389369933)) (node (lf 16980549853) (lf 1022425978875985968) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 204805) (lf 3244337) (lf 7010456379322219577356) (lf 204805)) (node (lf 11879686315) (lf 981886982274367546) (lf 8560036935707285307424) (lf 11879686315)) (node (lf 121509793849485) (lf 8043744281021662281772) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859747) (lf 139646433263700) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3359067) (lf 6493947546356924235790) (lf 5435957263)) (node (lf 31339638579237) (lf 1144037459580928096) (lf 8560118009296671146032) (lf 31339638579237)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 1022399588314824718) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893717) (lf 1105925) (lf 7969732111551181389844) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 112162400469046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043033) (lf 981884780365381686) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566517) (lf 1022424877887946778) (lf 8389566517) (lf 8389566517))) (node (node (lf 774711505958748292) (lf 94566926286892) (lf 8560172038198548529174) (lf 774711505958748292)) (node (lf 56630687948871) (lf 138553498501216) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 8486466156383682871372) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523817057) (lf 1044959920468590648) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 1022435876628267088) (lf 286731)) (node (lf 8486322021408760414342) (lf 1135002772535476270) (lf 6789140494130157486106) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 9150368781461153497132) (lf 5436416069) (lf 5436416069)) (node (lf 1144037465621446862) (lf 1008919572671791182) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1384601) (lf 3506491) (lf 8117306059743079727116) (lf 1384601)) (node (lf 97318524510351) (lf 112156897542149) (lf 8560172043696106668064) (lf 97318524510351)) (node (lf 52232104501263) (lf 6863008546213539004462) (lf 52232104501263) (lf 52232104501263)) (node (lf 7047274597) (lf 9298167939321234718810) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812127763) (lf 3424615) (lf 7305793436785970806798) (lf 1812127763)) (node (lf 34638307581975) (lf 1144050653250650119) (lf 8117504242315940200504) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 98962758074420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 1022407285298987028) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 13825515598) (lf 7231979442191768993812) (lf 120409073868947)) (node (lf 12819325103) (lf 138550948364346) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 9372062982216054931510) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147449) (lf 1022438072430329888) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1335443) (lf 3490077) (lf 6493893502061884063756) (lf 1335443)) (node (lf 12416524455) (lf 1035926879268028468) (lf 7674701303260138422298) (lf 12416524455)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 6510321697) (lf 9150593980134220103758) (lf 6510321697) (lf 6510321697))) (node (node (lf 1155085) (lf 3293511) (lf 8117396131735627300876) (lf 1155085)) (node (lf 8781505959233624260750) (lf 123154362794068) (lf 7674638258362913259556) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 918829988206706734) (lf 131406606491791) (lf 131406606491791)) (node (lf 893027) (lf 1117019159478976612) (lf 893027) (lf 893027))) (node (node (lf 5704458261) (lf 3539313) (lf 7969669061156398088212) (lf 5704458261)) (node (lf 1515577) (lf 98967723868206) (lf 8560262135479863541828) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 9371954894725486215220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577299093589848621104) (lf 990873288526495764) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 6241394701) (lf 15436128358) (lf 8191327227616722354196) (lf 6241394701)) (node (lf 1515681) (lf 13825245262) (lf 1515681) (lf 1515681)) (node (lf 68725718605901) (lf 1008908577555513402) (lf 68725718605901) (lf 68725718605901)) (node (lf 136904768684216) (lf 1022418281623388198) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 319495) (lf 3309863) (lf 8191020978444014092300) (lf 319495)) (node (lf 11745452195) (lf 1035927978779656246) (lf 8191345245313766752282) (lf 11745452195)) (node (lf 51132727140421) (lf 9150503889449974857772) (lf 51132727140421) (lf 51132727140421)) (node (lf 8302034753247350751392) (lf 1008926169741606996) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 6124985643284297842702) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 119853479051269) (lf 8560081975002093977638) (lf 3959857203)) (node (lf 123709085573325) (lf 9372062977818008420398) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958059) (lf 1022413881831981068) (lf 1958059) (lf 1958059))) (node (node (lf 819738705199775878) (lf 3473789) (lf 6789122476433113088020) (lf 819738705199775878)) (node (lf 16711622809) (lf 112162266251316) (lf 8560280160873489334360) (lf 16711622809)) (node (lf 48934106603545) (lf 918834385179476022) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056403) (lf 1022435872735952918) (lf 2056403) (lf 2056403))) (node (node (lf 12013887651) (lf 918828887084204037) (lf 8191093041535610290198) (lf 12013887651)) (node (lf 55530505183301) (lf 136353804124246) (lf 55530505183301) (lf 55530505183301)) (node (lf 139103322218701) (lf 9150512914241415659596) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523800639) (lf 1130517867491098672) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 335889) (lf 3424565) (lf 8117261023746805940236) (lf 335889)) (node (lf 97318390243469) (lf 102263507681338) (lf 7674638256163890004000) (lf 97318390243469)) (node (lf 130306960662733) (lf 9371909854331165917228) (lf 130306960662733) (lf 130306960662733)) (node (lf 107598382910851810972958756) (lf 1144050653250650196) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288604689) (lf 3490139) (lf 8559982882616152113166) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 136347495727109) (lf 7674728336952530599984) (lf 11363716797751741530148)) (node (lf 5704933395) (lf 7896044232040197341236) (lf 5704933395) (lf 5704933395)) (node (lf 7315497005) (lf 1022413881966198798) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 11543085063) (lf 6494001592850987663380) (lf 10268893333)) (node (lf 12550840493) (lf 119858981978166) (lf 12550840493) (lf 12550840493)) (node (lf 1008925627905540248) (lf 1144014369366638646) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980582645) (lf 1130517866014703642) (lf 16980582645) (lf 16980582645))) (node (node (lf 1368103) (lf 1135001672419213317) (lf 8191291199919214952470) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 16912449636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12913153249393756520526) (lf 8486484170782192386124) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1024097) (lf 972881979761164350) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 1044959922079203408) (lf 548899)) (node (lf 2751782949) (lf 837768495663366196) (lf 7010510430214329516058) (lf 2751782949)) (node (lf 7047094345) (lf 7527082324569524437036) (lf 7047094345) (lf 7047094345)) (node (lf 6510338141) (lf 8043744299713359953998) (lf 6510338141) (lf 6510338141))) (node (node (lf 1006739467) (lf 3350935) (lf 7674593209172499939340) (lf 1006739467)) (node (lf 105015240155279) (lf 1135019265209892940) (lf 8560181050895361425440) (lf 105015240155279)) (node (lf 114912858300615) (lf 8264961095818015064110) (lf 114912858300615) (lf 114912858300615)) (node (lf 7047274537) (lf 1144034160576069722) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3309929) (lf 7674737325460087685134) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 98967589650476) (lf 7969930293024530235454) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 8043744285419708792884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 1022413882368851988) (lf 17114718383) (lf 17114718383))) (node (node (lf 119859250946194) (lf 1106004) (lf 7674728321559367811092) (lf 119859250946194)) (node (lf 17114325167) (lf 117661435084876) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 8043699252721969889338) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032761) (lf 1022408385884373028) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1089541) (lf 3244321) (lf 8559928838321111941132) (lf 1089541)) (node (lf 15637749925) (lf 1135006071070359604) (lf 8117450182627737239578) (lf 15637749925)) (node (lf 13893214411) (lf 7527109346167288709164) (lf 13893214411) (lf 13893214411)) (node (lf 6510223393) (lf 9150621001731984375886) (lf 6510223393) (lf 6510223393))) (node (node (lf 5167751181) (lf 3457357) (lf 8117450174931155845132) (lf 5167751181)) (node (lf 3288703017) (lf 136347495596037) (lf 8560118002699601379364) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 963865983540953134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909355) (lf 1144052852273938532) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3473779) (lf 5903651739295679725588) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 113261375242286) (lf 8117504250012521594950) (lf 11511308765289750265880)) (node (lf 122610110881943) (lf 9372062981116543303732) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 1044959918052671508) (lf 958515) (lf 958515))) (node (node (lf 1279072873855746060) (lf 16644104312) (lf 8560289130689348747284) (lf 1279072873855746060)) (node (lf 4765294659) (lf 139651802185806) (lf 4765294659) (lf 4765294659)) (node (lf 68725987057749) (lf 8265105217603160948794) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007675) (lf 1022431475763118118) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3457325) (lf 8117243009348296425484) (lf 1368199)) (node (lf 12550758539) (lf 1144014369836744758) (lf 7231862355198526914592) (lf 12550758539)) (node (lf 59928551661581) (lf 9150512896649229615148) (lf 59928551661581) (lf 59928551661581)) (node (lf 1013430876934635680) (lf 1135026961187029076) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 927820697673220230) (lf 3424599) (lf 7674512145478718750734) (lf 927820697673220230)) (node (lf 12148170915) (lf 1117012563281772634) (lf 8117423167627042734118) (lf 12148170915)) (node (lf 123709085556937) (lf 7600878312461798129716) (lf 123709085556937) (lf 123709085556937)) (node (lf 1663147) (lf 1022425976460066828) (lf 1663147) (lf 1663147))) (node (node (lf 963870385950048390) (lf 3383707) (lf 7674566191972782178324) (lf 963870385950048390)) (node (lf 11585104751532957909018) (lf 119858847760436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103971162662587912732344344) (lf 8486421108292781178934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 1044959918186889238) (lf 1728691) (lf 1728691))) (node (node (lf 55528894275619) (lf 94566926155820) (lf 7674638250666331865110) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 14630551642) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553499295948) (lf 1008918473160163404) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707358) (lf 1044959919931719728) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 79791760605869320014184452) (lf 3408183) (lf 6125039685380314759180) (lf 79791760605869320014184452)) (node (lf 15906218149) (lf 1144016568389681157) (lf 7674674284960909033504) (lf 15906218149)) (node (lf 130306960629901) (lf 9371954890327439704108) (lf 130306960629901) (lf 130306960629901)) (node (lf 108203214782563847118798918) (lf 9371927891819419615318) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715087) (lf 3277151) (lf 7969714093854136991758) (lf 10805715087)) (node (lf 11363716797751741415444) (lf 138547391594596) (lf 8560181059691454447664) (lf 11363716797751741415444)) (node (lf 14430134419) (lf 9371783757939645825076) (lf 14430134419) (lf 14430134419)) (node (lf 138554371571884) (lf 936826794463068174) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10805780629) (lf 11678048302) (lf 6789194534027151147028) (lf 10805780629)) (node (lf 2072757) (lf 136351656640566) (lf 2072757) (lf 2072757)) (node (lf 1117015867454455960) (lf 9150548930943806783542) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 1022439171539320858) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811084653856798556166) (lf 819750798618968110) (lf 8560289131788860375062) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 139653412798566) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025195727) (lf 8486511192379956658252) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 1022425980218163268) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1022439175700070488) (lf 1335429)) (node (lf 3288670245) (lf 98964972666932) (lf 6789194537325686030362) (lf 3288670245)) (node (lf 14564270279) (lf 8264952087519248678956) (lf 14564270279) (lf 14564270279)) (node (lf 6510338129) (lf 9298122896727891165262) (lf 6510338129) (lf 6510338129))) (node (node (lf 11476770955) (lf 3227973) (lf 7010555458514021908492) (lf 11476770955)) (node (lf 105015105872015) (lf 113256409186309) (lf 8560226086891635212320) (lf 105015105872015)) (node (lf 114912858267791) (lf 7527109347266800336942) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835915977) (lf 9372063002007264231514) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3457387) (lf 8560226076996030562318) (lf 12013723795)) (node (lf 101717107859607) (lf 113261241024556) (lf 8117540274411494113342) (lf 101717107859607)) (node (lf 52232775720983) (lf 9371909858729212428340) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449747505) (lf 1022418280415428628) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214813717) (lf 14362402902) (lf 7674737328758622568468) (lf 2214813717)) (node (lf 140200551833775) (lf 126457528238156) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810525) (lf 8043708259921224646714) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1022424878559035428) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 565253) (lf 3195173) (lf 6124985642184786214924) (lf 565253)) (node (lf 1400875) (lf 918834388467810358) (lf 8560181047596826542106) (lf 1400875)) (node (lf 13893198019) (lf 8043618180232095678508) (lf 13893198019) (lf 13893198019)) (node (lf 123710025179345) (lf 9372081009808703979598) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918813498284261508) (lf 3440975) (lf 7969930265536739541004) (lf 918813498284261508)) (node (lf 97318524526737) (lf 981902372551442437) (lf 8117450188125295378468) (lf 97318524526737)) (node (lf 53331750412365) (lf 1144009971320127534) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133264657432618) (lf 9372081032898448162936) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256632912558071889926) (lf 3449251) (lf 7010456383720266088468) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 123156980039726) (lf 8191345269503022563398) (lf 12416639145)) (node (lf 999917878962176198) (lf 837769591886659638) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 811059) (lf 1022407285433204758) (lf 811059) (lf 811059))) (node (node (lf 15100813465) (lf 17046741118) (lf 8191048005539336503318) (lf 15100813465)) (node (lf 13624713411) (lf 819284) (lf 13624713411) (lf 13624713411)) (node (lf 8389402717) (lf 9371927876426256826426) (lf 8389402717) (lf 8389402717)) (node (lf 2056379) (lf 1044959919260631078) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204807) (lf 3440943) (lf 6051225687487578062860) (lf 204807)) (node (lf 26941055082509) (lf 102260219002885) (lf 6494001599448057430048) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1008900880974118956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811075) (lf 1144037459110920276) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 3227993) (lf 7674521152677973508110) (lf 1187857)) (node (lf 12550824099) (lf 123154362826848) (lf 8117504232420335550502) (lf 12550824099)) (node (lf 941365585509941392) (lf 8264961099116549947444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024109) (lf 1130524462145044492) (lf 1024109) (lf 1024109))) (node (node (lf 3825410071) (lf 3506559) (lf 8560009907512451268628) (lf 3825410071)) (node (lf 12819325083) (lf 136351522422836) (lf 12819325083) (lf 12819325083)) (node (lf 123709622509769) (lf 8265069186607118663734) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131093) (lf 1022413882771505178) (lf 8121131093) (lf 8121131093))) (node (node (lf 88253503491431971867082756) (lf 981879285692973100) (lf 7674674279463350894614) (lf 88253503491431971867082756)) (node (lf 109964384813188) (lf 139652607492186) (lf 109964384813188) (lf 109964384813188)) (node (lf 69825498701915) (lf 1135019264605585484) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849849) (lf 1022431476971077688) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646727) (lf 3211577) (lf 7231844329804901122060) (lf 1646727)) (node (lf 26941189349391) (lf 112155823800325) (lf 7674701306558673305632) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 9372080991117006307372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407277777063) (lf 1117010363385938006) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3375461) (lf 7305658328797149446158) (lf 11879456909)) (node (lf 101716973625493) (lf 1117019160351539302) (lf 8117540266714912718896) (lf 101716973625493)) (node (lf 51133264076883) (lf 918833286741590068) (lf 51133264076883) (lf 51133264076883)) (node (lf 909391) (lf 1022438071222370318) (lf 909391) (lf 909391))) (node (node (lf 14563942553) (lf 12214255623) (lf 7674638249566820237332) (lf 14563942553)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 9371927874227233570870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 1022413883174158368) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005338443943) (lf 95666437783598) (lf 6789122479731647971354) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202833862863) (lf 1035940071327170636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3449251) (lf 1022439174357893188) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p39642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52260d28f58a90f47f48a681a520f14d8e1229362a3f747ec83b81a52295099e13386d8a90b13c42f48580918324b4460546f80860114a374ed39e463b4c0d58f84a9070b8c3ac546b8ee251aaa40c7b7048a0e041aa547f8c96070aa3ec2ef120b24144968870a8f7240c49f8854a8f321844465383a7061d0aa3bc5fb0ca951ae021804505aa51aaa3ac2171f7d51ce1a1838d064951c62b087a6921f0d0c3d448bf921e24fc45f546f86960c12a36c92d120951ae1a18304a8d31c0c33b480b927a202c03b5467907206f2a32c903127e2532a31c21b27a90a46148820ca8a306f4a28855aa8c3237440fc943103d517e2b58094a8bb24444764933929624cc3a1544fa89e208a2aec4110ab916962d2945c9bd7393c2e08deaa8bb16bc2d58dd69cf704340a04e219cf6176c2ee85df1c4139eea2e8e310bce39eaa2ec5e90bd63862a2dce230bda39caa2cc5e30bca385aa2bd4570b47168c6fd85a91cb9168e2d085a31bbd515e7478df30b6a395aa2ac3ff0975339616782d319c921e649f8878a8a71dac49ac93f126a1d0a46fc93d11bd205e4a18816a8a3237ca27c93d106d50eea27943b1ce9513e2f485ed1c554fe63bf87030a8615042ec83e50fa64fe433b544d922222329f5c7850a4e4fac33b4813928a204aa25c4290f4d2b4e5698ad101295126465851295bf2b7456f8094a88f0bec9e65445870635aaa21c55d101b01dc40688e0908324f44204afd95f62bf404a544181f602524afc181012923be3de87bf032d06663c085e909e2160447788fd111e257c1ac86b70fa5065e0cb8198a87f1ef42e9543d8ac215020cbc029032d50ee2f58e1ea873090c1ac543782be05b42955435865a0c9408e817302a150ce3de87150fb9502e3dd871728152246448889911e150c63dd870f0fb1235e49f88d692371bfc26086bf12361242461c8fd118550be0838094a71f1edc0c685b1271d50b644c8890a8570af4153542988561ab2a13c2bd0555509643d8911925a24429f3c7b707064f9aa11d377128d22ee4ab88baa7db19749f6542181f2035aa0fc6d10ea6166aa0ec3e70ced4dd62de86ef016e4dd2a0dc7bf05b20e341b35419886e11e2a0bc427012950564068076a6a71efc36b825504ae4d4a440c93d1101246e48d894b1179238e471888591f22212a09c4f10a5520164028850923f247c35f53ff8f7e1d5c16f82e127fe16724a4c7bf0b2e1d5c1b347fd8ffa2522a08c2510db110f621e86d891cf255c473540f811a02440e1457187f2303a0abc11d02ad15b62b680910ae15036221843f006919ee32e867aa8170e743ec5409873e1f62a03c6630cce083248cc80512321afa42ec6bf0516246c4a5885ca80b1f0c35f894712ae2462a01c8b911fa2162400c80111dd23a64a588e8a80302ac0c793ff888a00d221ec43d087200d2270c4e111d14ff60188194a7f71a3c33c53f9a7de256a9fbc6650cce00d29fac94f116f24b445b53f38dc613049f8c431016e1172431c4eb0b5215fa401c80310c5217e42f93ef927e243a9add35b0d7d4fb61f3867aa7d7244449688d8a7d31afc476892d123d4f9e169835484ff09fc24953e5848a0b4c1ae53e382ea053a9f0c57f08ba239c4ab88b2a60f1cb43939306a7bf239c4ab894690c324b443053dd81ba036c014808902a14f6e1058713041d4f6602b820b0e264e629ebc3430f594f5619b807711062036492880ca7a70b743ac8121064d4f461de83fca79f015c33f829504194f36022822b038e07a205ec04104e202f29e5c4f30b2d4f2608d81190eb14f1e16a83268267010c16a82dd02654f16021877102754f0e2988758a7834f04934822924e94f06112822724f94efe021817901294ef633186830db14eee0e381e6a773015c124824b04190f7633283dca50f4a1c204840725114a1e948840f250d4ede9db9297080e4a3a9dbc40d08264a1a9dac41b083a11e29d9c711086e1b629d8c057045e02529d7c11702654eb61128332a757092437a843b0db14ea620e849b09c54e9e02c842101294e96394872d253d4e8e33193a18f761d629cfc27527354e761af8192a737010405e483f928a20fa9ccc22b00ae071c10748a79286229a9c8c7bb27214e5e26b8094a72b1ec49c9858306ae239c39b8805128e1f0a9c9c7b1110e223c4028801128e23bc2c085830e6a1ac43e153918e2e0e5c3ec538f86b61d042c2538d83ba1ffa9c5c34d069e02529c4c42b01294e1e9c387c3128e2014443893106aa1aec3a153878d5e1acc9c2c74306aa4e0e49a893f11154e0608a8138a6d71ef42fb936a8fff170c1e88769016e196c33889030ffe4dfe42a88b526ca1af422f537d811215ba9bdc8b90d7e200449053798e3212ea9aec4f30f7a4d742ce844507f94dde4ab888689c31ff44ac44db89b602342705375897e10c422e5351a6a216729b2c6ef26c94d8632d876b0dd24d829b9c823127a20629b8c7bd0876166a9b7c4250f4d4db63de84f30c024dae2208594a6d31ef42798601088216729b3c9591113252c4445365816e09929b1c2cf06a94d860ee8670a6bf205c4a188c4a6bb1104279859ca6b7252c48d535985a60d6a9abc7b509d616ac2bf5355877a106c1ef495592ae25529a9c59b26a313e427d8034981f198c38982090d151a961228243181d1a8e35180930d49) (ReplayFast.packedGroup 6 0xb0404a55138a921ebaa88c3972a1f1c5c3ee550d8cd6542e287950991a2241aa83c6f10b9a1f2aa81c2452a05541622085cb0b29540e3e1942306b1540607d80daa9ff230447651678aa604c40ee9166a9fb17242ca54fb8e2a17fc3eb54058f620914a0254f9844a4f52a7bc76f0f5153d627594f3886a15fa163c2c7058a0252a78c50f29df233447554ed87fa00c40a754eb823a053aa74c5450a7e13dc0a754e38d1a19aaa68c5f509e61652a5ac23b0d4d52be1e8866aa9231b943e154858206070aa39c24506b951a611d86aaa8ab1c543eb543981f2036aa1ac241122d12ce36684b2a83b0ef41ff540991d616029fcd35b12194fae0b493d4a7cb1fd43fd48638866218a9f0c76b29214f763d993f8923710c448d53bb8f6a4f829c3c7b1270d4e7602994e2a71f008ca2a536385ba52ba9aec65d27d54d66219938ea6a3438ca1a41998f6e066273dc7bd26a1259602293ba92af1e14a0e494b80b24d723ffc6ef0ffd251632e94d092871eeca04493f835a52d249ec7b726c524ee0268e7a92731974a34429180ae0a4249bc2d928e524b63d9948492571edca1c492580aa4f7248fc38127c9218e3da8862923b02749ce43598f6e0d62335c65b0cd519de32e867683c300f40f041e3807a078a0efc03d03bd0f5601f83d487a700fc1e943d7807e0f5a05cc0390171050e0268142828301340a04145809a051209fc04d027d032e02580ca819f012c06740cd809603320fbc04f03ed07e602781f883eb013c0fa43d9807e0f620fdc04f03f5242e3db935887d701441f543ed80a20fb21f4c05107d10fbe02883ee8cf3197433c48539296214a480c94b120123f64ab891c91ab255c48548ad92ae23523fcc9250ff1228649288a0909b24944264843924a210a434c92510d1206e492881a91572494456489f927a227a425c93d1095208e49e8822913324f44554875913221d242dc89910b520c644c883091b723f446d48d191fa234245cc8fd117120be47e882e922f24b448f4903925a24aa437c93f10dd233649f88cc91f724fc4814897912e23ea452c8971149239644b88e49193225c46448b1912e22c247cc8f9122d225647c889490d723e4435484f91f2213a422c8f9108924c647c89648fef25143fb489d928a22723fac9430fe923ce4a188f29127250c44948479286211a3a1c93b0e85248e49c8742924324dc3a1491d92621d0a35fc9230d7d204649086be901f247435f4077902201da404c80f00ed201e40480768ff7201c03b40198ff600623fcc7f900311fde3fb8018a7f71bec32e93fa86ab1edc1aa435d8f6e0d721abc7b706ad0d6e3db835a8f871ec43e147d38f661f4a2c1c7b50b05161e3da85868aff1ed42bf45818f6a16022c2c7b50b0919b632d866c8cdf196c33746718cb619c29c6c6ef27190f0e02c83c2892f016424b54cb80a6532a9f1c05527c551be3b8946ea843014ca1054338c0a50ca9e7c22d279d4f6611593d8a7b7015c9ed40bd81fe02f29e8c05927a1055e02a8156a7971ef49e554e784564eea9d7c043275d4e7e04e939e8417015c105420d80ae0832107c057041d084e02b821287ff01641ff440380b2100a1fec05907f90fee02c83fa8803016420047db8f761f6a3ecc7bb0fb11f5e3dd87d68fbb1eec3ee421180ae08420f3c04503cd16663de85988b2f1ef42cb43678f7e0d9a2cec7bd0b3916563de85948b371ef42cd40c38082030a05fc041017d074633381d0878f19941e34139808604e209ac0430269036602980d881bb014c06e468b8cc61a2a9c0c0432701054602a815082a701540a9415580aa055206dc05301b5035602980d481af014c06b40c180820302062c041018904de0218136829f01540a7413b808604ea344c6630d111a1e33186868d0b198c34241e5808a07920f6c04503d907a602281e883d701140f543db808e0f6a1f0c04707c10f7e02383de87c7011c1f147cb8f721f2aa67c053299d530e3d894c2a83f1ef4a0f540780ae501a1eec04707b94d560239354a9cb0e440cb47f58fea0062a71c0d5014a538605386d8a9bf17e40cb54dd8b1a065aa6dc3ff0cca0f143ac54d9a0a6449c0d291b8a9af1d6409394d2a9ab13d427b8034a9a71b4c36880ad27ed11260188029089153463818678a99f03ec24c94ca892f125c1e1c3c307f953363a387a6a997029c06b54c980a6015c15454c7976a17b45e854c58dd2077413054c38f6a1ecc75054c180b21512a56c6670da607a413d4347868e52b2a5fc34702960ca2a58c14b296152f62a094bb8e921eaaa5cd28d0cd24972a2ac02d08865152a5bd45f0cad5286859919503564a0aa2fc56928bd37cea508ddf0b5a37caa5ac19f035641baa59c17502e61eaaa58c5670a8952be871802f023a083419654ad868a0252a55d4ab035a06bc82754aba36606ac86354a9a0fa45440d89282a94f15a432b858d0ca9438e02a805706594336871902b034a4332a52c5c307a2527aa51c023004a0652a50c5c30b62395aa4fd199246e069485b549d8b8a2af2a4dc7e3134952661c2838114ad525e32e87070f0e07cc33c488782ca4f52402c805110d52563a485330f55524e42f828aa923196c47f886d0cda0bbc346832f0f51523e3b186e50cb61ec447f886d128e19c417a850d0f8552364388857925a215aa45c43526ad)) (q (ReplayFast.packedGroup 6 0x6bc79b8ee32e17045cb84c09d27ed5c1e33197058122023c35357038e8e1f2ab80c8f1285a0d5ab7fc4350b05238e08384e2901b20342ab4559866e238c2ac56fdaad2132ab7dc6c10d920aaab7cc41f0ae5228645088e0adef110425b56f5906e06f2b79c22f041d5bc60e381e4addf03fc9cd56ed8d16555434256a18eba5a82ac5c1052b155bae07e847eadd303dcaa456e7887617242cc53ff8eae4ffab72c6d704aa095c73d56e3829e1512b70c23503d9255e32e8956adbf05c40a856dd8eae16242c8935306cd5b6e3938490adb30b343c488fcadaf0e443ec56d582e60552b69c5f90fb55b461c887daa7ff167422393fead9f13cc29f56cd87f214fa9d9c66327655b2e2fa93caad93083419256c78bea53f2b62c5fd2ad95b0e2ff956cad8351b447656bf8cd61164b5ec8b9120d4dbe1f1842726dd5aee2fc87d6ad7308dc0f656b7884e0f8ab5ac2cd11f95ace43c813d06295ac619796af8a921eaab56c2d50eb15aae1218354ad53071c10556a7899e5062b52c5f50a7d5a8e21584e2ad431a64335492f90b624bab4fc68f0cd55a7619e93c6ad3705ec2b755538d42554c3455699823e0484b4b547f820a51fab4bc79f0eb15a5601780290292583ab49c2eb03bd5a46090811f0eb15a3e04d80f5273602fcb1a80d52b7310dc38c95b8ad1b0fa4b45c8b110395a2638982a6ac8f05d4b2356878d821b3423e56858d161a9a241c4830d8e11eab41c17702695a0633a81f6acff211c0fa827d01a959f601c80ed0ff559ee23583daacf310ac27256778f4a10b43545675916220a225cc12905d6142c1828d0e896712cc25c567380a201348f556718d5659be0478574acdb041c272566b811215d2b34c47109c9599e08084e2accb04fc00981f4acc71b04366847eacc359842a9855118b55986631854b18d956e637a95b8acbf1a3c742565d8126022c271565b8d1e0f52b2cc2d50649595e38982090d0d595623284730db1594e110803d009a057ca0a56518a6a15bab27c123013a0d840cd564d92222482b25c1230eb1592601883deac8f14e40a856458a3615bab21c11702690c6618c875891ef206c47b5641813a02fab1fce490fca3932b1ec30d038a07e2b1dc3bd07b558e604b80ceac6f0ef41ef5635813603d406b56338eaa0ca2b18c09f020202fab17c23303d158b6a0695f4ac570574b0f810f1032208c0a05417808e505ab14d41500ee20944588143002a0fa2b13c4f30a8134463b4876b0eba3442b12c4f109d2395ab11d3831279588607280e324dd587e04c80ccac3b03c407390f0ac37208c09f5619807600fc01e9164ac2f105480b5615a00e3ee433a9020863b0c740aa561389e213a472c5611ac2234dc3b68e6eac231d7c3b08d14912f17cc44b8828ac1f53542a055638ece558aa0ec41b283958360e281de84df09bc0f3560b87be11e2b04c4e91265581e0bd813aac0b05fc2b7808d03850b4605b81b683ab0b440ea82f4ac070944a0d56018a9604c4affc4e90a2557f607e80c4abf705c40aa55f981ee036aafbc711040e1a2aafac7110db157ce07a80c4abe31c2c3e955ef90de0bc2af6c13105e157ae1669596abaf088ca0a55298eca54a2aeac2d907365754aeb55b58dce56d2af4c25106cd579e32d876912695796219845eabc704c428b55e191ce20aaaefc7592bbb049427e802d0329576e3b787a6abb304740a85363a6c608340158194abaf0e6c3ec55d58d9e0d9aae9c5492ac956f63b895bcaba304c40da55cf811204d2ae6c71107f21a12ae5c42d0d5957260ee876b0cd9571e35e835cab8b0dfc3ec49438e2e250aae1c3430ede1eaaae0c779126956fe16d820cab7b0cf43d555bb84920aaaadcc2490db156de2758580ab6b0f4433855b38ffa1f0aad8c3610eb156be43388810671563e0c6958eab5b1584ace55ab899e10dcab8c7112ae156a635c857eab4f1d9ca9455a5813600d2ad1c18d033156863b387c2ab3f1534287559d8ee20d2c3d5559b82de053aaccc78703e6525ca12d4250625565e32e8787126950d63869434ab2b23f44a355938126023c2bb554b8d76552aac8c2d306ad563e9c98356ab1b05d40aa558b81fa11f2ac4c8750e85561e21b8608ab0b08bc10855838116023c0e1558181121392abfc35f032d55f613b86d8aaf705c40a75579859e0d6aabbc7190db155d604f939aa9fb10eca7e5573899e1724329557187f212c2ab7c3c107b555b638787d6aad71db449a55699132231aab3d46d0cd5559634687a6aac704c428b87c311a22542ab0c3bd07f5557e3ae84f10a9a53c2aaec5cf2a3d556e387841f2ab310b434255578e1e1a2c34282310d595556118820aaaa70734105555191d215faaa7c3d3114a01daaa6c41f08421e9aaa5c801124553c61e894f0aa93028c06a55478ede53dcaa2c42d0f5550162189404aa870474aa0c173029d54fe01883fcaa7b08f4353553b847a1aaaa9cc2ab055a093c107486b90d62022a9bc179026d54d617195338056064aa98c1dd27c14a4e31b8631252554be05180dcaa5b1a44a57c6e7295d53c62d494f110c554ae9ef87c2aa531bb43e155278286549640f87faaa47023c2b395218d4e1ebaa8fc6f10f95547605180d6aa371b1c3e555198e32133c2e784370de212dc1bc847f01a603449cd5517899e10dc25855158586) (q (ReplayFast.packedGroup 6 0xab436782a4b10b197437d8918b0ff17f42ff8ba8b0e361c4c3f8bbcb1070e4c19358818b32166c279860eb0ff61c42e28be6b0fb1ef4239809d283e5f92c31d86308f161ce0b8987302a258de27d859488f758dc23d587b85b20e349a258798dba5a7ac3bc66501220f7ac38c5b930e161d607b951cb0e705c4be095d90b3561c62df8bc4b0df13cc3018594b0db0cec9e3411b82ee04d4b21811b0b3561ae016803109f2064c2cd58698e960c9ac33c0fd30cb02749cd585d8b4e6172747ce4f0b8a3a3a9a2c343064d4cf62e385c51bad4486890934509124cf2c31c6f52736120ac30c7490f4d4d761f3868f26b9617e1f3869126b961762d985ad1cb9616e29e8150b0b35054470855a877f0f6c1de83bf09615d76049808f0add34763cd82eb1a39592e19a975d10f90786092964a802f005c0f05857876e605ac2ac1c503e9614eb2a80beb0a300fc2079414b09f009400e817b08520252c26c41f0129612e2429634afb70264bed58498c92070ac23c6430385611620e849f07f5610e30981c2af230404bc85841894603ec06b583f8c6e06f2c1ec0312f3160ee23683dab0730bac19c5837893e035ac1ac64702fe15dabe9c42d2fa560ce40f8142b063050cb3a83eca6e74dcc09f57d382fe5f4ac17c58d0ba560b6014939a914322842ab582b841e4f6c342544fa89e06f2c14c42107fd609e23a80beb04b06043d29823885a15cac10c0fd017d607e07e939a877b0ef420d83dab03b10942b7581b92861c5ca1896f3054d60663039456b02f10241f45815847a0252c09c13f066e60464428826b01f182430587150fb1603604b980b81c20332c04d69102a1601e20f83fab00b026c07a80beb00711b405f5801876e14941f457ff822a05424dfc9c1137e0252bfec4290c9615d2bfdc1172f755fe600e802501295fde00d802301294f169e28134afeb4f2409a57f38812121c26557f1811202342bb57ef8852041426e467b9266243433d57ed826e4f169e293c8afd711d41ed57e980a20edcaa757e789aa517aa9bc2fd2a6d5f9604f80a10db15f8e29b97d6afc310a40ba85370add5f7e24580ccafbb109c1ef56f184565bc2bedc48901995f661db867507d55f5e0ba95d8afab03d49cd57d3808203f404a44998932129436c57d1880e0edc1f483d3113a22a2a2bc7150fb937ce30394549bd70f041f045bb9be6515c6f585b70b7637526f9c5a528ad129e6f985c50b66171c6ea4299894e12b436c428f851e0a6436c57cf8a420502be6c10108ca0284060578f84365e3a1e1c4210d020f0abe5c63d03855f260ba853702a15f1e02797c59012221419957c3909e07e2be0c53b024205429f1c11d27c55efe110830b06655ef62008403011a00b406c57bb82f604d2bdcc4ab07f54df6046937c83c7085c0e281e2800f22aca0a800707d15c76077971caf6f029414780d8a713041c9c457b58526083401580d8af670264065430186022292bd8c5211ead5ebe33697ad92022432b15c0e32c555c26b9c9708af57015402b9632af53038c77c57a78d2a3982bc7c30906655d9e33186992ece0f44702c68f1c095e2ebc59001081e405aa3ad78f28ea3eaabd2c01303bd5e8e0b581631e595e8607a809b01a95e7e9c08f36ac5f199cb17579d82f615dabcdc0f301ca3be2bccc42507bd597e331965f1cfd5e5e0b7811502695e561868f48af270c3466c579188e202fabc7c223043a3e5abc6c03f007a3e7abc5c41708263fe2bc4c0e901e23b62bc3c47507c15ce60118079017d382e3a9853f0d961b442588f0d1f163e247c697391c163e4a17fc2ff04695e16027804b1dd95e0e04d80d8af035e047eb82191f7d5e06113821d1f595cbe20f972eaeff5dfc7c68f930c323e2abbfd77f201e187480a577f8c66188480f577d904a0502bbdcf87033e3d9abbccf8b033e3db2bbbcf270a423c1abbad02303463ddabb9c6631cfa1a64742577182ba058c7a793811e59382e243851d1c155dbe32487caaedb3c8c2858fe8aed715ec7a8576982ee04eabb3c6631cd3398c3478e68aecb37746ed86911bb15d8e0a094610aad5d8608b8138aebf4ebc03d970aaebb207c09f42358cce08d2badcfe30f364072bacc6950d323a8ababd37710d95d5601480beaea7127c1fe57518cd23e1aba7c15d02815d36028804d1e955d2e31a8f949c8f198c72386911c895d263a986630cca150c2a0849b07f95d1eba387950f2e3f82ba3cfe70f324082b98d7310c6618b480e5731a02218a4807572dae5a5cc2ba2c35b2e871af42c257418cce5cfe11b81e8ae7b08dc13d54efa9de144aa86c6e707a25432b9dd7351f0d5ce67c3850b1f195cde2ed84f10b015cd631b8ff8ae6719941ef57319f1618c47c6572f8cc6199429a83feae5b18d431b900eae5711a421183daae530c3479e570b80865c2ab93cfab1e6e0bac7f348a582f204ea1ecc077114a0f62b92c66300fe01f43535723a04a3e540d181ad2e1a3de479b807b275d5c86b908edd03563cc2b90c1ad035e3b0ab8fcf9b0cd23f6ab86d02503465c32b34c1012cd15c7640596f4ae3721ac15c5719a02e1cb47eb571783563cdaa25c7470856512aaa6c7472a995c562f68bac846b08d40f457138ed619a4177545b8f9a3884a2d57119f063dec1758f0cae1f402c80f85211ea55c367bc9025035a) (ReplayFast.packedGroup 6 0x66fe1e89890b37b04c451d59bb8e3212dabb6d76d1fe166e62089858b36f152428959b58e961eb2cd9c431122d5016375870d280966c63868916b35f1e249c359ad80ae016434559ab8dae09eacd4c1f5334f213441259a581260832c85c4eb3215668e37d86950ef219e2cd0d46d2d41667e01d803f0a2d6676436865d0f0a23f2cafc65d32bd666e9e48138b33311042fb8598a90700c40199482b32f2344439599589826242cc9c91112ad6646374866a8ff31fe441256bdad7a661a287c50f331f23444914359831a65ec4488358b31b13cc3ac598b8bea5b3acc4c7051231661e2d495e4b30b239cc9d598385ba00d2cc0c18506b5567e274959eb2ff1af41ad56a187a25a82cbec209064965ee0c6993ab207595cc818c0eae8b239c9bb9744b2f300a409a59778e3212c2cbac09132e7023c3565971a30264c482655e1b27657840da596f912a209acb6d8d9327565ae4178858b2d36564cb3c88b32cb161435c8934b2c706345ef5961834a145acafc7851269217e145885f0cf165763878686b2b7153428958a78e2a629acacc7b711d623c449a942d0d760d72cabc42507b564ee2d4993ab28313ac2d6990b886a1612c53c4373281093e21b98a732810816127820503a10676c85819c873f1c5c1cf87dcb2ab00b40188192b2a7135c1ef595183c20672ca7c73f122d4b9624592e4b29b02dc3778262b29710c422f42338466079ac8ac6ef122d48a6c8a9228b2930c3492f594782f2590aca2c4350b0d650e5fc854d17a1650626784b6b27f4604c9ed223034a429ac9dc4eb326d64e6915927b034242bac9bc4330b0964d6bf280beb25316a4c94593391fa23fac98c0ff018964be36086cd08f164ae37896a6b2531da436e869909d60f44219866b2d821612a54d929325606b4a5453fd805a4ff2c96c0771192132aa54d92b034e47f2a50d4a1295206b40d79044b25744ec0d1914cb25349c48c0819f2445649e8c5922b034a42ba1fbc05907ee00d2b7cc22f041955662b996f92ab14d3e2d6854d269d64960809864b2471a3c75e5921854e0a9438c951cb23f05d40a8591d84125a22c8dc6951d6164662e185ad1be9642637f9908b22f13ac2c2494992921b5c2cc5915a456142489e59138eae0d842cd5911805a035ac87c2df31de0d9ac86c6e304c5642e01684fcadcb1ed42758932a7ff5b949ff8366b2131e2432e83e70cf6248c18788db0a5d641e97f91810a164bc235fc4330d7e245ca1688ed26b15546aa88958b20b02740615903847a10843565901848a0b4c0f9887b86260a2c430887ab1ff17f4a8858fd8dca1d8c33658fb89f211142ca58f980660f14c73539789b24e5aa49c1f3292663b2c7bc241298963d63489496b1e7303cb2b98f188420feab63c4f32d8d63be015802f03295ebe36e868f2f5e63b2a12c78703e65094c76543d8bfa50f2c76c68f292d5aae16796aab1d71dac446888b28da21bc336879705dd5e9e34c97a6a6c74d8c108467b8cba19ea2acc16d0ab163a621283e2ac5b198cb165629809a58a29eec65d27b9630e20598c29143104445057e9880e5fa2b25c15f2c95001e0288006a9b70164a6d491b8dc2246a9ddc433277562de20a98b6af7f0574bdf569581065a52b3bc23d2ced59c62169670ab1f16ccac754f18ed253c2a91c0912a4552b636194acb1b70b4cc6d58e78e1e5bb2c65c1613195631620598c4b0fb11c4c3e57db81ce5f6abefc0e72fbd5f6620997d8af9f0584be7586b888a61aabb8c16b2ee15c260209708af6b03e4bda5681843a5a02b49c2212d2555ce2fb9572b1cb10942b958e389465402b3dc42b2cf551a62159468affb05fcbfe57ff82de5ffabf0c63f2fc15fae21297eaafdf192cbf7560d842e5832b50c6dd2d41596619e965892af1c144ab563981c258e2c70c5c52a5109be119826eac43039cb10561d81e6587218ec173063954162fb9504928b1dfc4a2493b82b624ea49cc77f12710a461168290923f1edc48f58c981ea6322beac09b2fa95aa611596a8b1bf05dcb21578381ea5e0ac6ec4252e65558620d9560892f107424b53d9838e4f629e8c41b27a1539e02294e6b1b7090c1c18354b1b322441ad44e189c21f4ac6bc42d0aed257e11c895eb1ab08cc0f258d38856634611d86ac860305e418058998c4a6262c67c10101896336214857286030c04bfa58cb8a42043c0a158c9813658d438c80d4b18f1c64aa458c58a3a121c1f458c380a21484b14d629000e000c4128142af6f01340b0880aa9c303e406c97b729c1630612982a129c162fe07d84a32a3962f636384b6b17715842a258b98e3212d2c5bc6190916132ac5ac0ff30c962ce07c9548b1634d7c26558af8112138ac56c105038562ae08084712c8162a60bf81c2a8ff05fca3f57b385065ecaaabd5570d45629e14e86d8b14b05ecc27813490d321a441c538984764e22054c0ab01521b62c51c10704760b22c50c10509c9600e0809802b13f5d5c178589d9cf6063c01a589b8dd610cc2d78458b133103c283844f114322841e958978d7a1adc460891109221c9c33b5895851e624e07c939cb12310c422c588f8ede5572c46d5a1059a5652a4ac545292a14fac45c6650cc61d4c29f9889883a0ff2c43cbd3176e179c5ef5373ac3e043c9b9566b902e207c066800d027d0ab6046966a854b)))) (q (q (ReplayFast.packedGroup 6 0x1ad42c35a718d2a255ad37c75d0ec2343ac9bc18d0b6264daab3c9210f2a559ad36d9eb12b165960c69964b4d70fe42a35a6983ba1ba4c755a67831a2c8aa8dc5970b321d24a8d5a658e1217b43e9595b8ebe0b4ccad5a6384920aa2d30da5b03021942d2fc7130d0d6976045808906a1696e32898cd0ca569661f9853eb4ab20141315a058cba5934a4b59679222525a287c65b07a2143acacc3e5092156ae2fd95aab13f0adcb8e586f84820accca6478f8f1e247c5b84e91b40a67ba695c75f0cb66962644c245016e0acc1aa88053219247e69587e534aa34ac3af837f0efa1f9448f8e91072e68841bb8b8705a61edc3be8d2b06fe1d7c59f8c89066204c4c4f893c9d23371474887b705a613ac0c697438b5a6564cb397429bef0914a11491fb4420db4d108d2b0f1e696c1d08b3f17c234ac1bf865b170e1edc9c28bcb0c0667bcab686cd267a61bc0c285cd123e2234a36891131ea5a846fb5a5b8fca34ac1cb8be8b4ab0e445f459698cc66632690d377127932261698d21191213ac0c685ad32d2247ad1bc18d17a968aed1b8dc0b42369543e5595b866257b29c2c24505a61df43af84e9270957bec7a97ad2a5936060128d80a8470d54a1187c2a84f21bc17742e785ce24d2990c75f32b53a8e3608ea29fdf1c5ca134ea3acc6120421184e29b0301ec09b4d2b8fd634ac1b68be687eb022416443c787ea0f1a6bdc17d038535ce215953a9abf57bc4a64d2b8f1e68845c387b70fca34ac6c194311b021de46af8d7b0b5a68447514d5f9a561e3cd1087e51b0667cc6b984e92862360434a87790cba2e1c3db875f1fde24cc48689572866357a7f7c2cf1d470ddc66f4d2b97c234ac2758b8705a61df43db875f0cb624d444588eb09d616b40c685850d7a242a695da5d170e0b4c3be87e50f6e68843af83771fde3a9473c8d2b286213a419881311d460bc432e95889fdf68841bb837934ba2e1c16987e50ebe1e2c36e869934b650c43518fef07024e4459f4fef8f1615b4169877d1fde4c842a69a2b18d169765ea8b8705a61f94d10875f33e63a9436e869934b70de41bb8c7734ae34bad2cd9332d41695e0989a3ab4ab1d242ca5a538d221ba4d1d4fef8f1615b43db875f1a32307c274854d04863fbad28c1f3111621e41895a4f8b5a6842d26c95b0fa5692e0178192b29f04c447e994e9a0713cc3008d0326d156a64a68947126a239cad45a3f8efa68fad24cbe70fbe2fa2d1fc1f3292e1e5c1895a3d8d2a513648f944d292d68762e299aeae870634ba1835cb29f21b4178591588626452a96c75f2a59340e1fc96cd27c6151a3c7da2106da2e1c68185ad34921ed43c78b589b8724d440086b90b0936de0bb81c29a5b090c371994e9a071f94d1e8be117aa68846819a3f06da36dc274854d072a50cc3ed94310fb236842ec9a4b1b85340ed0e9a4917c21a6436e9a210ebe340c167813134760de4d1e8be117aa31dc63494330fb650c4274854d0fb231542ec9a4b18e9340ed1e8be117aa346469784e90a9a50cc3ed94310fb2340c2ec8d2d34971be4c2f5a4986ee6882d1ec7e517aa6884d249a45347969265f086990dba2f54d10875f348a0ddc6978131059e68ec1bc8c76b48f1b7415995c928f751eca625a45872a67cad21c09d3041690616782f4b47f6884d1ec36d1b8968ee0ee95c93473241417a5a3798824e346cc5a3586da2e1ababc2cf048607741ad975705e968ce9c68b9aa8931deca245a318152064aa24c75f09d2153447e9448b45f1ba4d155a2d91d615fad15c2cf2d560774c755a2986b6689e9bb88feb44b0b5419d8324b4474fa4c855a218fd62f9ad0fc70d086224627f7cfef27096806d009528b43b0e545f459b1886a66c23c7c4eb0ebe0b3cd0881310f1a1e3cccbc513332e0bc2d0dc7d90fb61c543045a1189d604c43af82cf031a68442c286bd0d724e0c1ad5a178262685ad0cc2030649685e4a688cd0a25662632e9988b42b17a45e55a13848a0d6ad08c2cf0ebe23ac4788801119a21bca16851305e20d6c3c886bb1245683e21d986eb23b092415e991caf6b08b4bda5a0d81ee035ad05c103341308b4164598385b6660ad03c3d125196816366933cb407030cc8280a10b356806a11892a85f30be43ac533d89e6180c2ce4dfba67a170c6fd59ffb0de1b34cf7485d8cba1c1c0f9885cb3fb034415259fb8bd653d2cf5c7b7111267aacfcc18d0b5a0662b8ad715179567de04b80e1017167d62a0854509ea0ff2a08c7bb0e2e50420c7c191031e4fdacf9c6030fb567c63029454b3df180c3eb59ed86c61b62cf5d9d11265679e06a84b487c7108c1f15951815265421fbc3f72dd965cec6b842d32e55ad63be96b48b431684cf359e98e1e1a12a84d5090a2562469bd9890aa171d7c1e8950b2d41679e2ee94f4b3cb1a34ae654f189d653c2cf1c3e70cf5656e274995ab3c310ec23f59df8cba1c1421a8916ab831974ae05987afca030acb0c94711ce64ec275894d119a253c45b9961330d654e23f9953090167763688758b35f0b4c3b299aeb3b71064c2c594fb29e0d6acecc18d0b09675e3888684b3ab1d943d899d389d2657ace8c6bb0e7e0d52cd7c4e9335d673e2b09626b39b024426f59cb8ee20cf43d659c98cd20f52ce3c5ab2b6d645e2d59916b38b054419359c38e92166ace0c1a52109) (q (ReplayFast.packedGroup 6 0x4e562d99394897f0f4437385b5097d5af627583d10b52145a25fc4bf312155a61e896bd2b69210e4218882a7cf1ecc169938327cd3a9ec2b95692fe522ee3478bf28ee31dc475387e1117550163f08e6c917722eca029abf0ee22ecca7d99609177501445d9abf0ee21d24cac8bdb352665863f78be4b2b31dc4a029abf32b24e445a25959886a1dc45e185ab0dfe6aac37287b10cb61d6cd608917048a0da45c6589b8d1e255aa02c7711d4f1dcc5fc48bb8ee21dcc45d8bf89d1b1a3c99648bb8ee222ec5e14e2f8b8e50126fcc10709bd22ee3f7989b35561b94d5f877132c23a346fc99f10b820f4471799950dfe130421888b5116623ec45d94af0d1a1a3ccac8ea6b2c31714cb05959aada67a42ec9958b2c36afca7d9aab0ee21d6ccb08ba10dca0f44d61d995116e6b064a787c2b2c31dc45d9589bb5561b943b8875b17420f44c4d85ab031a65845c698e106de2ca2d5fc77117f5626ec9d88ed28da22dcc4d5abd8b8252bca3287c2b1370f44a57872731356aee16483b4b5571dc4d558becb57311042ce5ab78d161a14b7682010d596ad621d859cb2fb1d2ccbe5ab3807600fc28c5ab183e63622d55c7eb35556abe2e49370b55b2e244858b72b5571dcc5f744e18bd213844965aa9872a1f6ad53cb4705662caa734d7a71cd16a9634a868f1d6554860aa81750122023ca90553f884254fad51c8fb295d097612e845eb54312c4d4ec41f07fd6a2e1ca9a1ab02b10acc0a53bb8b621bbc05b93bab50b16ccbe35a8186861eaaa77c5a1026213aca775a79859a1db44995a658d1a52bad28c42b2a79599621d933c9047208c4259664b423025c06559cf84da5bc2ce4c76f0f9566863d185330eb1656e13898b4b23b05dc9d7591985c20d9ac87c0c3018a6414c9895fd0052022409b94a8b1ff41ec0d8914eb16f52bc1e896bca6ff02dc377937ea7f34fe4a4b588d8052022409b509b8d2207cc84d557784a255dabe3c4f10bce53cab7fc18d0b4e1774b7f55e58b625792bd9c41333915d8e12a990eae87039cc5b56a181ca5ecab4ac07b2d2957263c09a64ab830e4cc8e55b58ed256d2ad4c5f5339d52be3b494aeaacf1ba4ae444b9865e12e2aa5c767311952ae01e97c6a8fb10ccb5f540981161ab25cfc6e92b920774a3e490b8fd6242a48fc4c13121242ed3c891f173e242ca0485f92ada54445d18bef17ea57bc5a35409973e242c6959a78921769e44859a9ca70b52ac952915d0362421a485c7e50efa0b4c3db890b2812247c9c2490b973e172c48f87e52d9606141bc93852a96242c1218b2caa971f94446888b28da21bccad96a13509370e1699a51290134ae2fc85cb1a56684436696ba9a571b04b5d4b9f8fd62e7c5ee9a791a5613a45cf8dc32a96656c436937729022f24c7f8b3caa970ddc5ab4d2baa961edc169877d1a562e7c5eb554b973e247c5cc4ea18bfa1f5a5cfc2d30efa1d7caa58dc3123e2e8c48f877d0ebe13ac2d682d32e860e041bf9431031a1edcd278ea10fba1764adb88eb2b822e7a750c71706ee320a6e1c7e517be3a843af877d05a6370caa5c4eb0f6e0634cbd954b32d9370e275891f0ebe1f943be82d30f6e314c1219919031a370a750c91f0fca096cab38df51d425d8ccad887133423a5aab3c7e50efa1edc1ba8379349e34e2a49c5c1335d50265f88bd309d234aa9c2c7e51749406e3af901aa6af10a426e501b8cb6143c1e886e72acd247e3f5891e9a4b13ac2d595a90f861abc358893511d64d5a48fda791a4a406c48f938532b621b49bb948117ba6a2c5a35385a036247c169955d06f21d24d49875f16462f5c09886e30d3268ea80dc7eb0fca2ff4d3c8d25123e1d7c3f285cf2aba0de43a4813117be2fc4596843b0b360614bab4d258f6e247c3be9a4e923f1faca048b6128126a8cd508d25123e2d5c2a9878b350217342b693910b72406c3db8b2f270a2d52692d40916c26a84d51940906f24e4469285f916ad3496ab687db353e1f5c692837f183a348c64386f90566090ca495aa1a8126a82d51d40935464e44d505aa38efa0b4cba18381165d6a863f28b62b53f10ec37885cd34215026a049a798fe2247aa04c7eb2811657e1c08b48a8136a24d4f940932be69e427384e9352639d2d3cda89353e5024d3c85f917b969e63af9a89353e55b4a889a78b2bf5b1c5ee54098ebe1df416987b709d66a840c685ad2e860dfc1c08bd128622d1c5fa951132be1764a045aa189d61d7cc7f85fd2ada69e2d4fda89353b1f945fe5a9b870266bad4cc8eb11e224d4a1686bb06b5370e485888b1b86223ad3cc77d05a61edcd3c5a978b8616b467e5a958b863402d49c5f929f96a462d68e74b51f16b47505a7f812269fad46c1cb04254e161c09384b51717e4a885a898ee65572d43c5db031a56dad42c3771a6514b6028804d0a596a0e27584e91ced6a062e69a0e900b20149b2589188626242d3fc08909bd69f61c08c8cb4f71a545fa5a7997ea2d1c34a9a04a9030b4ca405a77848a0d52bb1cc7306f634a2125c24b0415161e44488e90b0d31463708c50a7571ef433187132755571e0b09762898f131c2484357831a0d5a2c3d5c70b0d66ce37599b2b4eb11042fb859cb4e71b3424054278eba0b4c19881dd2d56509c4455743831a1edc3af84eb2e852586a168961111e200427885e90fa6) (ReplayFast.packedGroup 6 0xd2585ce672f5634543e083070da21d4c33186a332366c5c7f390210fd62c2c7ca86470c8240942ca85b31d3d2c2e5878b0b161a3ad4c8d86d10d86199c0b4970d31ba39bc32290012f160f4480b97191c1203c423e93d504de08847d54e678cc60d0c19d86a33236399a68ac6630a926d9c68a834306766d8a733c8a536c134567338d150a926d9c3e086672e66024c0f49b1c9ccf34542a487550cce1d1cade8e672f2e5ccc182809306ea079a733c6630d466d9c3aa8667064e58cc1c982912e8e333c7eb82b306ea31f268ac7eb0a921d1c68a93d717f5345668a85490cc656f43514d159a2a399c1a19b5c9ccf34542a49b670e8e399c9c098fd27ae6d763f58eb49ccf34cc33185490e8e399c0988f3736a71eac3514d158a926d9c68a9b64b1fb1d54193963307266d4a68ac7550cce074cba0823503d64f34c7e900106d60c9447f9b5d06fe0e4c9bb8d151b6a24f465f5b678e8e1a349eb991ab6bb1d542858f37270204ec4529b5cb6cb15243e08663363a0d0cdb1c8a50d466d8679b87eb364d6c763aa86630e8e1eac3519b1d36bf5c9c9c0813b36bb0c9cb19808f0726501adadc7eb1cdd6d667a1872d1e996d5e23e85d4b6ab3c5c2858fc4b6a708c4a035b518cc66cd60469b34b69f0cd4421960cb5ab198c3329ad4b69b1a8c3a39b40b237198cc8d869936971a3c75d591b8cc6646c75a5b498cce09b41195717ae2e3b8a177c2cf0ed6090c0ee94c5291a0bbada3cfa70cd23ff2da2c6d10d8619942119b4388fe0f82da0c7ab085a52d2d9fc22d07696cf607b82aaaa8b198c3a386a304625512d9dc42d0d4d5516aa286a6b6731d1c3d45b379e063fd41448fbeb66b022c3535b338e220fe43455b3187260ed2d97d7f1365b10a42715b15b62a2f92d95c39b35dd691e1209a46b65310acd725b279a6e04c47375b25b64a18dc31a9342b54b1fc43f79aa51d716c96950863125356c46d888e5eb64734dc69986911a696c862b095dab63f34e40988e70b63b34e43f58d36b6371f947365a49b62e6924d8cc7e917c969263f39a48b62f6c5c3f89b14b62f2f943f78ebeb62b1e3c72f5a238cba1c14d1154418852510272bc5bf30ba16e472b5b138f1e2f92d88c1311a5d6c3e019820707f96c363d193c2b17b1b04c5e5b0b8f1e2ab2a77c5b929dd357e6af87c2a67f1d24d805123a68e448c244933eb61313ccd8046b788821adad83c715086e12ead82c07f00f615bad81c70f3359547e3b7951eaa1f01ec03f8572a1630e5c2ff950ea12f06042b7431ba12e42c4856831b045e082ad7ec1310b866bf2d80c05500b2151aadac5c9099e120a277c4f333b913b60988da712a220bc0da80b1016a06cc4a688cd129e51b43b286eb07a26af4ada95630a32088c20c81d709da13bc0b593e4b5ff0af413d5afd8fa24652cacc3d132b16bee1e89198b5f30a3c9ce559b822a566ac26c05930996bde2ed858086af0b3c1ab545da8ba4fb2d7ac437099e12d2a3cc70728f1653e3da84eb0eda653ad79c23905916bc60989198b5df17f43ed54ff886a5f1ca7f849492c369741da46b78e2a12ea2c3c5e909e225842c3835d12b21adc3e9594589e26512d76c43733756bae20e83feb5d30b3c3b39422a7db1e149f65ae7a6ee5202ceec7bd33ba1672abcc77f0fa5370e3c38dc2aad75aac9b395c8a70f13acab546b1831a55e2230c73d0e661ce439f938688b71184358845ab5cb198c3545ae3929e6b66a369566b5af50c4106428b8e02525c0f9872905156b16a83843b0b9a670aa3cc381290207cca3c828ab4270614d095ac1847a0d42d55c23703cd668e16f825506cd6636bf280bcb0db1d9cc708131129a21bc17b585f83ba3e729f6c70527d95b6e05b81dd211d3aae118832a9c731db409882f49b4f171c37595a09ac3027401a48d98f7a6632407c70507ce1974407935b27de22f4b6d895690a76b1c755854b1d111dce3b8804500860c123b8c77135821dcc46c8e388ee76b043b89ac50ee6214cd6b8d611c5653ec71c4d61b58a67c4d6b885335821dc43b983691b4e242c6b083950fb617e471c4e99872a61b2429dad710a66b043b88e398fe21e3a429c77135826b642a684e9358a6aac3b988531d3238e4a09c5d935513a6674c85f935513a66d668e9891b36b5c46c88529c731c14c2f48d9b58a53ecd609ad909d21dc43bd854d35561dcc1ca9a2530da6b343ed87d903de04f42ec86f9282623644888e3930be2fd271cd9a31c71214e3b887eb35c5098e4298262b5c71dcc5bc836935821dc43b99ae4897f196c25f5ad98ee21fac1b4877135826b643b99ae2b5cb242c5c75ae3971e6b864858b78b5bf242c6525add970a242c5b75adb843e0ae443388411016002c0ef5ad9b58a0e54d6b9ac50ee26b04d6c878f0fb617f43b98bd0b5b31fc43b85ac1b5826b5e3f58770b58b1dc43f59ac4b5ab10841fe54358cb650d2d69c5c908766b4424084d930c96b4621d85c908f16b3e1b483a0b44710d4d115ac58ee66b145fe5acd872a50c2d65c385168d6b265dd85e917716b1e2a9878eb58b1f943b854358dd250d2b52c7492d496b063b98bc4b57f0da45c755ff8a9657fad49c59d0c7a166a12ec6bd04b9665607f96409bbb17142e38ddcabef69ac1fc95712bee0534a065959816e42dac48c2453361615ea4585ab2a55))) (q (ReplayFast.packedGroup 6 0x3e5c01e8f7d0cca067c0d181a11e223eec76696072f0e5f547dc9b651f665e14208971c9997331c65586630cce07cc7588ccb06be0da41b583a71a6a07ac63d81dd1f323dec7ad828303423bacbea8eca998f32ac13e8cc703e60e946654cc78cc6199c1738213074a3ec2655ccc70cc6199c173827d042632ac7d8827d05ce0e82735d70b00f26192665c6631d62199c1b4836b1a6a31ec0f5985e998f32fc16983530cc6199c173827d0426332cd3b888d1222525c74d8ebd1cd6331a74dc37906ee3aea735c6631d62054c3a387ab048a0b4c1a9827d05ce1b443a987630dca508c2cf8e6b0b2a507cbf183a11e8e0c347ec4e6b85ce198c74d85ab1cd53f5e2168fc18cc652d275dc6631d6231ecd8e8d34999f3f647fa879935d210b47f84ccb8cc60b9c665827d199e242c7354ccb8cc6199c173827d04260d4c663c3a11f6132fe0a987470d1a1ea4c8d4cab971607cc65542358f0e1c1c1c0990082a708d41739b590cc6199c1d68e7131ba054cc8d8ccd069a0d2c0f487291f823eb4d588eb082a708d4c6e82e736b239c41d183af075a054c3a987471f7e3f5c7ca8ff520020a0464e8ccb197e0c3cb8c83d11eae32c4bf090270c463324322955d29fa409466885ab198d33363318ccd0d1e332a667cebb1b1e07cc6674e718d961b4c1d683a3054d08d60a987470f4e646c11a90012e66108c0a987470f4e646c1d69718846b054c3a387a732364084ba5823505fe0ddc79b850b36b639c2ba5c15305ce6d64a3a81530e8e1e9cc8d9021082200fc1739b591f7e013c1d683af1fae3e54ba5816b2e396dc631a8ffaae975d2c8105b6f8cca1d1caae83e0b6db6dbc8025617b6da3e2220cd6170832105c8075617ac2e4082b95c6652e556dbe80b86751f6d6db67be86751f296dae20984191ff56d6633186672de56d5edab8e5f0b8a3ab2dabc5bf0b7239c2daacff70cd23e827d2cfa50a163c3ac91ced51db6142c76154ad85fa2292a53c50b1e6d3e8e32c8f949d531da4c91455db6aa3f420a9c6632a7a10acdb0834b2e820eb47d183ad0cc60b9c333823d041e6d843d2953d08563aa41d7834b2e82553420280872e4a6d44b8394170aba0daca56813b06f2195432b978d02a6112ca6e9b69043e1cb48078f8b200a3fe479580ef02d6142cbf441538caa195c30985d5300a590405f85f52f0a6da40148153043e6d64396900f1f160584b8e455db6c21e94331953d08563aa41d7865707465c94da8823d2e0e505c1a586d10da61d54361855d06fa0d9ca53986536ad15761d783ad36c20d2c331953d08565c94da8823d2e0e505c75486130f4a1e2c3a387c12aba229406287f312c6237cdb5872d1e2e15747bf5b6b9f1615747955b699e2e3dfc0cf8f5e9f473e8c3968f98b4fb69f467b4e6b9cd607cc6b74ea987461b2c75486d30cc60b9c333823d041e0eb41535b638cc66942754db610cc60b9c333823d041e0e8c1a597411d526944db14ea985ce198c7548ea51992360c69781f31f623e5c1c081dd1b8a0dac63b5b678cc654f2db2cfb90c6a3df2db1db610f4a0ebcb965b618cc61a8adafc5cb032d6d7642d8264b63b559cd1396aaaee35fdc9cd455daee26c740d58edb0a161572d8ec1ab1da95226a449b11835606847845a23831a688ad74c23b35c908ce3338232b2471b94d5e58fd9d923dfc12f8f7aaf5708c41065489a9123c32bcfc42d35c95e2e1169406aea30eac1925633844208947cc4f239f3a3f641758f22a7af1d1c3d54fc19f3219a47e24eb78cc6199429c83fe9a733e5c3348fb29a2b1d543318667064e0a44b194659aea23dea173c74705ce1a3432c4b0fb2463ada173cd150eaa199c58782e51a720b9c1bc81eb36bd0b9e68a8d39161e0b943aa82e7064e0c949e693812e4d0b9e1738b111a722c3c1728d150e8e0e9c1d2890f2e323afcd8b97470c8a5c8a69ccb0f1a2a0b9c3aa8d39064a0e4c5fe837916922fc4d238b2c9a733454aa24b0f961e2d8c68a98fd0eaa199c3a3837535563f02587cd152f561d5469c837727ae0ec41d28f95064e2c3cbcf53d78cce34e41bc837703d63eac61186cb0da63f5c159825f191a3b8c1c997d5055534e617386cb0da634e41ba8c7f27ae3f5c1598cd107260a9c15594e72faa3eac12f8ee2a7af34543aa8747074a6d241938fc1af2e0c12733c09b27ed38261598cd09a2b0b9c331834306761a8cc8d8d151a7234dc1bc8c23046a3eac3a383ad2e323f5c3f8825f1a5e3b8caae98ce9a2b0d0cc8d86630d460cec11a8341067e0b9c3a986d30eaa1b0c3a383af07460eb47ca90e32e3234541bc827b16226c5cb86863b272e62accee85d49a2b0eb47eb83af1f2a08d47d586c30e8e34543e58e091e6e067c0d58f7931563b8a704c2351f56087c01e86652c0e4e04b9590212ee23d5c80084110c6a0134b8e4d159d6e077463f4b0b8f0a19e232cc90f32350b9e3f78bf11cce3454c7e8b0b0eaa198c3a387ab2a8a10b419289370d4e52d41c982370e8e1eac36f87552f2e0c141738f1f1f826c4439685611fbe5f5c3228f63034e3f8a173c7550e8e5e5c182837f0f561d8c1738b49178e2d8c12285c535d10b9e3d886590cc62e2c6e28cf71b6a15842e281311b761f0c787878509d20b9c4a64d1596161d1c4874b0f8cce19940cf81ab1ef23b8c04e811d0082) (q (ReplayFast.packedGroup 6 0xa461488ed503560ec47c34291af0a3f6c331866701fe55147f38fb3052208b4107942b1fd23454c8d81711ff23e6c0e15545b2b65deaa15d85f2f0a3f6cda48f9f05d66aac0b2803b0cc6199c02b822d041e0c1c68a9545282a220ca15554581fe01043318747080a58bcaa2809520023fe4a599468b0bf013c025985eb5575e147ed822504423f14da48f9eb45f5e147ed866705ca0bac7cf827503d53586333866500823582cafc72b2001646ebc28fdb01be03cc07380ed01e23f147798ed51f0e3f9c04d8fb305260352c2fcef31f66602e1168293280d55162028415081255147fd57df8cc60854114900108561a9aba0c66735560dd4ba05785af0a5f7c7c35785af0a04141d48fe91af63e6e36586431f363ffabefd7df2f0a06ac0d68ed531563ff2befc3af2ef55e161d697171f895d460d381b11ece590476a4d8d8c7a3632ba5c72d1f895ca611e87a536513d1e20287550e9a198c3a38ffb08165d247a357178e5a3fe26c6cfff1fd21b2c6c655218a36198c332851f0a4a3fecd4e8ff69fcf54847f3832f03de1d543a397170f525d4480086631b16210e3478d8683bf0cd442181deae2f198ca5a832f0cc61d1c2169b52ac5f1014db5840d2a8b3adc7fb552186120eac7f4542b866a3f9e7f3878b35d210b43cc8ffa9fcf1e5c8004fad813602f27d5cf672ff66dc27cdc37f1b19025e04b86630cca5f7cc058ff9090a123cc448ff69e8f536c7fb4eb384360c340fa4d8d8fba35be3e88152999b038c0778eee997f1f843f28eb299570d0cdac42e78e8e55143d4415385ce054c6558d6f197e3334ba0868d1b1a3d8c7a38bf106fe1b2c3698b6317220774caf942b165933361738cab06fe32fc6b78f471722657c666866317ee2d8c5f881530d1e3eb27a3c667197e1d54655837f0da60dac0f583671ade054c173874716c62fc459681dd1f36363418583310d1a3cfc5fd93e30f593c8e0298057055d333636586d30cc64e64b1782a6997f198c33382e7197e084c0a98d6f19560da47918f4706ea6aac6664f479ade32ac1c08b90999b33347a34f239956198c33382e7197e084c0a987551ade1d1c1828f231f5e0c3cbcb8f449e471d1c0a98755060a198c33382e7197e084c6b78cab06160c24bcb8f40997f32ac1bf815305ce1b2c36987550cc61d1c7d582a727320c1417386cb19560dfc36982a71ec635bc0a98cbf1fce0c2c7914fab99560dfc0a982e70d961b4c3aa874719960af4157823300a60ec418297d5197e3eac7ca8e6729933de40d08ee29f5b3f9cb93830b27023d5a7d5c6cb0da6198c7b19b4d054d3e661878f449e8f3f9c1848fbe9b1b3e6c7d583091ec63e5a6b7c2e716f532ae1738cab1b12054c3a38f470f521a346b7837906ee0db461a8ce7363a35326b7ccab05ce36441738cab1b121d8c3728f470e8e054c3d487ab0d1a198c6c686cb0da21b0c3328f990fde360c2b08d6f2fba35e4c149abd1ab211e42e286390f8612c44a799931ac53e661738f990fde360a7ccc2e71b121d8c372868d0cc6363436887530d8619942b0863f0c8a35bcbee8d7930521654d5e8d7f1ab216acb53900907ce358a7a3c2e71956363c7a38d9105ce32ac6c4837906ee0db461a8ce7345e35327a3c2e70fd6363a655c66319563e641d28cbf1e8d3e666558153199d3c8eacd8f56999f198c3a39b410f51332e3318667045a083a663cccb1f0532ae7d686d30d9632ac0a982e70e8e331c1548f630f521fac5fd4cc799560b9c7918cab198e54841c783a72e2e1b4c3658cab2992333c0a982e70eaa1d1c1be97d5060a566c7cc8fad17222fc459682d30dca1d8c12198fd0346508ab8bccc72e2d548617386cb0da6198c9cc82a7074e32fca90971786ea2d8aa90c66703d66aac1818f952faa5c5a7d6cccf17f9331e6558fad198e0e3c5c84fad99560b9c791ccbf1e453e667338f65053e3a6a733c0430cce199405181170069331e17286d30d9632aca648ccf05ce1b0c333866506a6399c1be8f992e823d8cd7f82a90082026cb1a80352e0e04ec5fe8767198e5644a16895336ae1b7c3e14cc785ce1d4c3aa818532c6331c0934f99999e054c3a387a9362d3c8e36586d3054e3d8c7fa4e6785ce32ac1728353199e0df436986cb2992054c3a987550d86198c3a38f990f561ea479185690ac2581cba08f63032e1a9ca90812735fe0aa40428e669f3332fc0a986630d463f9c1988bfa9e470b941be86cb0da61b0c3a387ab0f52581cba08f6335fe3c8c15483a72c6a55ccc024f478d463fd275dd37727c132ae6558b48999f0ddc66781531fb22d8c1b682cd0cc63e643c586a332363f9a667ccab1d7632347d6815305ce1b2c3698663199e551ca7b8f63296a0a9a667c15305ce1b2c3698663364634dc7fa8ccf1ec60a9a75dc66706f207ac7d6815305ce0cc4791836d27023d1c1868fb11ec63aea7d6c36d16c60b341988f99874a0e9c333837903d60b9c36586d307423aec3468f6305525f5459698fd1f32371c3b586e903ba68ec0d58eca9f336c745f84f638cc6199c79dc231041d3aee0a987470f52372475a8c7d32366c72758cf411eae19d47a54e9b9eba3cec1868f6299975ca47be4cc7a6d20552655c6630cce0b9c13e82131956331c6658fb11f5a054c7d7822506be0da41b583a71eba3df40b4866703d6) (ReplayFast.packedGroup 6 0x15ba059c18905223c9436887531c9e02cc7fe859b1f36168e1488f25035e3b5473583752ebd02ce2d182911e4a1d1c05997bb2a6e1eaa059c0b3031216347b38e4f05223c9401497911daa06847cdd7171f0d393e1488f251f363e1c0bb8e4f1fef03f40e14fc586ea4e6a727c0b303123f142c682911e4a3e6c7c38ff90b461e2c36886c31daa11f4a69803901da3d2402683b11fd25cbcb038ff7295a175c18184091fb653dcb19815f1c9d3fa61d793d69f8b0a447928f9b1f0e0624368811a9f3706241488f250da21d4c3618f9b1ffa166c23c81af022e5c2476a4f9b9ff2062405982911e4a16347b381a11daa5cd47cd8ffb2e5e5e5cbdd96071fee5d347a494ad00520c0c204815d1fb602f4bc68fc52c665c727cdc5a305223c943a38549082a1eaca6682fd1f364e047a44f9b82d6043c2d28fe928c25d3a2d2c6630cca146c29098291fed168e2d28f870b462f941488f252e6a18d4ba94e7388e2175a2d1c5a30fca054a4b1c4290ae916961488f250cc605dc0e1940f2b06040c08286a91f8a657c7fc45a38d961f642d183a71f0d168e05981890c06198c332860508063fdc2d180b30312180c3028e730b4a2f2c3f6862f12c62f42739c66317c61fb43178bf512c73e6c7fe45a58cc619942018ff70b460a4479297ff1e9214841f38ffb175e05ec2ba8691085a40022d1cbf3179e0f9c5d941898b465c940c487cd05223c94b8b8f870b4a1f04bcb94ad1e923f6c0ae97df12c618d47398ffa92c71d1c5f287f30f56258cb03888105ca0ce2b8bc17731593e7e1d187d88b47168c3a397251ff23fec3188be50f5623de14894ad1e49168e2d183792e4a0a4479286d10d861d1c3e597bb2e2e1744014973b08fa2f949cd9b511f3d168e47b86d10d86174c7fe84790b455c963f897252cee4002ba9cffb08525e72b92c78b36c159de3319758831306240a987e71ec71e3c5de45a59ec623dc2cf8ac330b9168e2d285a2aa8b65e49cd418982a60624d8c4f9fa95a53da0c4c2911e4a0624a569b389ec7174c7fe4e6785225e5c792418991ee02cc1488f250cc65c947b18ffb085a59dc35394b51fb60b9c10a82371f8a3ecc7cf81c503123bcc1419545109b057c1868eb3066e2134441418985223c947338f6703125d4c7a4815f061a604aba9c1152f913d8e1488f250cc61d1c2a487ab2a7a10847b1959d27013d8e2a480b30ea6150c3054e4f85223c9440493d5110a0c1c19c8f6305ca3ecc9c0979491ef23dc7fe85d311ee3ff47278f9b1f0e0a44792970386ee5da27cdc37903723e6c76a973b1f5711c4c674f9b85223c940d08faa9ceb00a4b414e4f85223c943a38e4f295a1e3c5f287ab1ce70ddcb0348f791ee3a3c47b8e5695871b0cb8148f78d86167cb8140b381663ff447b8f67158606a476a4ac39ffe02cc7fe88f71ece15ec36887530b2a0a4479280430d86198c33386651586014c04d97d5300a00d41bc8479022a3d24a908e730a8e1074ba94e739ce616fc73a4ac391ee3d9c1488f250d961b443a98ef31586121425b84bb0202076c28d97971e921504b15817b03863e1a561c2911e4a5e5c47b8f671ffe02cc7fe857b0da21d4c2ca86630cca3d24a908bd5179218542a085471ff210a41fe48f78da21d4c059859505223c9447b8ed529465c2a47bc0b31ffa0a4479298df035e3e1a059cfff05223c940598ac32ff623da561c7550e8e1d4ccee80b31ffe0a44792978f0c463e1a47bc61b1ff502ce7ff8f9b2ef63fec56182911e4a1d4c3aa8747016615e4cee98ab1daa5e1447b8ef2af0b014c7334ac38a3614740ed8ff691ef3ffc331866511ee622c70c8403091e3fda47bcfff090a025c47b85ee83b7198c3329aea81675dec7fd8f9b1ffe0a4479287530cce5e5c2e997851e923d1c2a083791daa0134a9081611fd22b0c73c8c6911c202cca0a821503b6079c7cf577b9f360a4479287530eaa1d1cbfd99dd2ef63e1cbc7d76906ee174abbdc2911e4a5fecbbd8f66af0b11c42e8577b834217442388ed49f373e6c7fc8fff05223c943a987550e8e188430c8f871ff65fecbbd4f9b85223c947cd8f872f0a637c7b3578585223c943a987550e8e0614bbdd9dd2e2d5d4608795210281534e0bb804300aa0454a69974b81ee070ab8bc6d10d865a0c2e985d100520de423e958b27353e6e1488f251f3658be0ae9545af2e3d227cdcfff1ff203c41488f25037a20cc41b881f11be3e6c7fd97bb28570a44792810b022a3d24a90974e9f373fe420a8f9b1fd3155cd63855a9f373ffc1488f250a365484bff8f489937651c7ed42919f365dec64d8ed51f0e06b47fe98ab1ff20a44ba54f9baa8a0a447e2942b1f36551464d8ed501fa1b443a986c31ffa069cba88f6708f20d7c3218595032d3e6eaa28c9b1daa03f436886c31fd236347cd8ffd08f25d42aa2cc9b1daa03f4d1782911f8a5e147ed81650d961b4c3aa83a71fd2560c0e18fe702e205fc7d982a7064a3d247fd828106125e3c0868c93192e21f42a59832993706ac7c383a72f0a0a440d28f6703563e1caa294071f6606c47fe8fc51fb61b2c36987551fd20a9c19282810612325c3ec81530fa21f8c7ff8c9b06da5372a03d5831fcf1b2c36986630cce083ca038fe707266cf2aa2c1b11ffa06ac7c382911f8a50ae32497169fcf1d540e181713105))))) (q (q (q (ReplayFast.packedGroup 6 0x237c06785a311ee326a2d1cf59018e1b2c36886650e8e3b24a4481a931ba3e3c7c6972b26aa52b47c584b51f125f747c187ad09123e543cd8d72819f237c06380970d961b440678f4b31ba5cac9aa84b5103a168cb999797281e184c31e8f47016636322d1c097018e3d2c9aa85a3103a1b44b9586cb096a011c3a987550e9a1d1c31286150c7a2314a6b807f2e65185604b972b31ba231c0d28edb1db2185477048c7812e5cacc6e8f2b1e6a3cb430ac4890c2923167a5881d076205c43aa958302aa0ebc1d38fe7064920769aa98dd0ea614fc31e8e668c331b2c30c46259dae069479345a3812e3d2cb958f6d018e3da424485a32e6518661d387d88c2b147430c8d8c8b473da436880972e561b2c25a98dd1ee21d4c046809130865f2c29f8f770a3a3632265c7530a8640242d1901c819f031c04b86cb0da2198c07e88f7019e4f44a0e84b70bf607c6c3b81c2819f025c46f88f7019e3d9c80240cf91be07c404b86652f0e63743a986d10b363ecc7a48f9b0c2a1024073844b0da223dc36580c7096a1b4c36186630cce1d1c6e697330126503c30984cb0f96533446388c50c4a226440b974707660ea43ec82ab0c22083428d83ef302e58540088795366e033a312ce3d0b6638a230ac6652fba3ecc7a48f9b203a1024073844b0096199c81286150c4a07a47d3803d04465cccbb4940f1e62184c0b3992c8c2b3ecc36888f70d96031c25a86150c4b024cb9946159ee61d4c368859b06d218540c68b7e8c2b409433186671c4a389c34886751c523eecce5820e83e3025c47b8fb30cca07c4c6e97870c4a18542258f49012d18563a9853f0eaa1d1ccee86d10d96031c25a8615200a401c7ed935f2e85185630a900f202214742bd8e168c2b039cbed881d11925d0cbf98615203918963a9853f0da21b2c06384b51ee23da47b68f730a3a18543268e1883e33ddc80588f7202a102407387550e8e1d4ccee86d10d96031c25a8fb30cca6374bc3901f204618947ed881d1192132c22581f09fb7039cb0f41f1a046405480f86250c9a07c27d9c6651f660f847cdc8f71eda03f43a384752022069c79598dd02ee3f6c80b84271f361eacdb04fdb8e523f161d88fca9f67198c24293d109123d9e7b48f4908ea40240d38f2702ee3d9cb994f9b847a5fe4a9b4f67884e403409a8029017a1cac7e34f498cca0f8247bc665084660ea46fc0c7012e1b2c368866311be23dc7a4809d300612dc9e880b31e923c943a98663012e1b2c36880c7013a600c25b93d10a8e3d9c331809727a263747a34f87a04640242928f509ecf1b2c36880c7096e2ea27a4c0971e923d2eda297329c433884a2c945a9e93031c04b86cb0da2198cb9584b727a23d24059c0b3202a12248054f49812e637433193d10ea614fc70f8f471b1a1b2c3eb87e902a5363604b859f1c326dbc6c64f47ae1e3d1c28e851f1e953d1e80385251e9d387e0b895d89b1b198c70d8e1d1c3e1b943b187c3129e51b4b4f48f791be23dc06380970d961b443a986631f263c346c684b71f164f442458f8931ba3e34bbf853f0a3a195470c4f2580aa04746b04d8d8cca108cb9583db1f1e11b46c648df812e237c779c4232e6538de7868f8f1b1b06c476448df91ee025c6c6935511be38dc733d40f2e6538de332863d2e665f7403f9b451ac20474719cf570e4e3d3246fc6d10d96031c25a87530cca04f4b9983e12fba63740468091080a503c22585432f96184cdb794cd1c665aec0a98e3711be3cac80790110a121484b1f48dfa99a039c24484cb118e237c7338ed58e4e4082733c13d02c214842d185570b8a387a71bd4cd1e4e401c80690090a121e54a024e338d961844711d6d7032d373633297dc9b1b025c64dcc9b2e6535ce3318e370d1e38ca64dc4271f2a1c9c7c548f7812e169608b82908b4740947a887950a42597a148d733012204d20f8cdcd0b62388a059c48b091e401204bc5a3012e3d9c14897fb1e49025e04b8ffd0166068c7c340b38b4602cc32581f08b47025c7fe82911e4a16942d18029022e3d9c0d181a91f0e3b54bb481051f89168e04b82911e4a3ff4b418f870b46068c7b345a3812e0a4479296831f0e168c7fe45a5812e07c432b80b283e3025c36186d108f23ff41488f250e8e046c3e584a6812f0a44792979703e23d9c05980971f0e191c7fd86490c7a3ffc6c68f4902c25d4441488e520020ea47ed41f1812e3e1c14898df1e49025e1488f2511ee3d9cbfd8ffb012e10547fc97971e8d025e1488f2511ee3d9cbfd97851de63e6c0dc80b303e23fe431d98ab1ffe3b5404b881911be5e5c6b941f185223c9447b8f672ff63e6c25e82911e4a5e1477980e31ff6399c7a485a505223c94bc28ef3193623740f8881f0006050264dc2911e4a400464d41f18096198c33388dd11c2205c40f9415028a050410a8307001a083c06581f11f6523de7cd80b3285618ec31c8ff901e2513c80088f71fb540067fd8ff9082a02cc30982911e4a1e642ad97971e9216962d287272001513e059861311be5bd2a15c2911e4a5e5c7ff942b1f3606e47a49751105223946b9cfff1e9254847fd80b30c26198c32a8f470ab61e2c3cc87951fb635cc800542b9f3602cc30982911e4a1914bdd8ff9285603c4a274f9b852258bc7924e6b8ea6015402c85429c9f014cad241898852) (q (ReplayFast.packedGroup 6 0x10406f8663085205bc7738e811dda19d4576895f1a2a3bc41868d8482df10a40b7809701c605246b78ef5076e333476a8f030cce09bc77586690082037c02a817512be0254778822d1dda19d40dd88a32f66112c26f41bb838a01c4037884f108a23e40fc81e306621a720b7c0e3029235bc666866704de3bac02086cb0da212ec74997e1008205243338ccd04de038c7758d6f1d2601542428ef5012e3b54781866900e2037c3aa87471dfa06ec1eb8eed045a207404a8ef102de12e477243d7812e0edc33497d9115220fc44e81e307ae0b9428593811dc906ee66684d3075a038c0a48ccd1daa3c0c3a387ad037638f2749c48501c63bd404b8ccd1daa3c0c33487531dce3a4c21484d31dfa150c29081bb1cf13a4e0718ee7012e0edc6668ed51e0619a403880df0cc63a4c77e97490a420fa473e8ac7115219d444e8eed07ae332c116850b1a2a02540bc8ee49d27038c77380970cd2333403780df0cc63a0477697d90cea22bc576884f12be58f47784e8180ae332c4af8d149b9b01b40388dcc9adf025c6668ed501c60524781866704de3bac33480df00b2076c20e8239093635bc0718ccd02923b5420e8eb71dfa3c0c04b8e810a165e5c7724e818cc653347344d6f80821d4c773854112be34547788ccb1dda0c345b9414982921f7624f8238829333340a498ab012e014cb858753317e3c94020809b27ee042cc058ed50cce09bc33185470fba5c346b781ad1e0e3cd47878f111e4e19a433a85251cf935be7408f508fbb333404d80df01b20af4c5a42bb812e0f24daa86751a71052604d8ccd0292508211cc6630cca62220a4c09b199a3b54333826f01be1b2c251849f1de605247bb87dd1ade3fd20a4c667199a09bc04d84850946127c06f81493016025c36586d30eaa198c7ae8f5b1ed25f640e28f770cea22bc3ee83671eca2e2c4278153070a5a020a4c667199a09bc76a809b04721214251849f1de61d543a3875333ba602c03780df012e0f2436586d30cc63a4c7bb87dd06ce054c06a827d029234e43349b552fb23e7433a88af1716213c1c181fa8293127c25180530082026c9fb875317ae17a42ef8bcd17c214fc0a484cf28820aecaf94f77852e0352749c0970cc63cfc75897910cd25dac7494ef3999a602c04b86631f7a3ea480590270cd219d45f54ed588563f0211ccccd0136014c02093f70cce09bc08597911daa602c036807101be025c77980d9090a128c24f82391f7a3ed41db85251b9b37340a042398ea61d5409e81270216333403680df1eee5d3c09f8f47061a613c11c8fe50a4a3f727bbc071104a22ac0d180971eee60047b44f09876e0fa2779c667199a09bc04d805300824fdc08587530eaa04f409397911daa602c037827d052e3c2441381a3109e3d747ad8ef330a93c260858ccd3016014c03680df2e9e04fc28d81db1e120c3c1868feb1fb25f3c11c817928823fc2784c10b1f623ed418597cf1f5e3ee411c984e9de7199c137804100de037c187830d1f3a3f640e2823936c605e40fb80951fea107433a8fea9dab3334c05806d00de037c7d38fbb038a3a0406c827d052e3fcc1878e87b35204fa740c13d00da01c404b84850946127c7c3900902820edc6e6c82511560fa2666c0ef01e233347fd8fcb01363734bc88fd29b9b03bc7fd8ccd00a606b40d18f172e163d7a067c40d2829025e04b98dd012e1994bee80ce91ef199cbc0826f28e9169676a900e85233f9c40e974c819f025c1488665019e1694bc38ee28b4b025c14880cf2e5619941f084750e4e3b62067c8f7019e025c0d581a11e6e16947bc48f7852223dc067809703425cacb9980910e4e3cacb218f6c91ef06ac0674291812e3bcc1484693a7ae6b9220cc23d282d0a4604b86650d860a443689b428523033c04b88f7052203c40778f991f5a3f2a148c09705225ccc046807f26aa373447b80cf008e5c3420c8693159b3dcc0cf8f308d27068c0d68f0888333ffcbd1875308325cc43318f2530ca150cba68379203e391c7a585c51d023a1c56686930d22616280fcfff2eee06b47ed4fffa03a06b47964e478e8e391c3d38e4885233ffcb218290a003198c34c869515d90a46067809711ee373414881a31e950a466e6809711ee3de47b6872b1ebe02f401482909fff61dc04b4dcd9b9a025a7fec76b347521a643482b89ff703bc0748ece9ff314844064fe780a2013c7da4fdb8c2a40227cdc1691fc13e6607897a89e931d543318667041a083c14f83269ccf4084bd8900c9c4b3ebc7cc8fd89ae7597c34a977299371714d4841f18ea61d54cad8126819f033c04b81f11de6326a312c23d277d07c604b8e67012e38940f898dd0d961b443a9866536de18f43eb81531b9a53341f0935529fa14fc2588e1683e31994312940f03e23d241ed4625b1ba199431297dd1ae5189632680f70c4a60146e6809b2c6a5f5406a85f71f363ece1b581969f370af47cd8f678e4e5c62312c6c30da218927a5d0110e4e40927a4c6d10d860414b754eb98c622f9271ed67717c9389e0b881c29c4b3bcc04b4e178cc632fc3f0943b203e409c3ca868f1d713636ba38be49ae73c0c3938ef891bf1b2c1d587d89193405c244900c918f190cb8b48c58cc61d1c32586a32a7a1eaa40ec31f36b1189623f8f488c2b40742908f508b4713a428b40cf812e) (ReplayFast.packedGroup 6 0x228c7d288a12c2a1a7481048a38eaa1d1c18286631ad635b466c82bb2e4d228604b850b358e5ddc6bb4843831203ac07681491f8a3e2a201c18901d603b40a484031f163f2c1d987471146107c0c480ed080603ac7e580e11df2602c7db8f4d1fbe34541868fc1202e22843d487971085228e0c480ed080605247c580eb1f960ecc7eb818901d603b47e580e11df2602cdb688a1831203b40758fcb01c23be4c058fb71e9a025c1e486d10d8611f43318fdf1a2a0c3405a8d568d3b19a46c2440383c6037cc5484028aaf025c1e486691a725c7c1868f3e880710a40c480eb01c2052406f80970792198c7748f7f00a61f7476a980b1efa585c201895f008a3e8c57544039f2a3cf433187471f0634543d4830d0f2e362a0f1c18901d603840768149012e0f2436886c30cc6078c20185570c96076c322863f1e7a3ba47bf8f891f1e3e4c76a980b0a4a1154b0b84811bcd155e07580ed02921b2c7c58fcb0c8240543eb81530fa20eac7f64403812e0f2436886c30aae11f420145578ea6192c31f8ee90fba151a201c55f0ac2025c36586c30e8e3e2c7e586410c8e6ba43eb87cb202e231c0a941e3831203b40a4809707921b443a986c30cc619943a381e30a8615042fe85fb02a608e41fe9ad508fa3e2c80b863d0f96553446341e3831203ac0708149012e078c20188a11146155c79e86430c923d1c34e8f509147025c3318f8d1dfa3f4432186491daa602c7a3901d2c2a11546f348a1812e0f2436586d10d86120426785cf0c9218ec2e48f7f0fae3b540a994cd1c2d155e30980eb01c205240368071012e198c4508ee91efe3e2476a980b076e1484b0b83ed1bce39f445383d111ba155a450c613012e1b2c36887530c8619247a387d70b2a054c34e90231dfe025cd6488a10a165e1479848a1812e2284d6485071ee5100e0f18613031203840768149012e0f2436586d10d8611f47c58f4d200a3be48078521114618f480a84b10805228e807809720221a7622a85071ba5100e03880df114254747b641e38c26062407080ed00e2025c1e486d10d86198c33281db3052100c23e8f4d1df2403c80b84ab202a147c4508f6d2f0a3cac2858e468313052476481891dae078c25c8ed901ce1a7476044b98c9612e234ec1891dae078c34e861302923b24038809707921b2c36886c30cc619943a387dd08fa3b640798ecf1146107c32383ff0fae1f2c2b0815335d23b8c463d767197d228e04b83c90da21b0c3ee847d1dc23b143a986630cca3b6c2a0851f30523b8c4508ec72f0a648c72348a18a3e025c08795c7179a0f445cb469d82923b2404b83c90da21b0cb97863d0c863b6c2408edd1db2113c2838b948973076c1ebc41d2e91078e0c48ed70cc619940f18ee10972076c1eb84028973062476b81e31dc25cbc0a48ec90cc61994a0783fd2e920f5e2558ed901ce3b020f1c1891dae052476480df0ea617640f198a90a81078e3aa874d0cc61d1ca0794da83133b1404b875307ca0edc0f18ec3021a06242ec85250a8e0f5c25c869d1d82123c6e6469d8a4a025c1db80df2a3a12146e644b98a4a176404b83b70ea61d543a399dd1b9a2f2c2ee8bc887af176476181491d92025c36586d10ea60f5c32387d70b2a3b740a9850d35910f5e29280970792648c5dc418983c6025c1db8ec502923b2403683c91dc2062476083d71db203cc767980b1d9a1a7425c86130c7a190476e99231db6113c29088a08d3b3b0c762809707921d543a3817d02fe6d247688d1532463b2c18282eb2f2512e60a48ec901be070a1ebcee102923b240c48ec101be190c25198a907ca1d4c2a186190c1d062677081e31d86025c76281491d920f2436886c301ce039476c8ecf0c863b54771818909720f5c2408edd0d3a19a4da48eca8d3b025c2868e5b0b7a376225cced51dc63b0c3aa8747012205f40bf974936923b4418287ad1db6347476543d782923b2406f97ca8313039c76c8ee102923b24321851b0a423b6c0bf818883c73b140a48ec902ee0f5c28d85250a423b8476d864103c63b0407381891db1078e28d81491d92037c36887532f0a078c76c84b901e6166c76788df0c150f5e04b83b71d8a0f2436886c307ae11f476c80e71d825e14763810f0d3a3b842438dcc8d3b039c76080f31d9e602c76681491d923b1403680df012e12e476e9899089e3b6c32083b31da23454315830d1aa512e60bb97ca87af052476484b91d82039476783d71daa3b8c76083e50d961b443a986630bb2123c2a384bb1c361a3c70e44b982923b240bb8097076e0f9476280df0ea61d543a397851d8e043c6e6848509723b842a399dd3092025c1e486d10d86120476e97ef0af63b6c2838e40897305dcc2343d7918e3b820fcd6752e9d078e3ee8ed70a3614942908ee11db618fc214969a829305240748ccd01c63b04c058ecd2f123b5477187dd1dae19d404b9b491d9619a43318bea82df3b1c0cf8ec2829333340a48fad1f3105263338ccd04de038c04b87471daa05247818eeb0cd235bc0b78efd03c607e440e87ad1de21e6c5f641f99dfa3bd43a98ee70a8614845e641e381c605240b78efd1ade3bd404b8ccd1daa3c0c333826f1dd619a433187471dda19d40f187a71d5d078e76a87951e0506ee3cd8eae82df038c0a48d6f1dea025c6668ed51e06199c1378eeb0cd2))) (q (ReplayFast.packedGroup 6 0x8b414982c909360f4c9dc804f23aa012c87082931ea63d54b39849b0d06538424f872723dd126e02791d500964384149822d01f20b24b3986f50e4e47bc201c41d07db127c26f43d385260a64bda868329c10ece14182b88757581c3b897f48577592409a426f8f0e681204cc39535dd01b62eb9ab50ba5006600c932b09124c9200cc48f09164c8a009c14900323cf4009806d013209bc7738053300a5f541bc82bb1e8603cc7a6847130e23d4215dc6630e8e08ec1d997d336a509be00c80e701ca3d3476a8f42813301b40a480191e7a004c04c8f4d01ce03cc7738f432faa0de47ab86630e8e0ecc3d481bbb54a38f204cc06d0292006479e8013013211c4afe818986f2175a04cc0191ea201b4038c6c30e8e0622036c14900323cf400980df0da21d4c038806d1eae026425c86430c92192c1eb8f470b2a3d4464d8e468133006406f801302923cf4038806d1c6501c604b83c90da21b0c3a383792ede03142e7847880db052400c8f3d012e0f2436887530d8601b432386410c963d4423c8595094d01b60a480191e7a004c04b83c90d961b443a986c30cc619941198f4d01ce3b9cc0284790c7a1504c1484b12c69006636887530d861d1c00c807100da026425c86432ede192432585951e8e06ec119c42b118906ee3a387530f56150cba38e491936132a0c4c7cb30e1026600980710132633c23897d5031206ec06f939b0d9661f40f1c6c30e8e1f2c0f84189802601c404c98cf08e2037c9cd802930ca01b400c866704de3b5468a8ccb31520f5cb4181db0d3a237474d8fe3034e3c7a04cc01901be62a403883d703b6078c04b837900da0064009827104ea06240f88fd3203a402407286151dfe601422582330a1602647984233812e612cbe841f19cae6174747418987ae076c3a386d10eaa046ca03940f2b060ca434983a70f5606220f1c37900e239cc00941bb9fa6039477f40718032004c03880df012e0f2436887530d8611e4afe98052c820de42cd84a72022039c77f40718032004c06f86d10ea601c4afe964106f2175cd4985d480e300641d8807083131a7445088a31c4901c603880190026037c36586d10ea61d543a686630e8e01bc0c497d5024e0de4b1a81bb0ba6070ca07858d02fe5a54a6d84b08377025c1e486c335a23eca038c0190026037c03880c980524e6c04cc3752ed101c60c483b100df5e6c77780e71f9501b61d78019802605240dd814903e23d6408781e3002601b4038806f01be025c3a98755003200940148127017e4e6cbc8844b1f1e02647bf80e51dd21f747c483b704ea3dec064842b04663df40e286251f06331c15d967f04fa21f444d9783066e0f4c26785b70f1d0aee0a4801303c607c47ac810f00321d4c3aa812701be00a49cd80991efe039477482751ef6009406482331efa07143ee8f8904b601bc7c18cc71d6659fc427883d104e5834c6582e52c0e3e32064c149012e0f247d180c8846710ac11893bf1e9103260a480130ea61b4401497910b363e3c2e285b31ca1026601480bc803305247ac80130082037c04b83c90cce062477480e501323dfc1378ed51ef63e8c064801900b2076c20e83d712be34546638b728193199c137809707923b547d18f5900821b2c332805719965e2c01a9603171206345eb827130fa633a00cc09702923e241db8f9500ba01bc01f8f7d2c2e071400c87f711622124bec80c903ed07c60098149012e0f24331866703e23e2c1198d610312015c02c8ee901ca3dfc1378ed51f46585c57642338292004c1198ee901ca656c7bf4233812e052400981f11f1662ac7c781171e1a14343a981e30da21f74c5f8f891f2616542a385250b6639020f8c013029207c20f1c0130292078c1198f8b03e3039c0798ee91efe0624bc281f08467004c06f81e330ca0de40a4809707921d543a398ab1f1e0aec08b8f0d0a1a08cc73282751f465ca418297111a250aee0a486631ac2062403f805700b22c14774961701ca3f047bf41e38026052404b83c90d86199c3a381e30576062477480e51efe09bc76a8fa317de0de4c6784710f950bfe24d82388577078c0a4801301be1d4c3aa8029024e4e6cbc883791f1e08cc1ba96068467025c7c683d70a0e076c72585211f11078e0a4801303773e2c07380f31dd23eb47bf41898082199c3328e4e8027062407581e30806210c1eb81db00263f1c7a180eb1fa214840a48f7f01be36dc07580e11dde037c04b83c91e2e15740d280b51ebe5f44242951c8027210c20183d703b60624070814901be025c1e486631daa06ec009830719960ecc79e8ee91f1a3e547be96171f120c3c2908f851cfa0a5c32c954905fe5222009c1bb031203840a4801330160ecc77440138376210c76a840307ae076c0a4806d00e201bc04b823307663e347be96171f120edc29083ed306222bc00997c2846706ec0a483b31e7906ee421840303c605240dd8d1519963b543a387ad07ae076cda497470cc6361c6c58d770576399a0ddcd1519963b543a387ad07ae076c66388c7037608ccba38be50aae0c3418583ab1f61155e1bc8663354a3d5a0ddc7470f5a198c46e8f4f1eae3ac42ab81ba91bb1d1c3d688a31141231e68a8ccb07563892451c09707920c347da8fbf1a7214843cd8e7e87af1d4c1eb854291433f841868fb88d3b025c3a387ad0cc6) (q (ReplayFast.packedGroup 6 0x22c44f68377271a28ca01bc9bb053200dc041808515e2292c201836906e60d4451689e70662010c02080b70262410a01bc037053322c455c4037810a020c0408087006e228c1bb88af0086011c14c8a2515a204c41e8883d0d5a467214cc69d0eee1ecc00e801b118a28b4d27829914dd231604280830102021c01b886311d62334476946d0ebe0f44373952d0cd65af434681312cae28ba457caf114662b5c3b483d109d6218c2d488eb119a578a451c8af0b86228a458c7e50d3922be34e85cb0fd26c4a451c37706f20104023889b138e6564516489b8086011c44d88a187a26bc244dc0430082279c05b8131209921a61e881dd257d219634c8a2c90930134a934843ac060b642b8820926a12106b899360907b1a6456847f7841252d224dc49b09011f7632d94528f5b456484181a5240d1e7631c87d68d3b4e442ae4693a4b24a7c33492888d075c042c04625a2b667049044615957a66f457d8a3b0eda010c02281dd271a2a64c478ae70b7245a42e68ad90b6e0db453c45b7831a5d5a2b1c04300820114826825f22d115760438085010602044df455787a202dc85044dda9724a9a256c4810906126e21b84e288d705a48c4441b94aa242c53a44039496242c53743ed8ed254321e9c3fd0a8d0e7e3e8904486e3595c10487a506550306a3d956680bb1f94584405b89823a3201bc05d012a17641cf97f72ff2016c4df87b308062654060803702a2266c2f1878109d226941e9898b13560f441f6965706e21a344bd94af05aa51ac3b9946d136a0cbc4a0854d0f390fb64d5899b0042011c1ff89af0d4e0fb21b8c65b0182595c104868d295e23fc47e82cb059e0cb41cc8984806f26540608969006e4da42b8936d030a26bc2cf83711376526c1e9898b0dd61f0c4a7946d083625ec27689aa883751ac4da952d13550dc69b693690b9a0de44c589ab12da064c9c6837112f5100e4c789950bda266c2f289a50bb2106c4dd85cb2796064c2f6899b09e617642f289a50b961654368840312f65b1c4c5804307326bf220dc0c10bca26942f6899b2d8e262c3de85c10dd6106cb018361030a1f0c4a7895128da20bc235897b0ee251accb489b5135654b44d7446b8b8204c40da80b706d625b220dc5ed133617640c987c109e60104022859d0d8e1b5c368840335fe0df2201c77105aa23621f6c68f264e14948f343d38082011cada405b80b617641cf805d012a26fc150c7e11375016e2ec839f00ba02544d0805b137e177c2f589a5131e017404a97f92fee0a644d085d90ae21ed41cf89bf132a26bc4c289ab09d6030432e877f04ee25ec16788fd11fe54640e5898b2a5a26d214cc1952c0509de16a833b0ee5072e2b095c281831d7c3b689b528d625ea02ec5d9073e01744df406380ae014c36b86cd055d017602e806300ef267c2f6899080c7016402a85d90a8e13cc4c885eb1345017602c805300aa17649bc844100ba268c2ef89a7317601863f289b680bb267c2f489a280b726fc4d085e9133501261db8077116259141f440178cd2005cbd94009809e012cb3991d521c2072c004805b20b2017402494e70016473c8fb805f23b6097c4f483d30cd247bc23591e480bf03e4d04404980964384b39804923de03ec201405d809e4754b39800b23ee017420e83d323dd01760e586f500964384b39804923de03ec1f64049ace6013c02491d480b7002402590e1009e4754b399783093e47bc024c4ad001708c421086810d4d002602590e100120a8482c40098012096c02590e1009e475414991db04be018a004c1cb00964384004905901ea026c13c82990181002602d83070096438402791d50526476c13e81cb0016002402e805f00c20ae443388651102210440980b9009244cc0d591cb075e47849d6969305ca473c13b96f0809359cc20d844b009e475402d81fd0412080c02590e10092010c24d91ef01f6127c04a84dd07fa10042b1802d2c1d126e20d844b08a258ec8f2441b883a106c8f7845123c90a86c028299809e475402590e10526476c0e586c90d823d547a996550e5a47ba031d4e7239d016e2ab82a104b6013c8ea82992732473c02590e10526476c13e805b00ba017c031855d0936472a2aec6130542072c13c90590dea096c02791d505324e648e7804b21c20a4c8ed827d00b6017402f806335b60b940d081ab237e44cc9d797fb012202248f984e50c6647ba2abc2a104b6012c870804f23aa0a4c8ed827d00ba017c0308557239621a40de45578542096c02791d505324e648e7804b21c20a4c8ed827d00b6017402f806309370dd41d79adb23c20bacbb491328543013c8ea82992732473c02590e10526476c4b7825f2faa416214cd673009e475434091f700964384149872923b5072e02590e1009e4754b398f551ea6126c07d91ef03960a6c15080d10db20f0c25641cb8096438424d80fb23de022c02791d52ce6072c2ab82108397072c02590e10936022c046804f23aa59cc7aa8f5305326c3c10693bd014e03720e5c04b21c2126c07d91ef0116013c8ea9673039608342abc681095b0f4c8fb449b8096438402791d52ce63d547a9849b0aae12b49ce43d387a61cac8ed455781b200b401580a5014e4ef4cd283fc8937012c870804f23aa59cc7aa8f530536630414c80d687a7012c870804f23aa59cc7aa8f5301f2) (ReplayFast.packedGroup 6 0x1ab4164805d13ea28cc47c886512810176040808700b6139404286ad00b6020c04385770a12017434c8ab9152a4e344f6405d80860104022804705d24b048b69091258a114402e450980b6020c0408085010e2bc43f88ade85d307744f689d705d22742226c2a1089a2c3402d87f115cd11361bb82a10c2a0de44f9432183e64fb2143c0192222444c243910e80b726ac143988f0ede0a840408021010a021c02d8abd150234aca7d83211536137c55a83fd0d4e13043479b2126760f9c552405b93560a1cc4782a1006e0204042805b14222a641bc89f305920acc226405b93560a1cc47876f006e02140438d2b29f60c8435387a70a9214242ec855700b627f4a788a008aaf29eca788a9c80b7021404382870ede34ac19086a70102623ca7d84df1356011c386855715122b541e8805a864353ec01b801d003e0084043870f2ada50c42fe84fd07f64e8cb7683210d15155e27582871356623c3b78085010e1a9c3d39b210a9214242ec94f115064d745494509a9ee13be1d187da850f0a1c1508085010602040438afd09de2a443568af1006e281c02083790592279c4d082b3016e2bac34a90aa89df0a1c1508085010602040438afd1a562b4401b8a070086173cd448379156628b416489e70b5a04c41599180850f0a8401b8081008602140438287142228346958a010d5a13bc4fe85cf35120de44ff89f50592270c2d681310ac64602277c037054228446958a0113fe1a6436e8043008e64a4c5b83d1034a4672143c379050e0a845868d2b15ae2ae42d68085010e1ab401b8081008a011c16489ed0566113454a85cf12824bc433492b0889b01040238556850f0a1c2269a8906f2287c34c9a4713ad11361bc828715020a1c4eb86e706da0a1c32d8241136a298438086be850f0a1c1508043008e021404386ad0d3211344b7919d06ee66f2226c2a100860ddc14c85cf337a1d7456c428786ee1a741e886e7089600dc04080430082006c00f8047010a021c35685031be617f406c84df2ada083434c94af233a400c85c9115265a4b6c47f84ef089a0a1cc424503810a021c35683d1010615cc3bb869905d30f440218045008e4cbc8ce92c12006140c284878d05d2406a3bbc04710ca28842a6932e8d3b34ac0418085010e1ab43bb85730d3a219450d8a251442173c9a747778bfa1f5c4c586cd0d82010402385cf09011a7604280870d5a34ac021869d15062b0434c81310b9e1d762d691b48d3b021c0418573010a1ab401b8041003e0084023877b0a9a271c37885cf325612041fd86cd356e1bc402380410b9e120436687d90eba0db41bc8395130a1edc48582cf0eee293c34e9a52938f010c02e8699236126d61508abd1a562aaa35fc7b50d7d268601b801f0042021cb61870f2ada17f41fd9ab692df0a8454c83d1157925a6ab685fd07f525060218041215646140d89304913710d49f485a0900b077440296aa85431f8401b87e50fd20a845078a0d140a0de41bb988f140e270c4fa89ff271a27f2150c2a112820ddc44d495585a632224a0c037010202141bc82c891371fa43f2894106f21fa43f28043008e27b44f389c713c6623c36e876b13ae274409885c307a2226c8bd85cb0e521cb4a3e89de9283010c02282b312822b7451481dd22c204c45564941808601144a08af1146607748b08131157125060208047311e25044aa81dd143e155c50d4955808601045168ab3152204c405b90409283010c02080452116458405b805d80ba2a0247cc2b3138d237e22992ee91bb04c499048c786ea0da44e648c5859a1f7234ec131142513be0988a2e80bb04c450d4037806e1f8434e403793760db44ca869d0f6600dc5378a750cb61da41bc8377139a285c0ee88c5147a1e0c1668131271a0bd452d886d053223f42758a66806f265401b8043008201140238085010e13bc4638a5528d628dc09888dd13e20924ae09aff15ee1a9c37a805d152e0f448ce48dd84b60df2463c4ef06f2231c46289c8918f13bc1bb8995118a292c509876902624e342db8a3f05322912462c0370ede007404280872b860e4c48786a7181e591c1b848af8eda1ba4d2b483d8ee20d2c3d444ef89de0ddc4dd44ef8d3a0e0c41e8307003a007c17184ef13ce090c3f4837d132a00dc0418081010a021c5168add311e2a441ac85c315a6172c44d44ef806e1a7427788af118a27c4c4787e913c523164ca87690cb61a741c187830486636c9f3888d09d6215c4628a3705322892462c243363a1ca4a6248af8706286c4e8824331b66c74394888d1147215ca6244ef8d3a1bf41c18995006e0f44451876f09de23fc42894af115e271c12188b18e526532277c9950ed2196c169869d07061e0c3d9895526ee23f43e998db2b2213a427585d9030a276c27789de915f00dc4ca83d10086011ca57868d0262463c1d194f6914727c451b98db344e4d8241ec37913750176346868f2cae2c0a01bc69d006e1f7c4da4037806e0174458837913d91dde14c89df349e273202ec05d0d3900de34e803700b9100e3c193e685331bc40208047080500de01b869d0f660104023829915662bc454887770de20ddc516836d14de693c56884038876173424042999162010c020804515722a543b48377146607741b68a73026216dcbab903d15ae06a42e69168806f26ec14c803706f2)))) (q (q (ReplayFast.packedGroup 6 0x1dbcab240438a321cd42884041803202544af823b0f5100de98c90b308a24c52010c5b31be1007e3b285ab2a56645a00ec24334aa520200cc2a10032007413b8043003e29e41698a56803f006402182cb0ee60eb41d18085006e007c13b820b00b6008400e8041008a021ca1886a9008e0b4c4fd8a73118e2e2c34881f321364aac12f92ce808f016c00c827714a21fac34e4043803209dc02d869d00421d8c372801d054200dc0218a7913f628f453980810f86253c48898f51716011c3f68a6a8103007434e85c514c1010e00c837500b61a7401087630dca0ba4021942301021fac55c40818b8a1a72021c03700b61a74021801904ee016c34e83810fd6294202dc05b003251ac34e80210ec61b94150803728de0b2c1ba82e901062844a4c8080810700641a5946b0ee200dc041801f010a021cace87a90d4e639c02396512ad90206a4e942280b700744c24021803a29bc010869d00321dc41508083010202140438afd04ee292ca4082d307022234445891110f2016c578834b0f521a9c02387ef15bd016e00c827714960a8404280830102021c57e869d0fda68fc56e8aeb008f5b0c2ae4021806e281a00ec3690031006e87d828324cd006600d80191315006e00e85090a06006a00ec50900b60e541c8801d00422c2420d8aba8043142400e839100421fac5394021808e0074010837f0a12140c4bd80d90fde1fac5f2855d15fd011e00e803700b6010c507401d806e016c00e804710ca283a023c01d0032016c0238a970fde2a32023c081010e140c00e84e312f60084166850907220dfc02d8041008e120c2cf89bb12f61b7c17687ef14d50bb63b38df6803b0084284839106fe140c2ae801d0eba25ec16682ed17162ad456487b7127a13a43c4888b0fba2baa176c05b137607cc3c3870112f60b3428187b10ece036452e8a6114c613a4cf140d9927a0174446872932cd00862848391072a0dfc281897b00b600dc52a89f7147a0b3c49e87ef0fd6222c5248a510aba00745208a4f33aa290a00dc0810082011c04387db0fb21b043669687090218ec27140198032140c4c740198102021c281844b09be006426080210035010e3f58a0c804300dc50383d113fd006e284897b008601140238085010e4af48cb82eb26160e8c00d94310d4d006e284804712f6011495e8043232e0bac98583a30a064cb4a188037003e00840238085010e08341fe8a0925b219d49914019803225b41768081006e021400c82c9010e140c22584df0a12006c06c80212ada0ff4260831b05664bec24792f486370104022903321fa097c88242ed898217640408037010a0064164870d010e140c22584df12f6011c249831b12da09041598fcd1f9264544a792ef008a020404385030896137c957897b008645fc176805b08ae11543e189ba863700dc0218041003e0114824908d214a0bac14282830635124e0408037010a0064164870d0862021c281844b09be006c06c897b00b6010c0208045008e444481990fd21ae1ddc882849308ae097c17688bd2b6627c200cc70d0862020404385030896137c00d803701b225ec02d80430082011402384c100323bec888903321fa435c77b877708ae0bac176910b09de176424988bd0ffa4d6c3e1824506d629d2277c4ef0a1100662608081010e140c22584df0a12008402388f92ada0ff400c89ab07a2265247cc081010e140c22584df0a12016c010808513761fbc4d285fd0aba0fec4cd89ab135e1a9c1f3868f26751dde020804722221154819450980b60a8458888f90542016c5888abd0a1217043bb8a988a130a842818aa10a12253c55e88b700b62c4436f877715321304cdf8afa92d31a343974777854214244a788570a062a8401b8a1112f6020c0408041008e02140438afd0eee2b6421d85c909021bd44f98941856663da3bbc65b0542016c58886df0f6200dc5088435312250d43bb8a788a130a844bd850915791dde1b589f28a130a8402d8b110dbe1d9c28487c28a071ddc28148f98fde2b9a432c7ef14091f1638a844c8eef1a74a7d87ef13491d7601b89748d3b016c4dd45638f0e640200ed4fb010e00842ae83fd0106007404c85fd0ac25b8a2aec037003e00840439acd12d2639a2a9d6ab03ba3aea284c05b05421714588450385421572256c4ad0c6218d48ab44ada34a18dc8ac444d872a1f6202dc37700b50a660d5819f20c50176122947880b70db41bc805d0ede016c1bf83a30f521a344bd898513566c744b6405b889a1dbc1b6805b0f72020c00e801f010a021c3ed94310fb21a9c365890f0f4e0b8c9e1856e80bb016c041808706f215dc1b68043008a01745378a6b14c229cc50b91671399017622684ad00ba28b45198a1f144a242c14c8a1314366914281405d895a016c041808706f201742cf857706da007400d85630aa6064c28446158d32691a2a9c05b36162654098805b0106020402180410aa6412c0d081c322b1158e5788ab913da2b5c9c6829915291426167837905d2016c04180870aee010c1ad888f105e142409881b322866b1c2abc63517c914265598ab934d2275a256c37900b6142425687f1361512b65788ab913da344409885b685d300dc1228243138501761bc82e90f8a142402d80810082011c04384ad00b9142602d8a330fe228a2174c0370102021404387cb0de2) (q (ReplayFast.packedGroup 6 0x28740358a148e8300e401e803b0e821d8c4ea8a5f0dc6090c0c6826532d606d23b1c03d007e00ec275876d0a2e234c43a82f5059e260a3a0c039007a27745328aa90dc6090c3b68265092e215239dc03d007e1b945484735905e241a337c10109bd16be04e81928a2b69fc32742e991820ba224bc03d00761d0222fc6e5152e28da035c0390076063439a882b036901a63b4987880cf03fc1644065aa261452003c9a9135a19bc4c486e700ca2c1c3b18a93120e234400389b3156d001e373866f160e2a4c48388d1117223fc46a87630c2600e401f8ab70b82117c54a86b5000d01964c489ad1332264c3738a93120e22e42d788fb129a234447f88d50ec6184c01c803f092e117c54a86b5000e2a8cad68da71439001e032806700d601a401f803b3566145c2ad873b11c2001c3478676892f167c2e08aa315521584a6885f52d9e125c32649938ec61b9c549890711a226cc4c945af807200fc21985af08bd26ce01f803b0b82168a4c4c9ad0cde26cc4c489b8933319bc4dc49899312264c37287631526241c46888fb129a00fc01d8a2b2d8e26642e285a2945728ac01f803b0b8a56842d18abf2b5a288a515c5ab153527ee2fa865093d700f401d9a408cdf00e401e803f0cde2bbc1bb837914620db44f5936114e21ba4484824336b919be51c866f159e19bc4fd8379150e0ddc5154a87956210cc01c803f0b521db454d88cf119622dc473845f0dde0db4cbd89ca93f7623c547466f86f2623c33786e70dd2273a337ca3906f200e401e8a870cde27744fd89d48cdf2a1c51c803d0cde1ffc554466f807200fcaf288b511f619ba543ca3906f2623c54389cf00760ddc1b68a190b6e296251cc379311e00ec2e58d2b06ee672436d836d153a28e452c8a1915422a3a54ec03d007627144f289cb0ed60b3cd1c8670947300ec54f8a9d14722be4550c68f059e281a54fc7030f66197401e8a9d04864d9442a885111f64ddc48c84310cde28ac54f82cf33026662337c03d007e1a3c3374a9d942a29b49c68a5e8ce300f401f876b0ce120ae41684eb119a667a39ac7370e6a00e401d818d036a5d144154a9b89d6667a54cd48d04c91d06466886f333e1d0417a4a97a8ca2a4a54ac039007e652a549c03d007e2a463b18670951b4fd422f401980325102544c01930992a0e00c93fe95030064afb43f780320fda53dc019330529e600c939694eb0064c4e4a7380325f9a537c019271129ae00c972294cf0064b864a6380325b72530c0192c59297600c94d494b70064a8a42c780320b1a52bc019296d0d1e00c834694ab0064a2f4a5180324d4a527c0192819292e00c9400949300649fb4a45803239ea521c0192761290600c93a6806b006401a40958032025251fc1611ff1237e51f88df25f2114497848df88aa237a51fd0a7214a113c8504a3d843208949684a3b880e012251bc763292128ce108958504621eba517c65b0ed60b344994a2d8e2e1c3c1064a2992866b5a512c019085250ba510c15f027d287e0c6939494371ec46924a178f6a4e1a1d9c0e50765005e11180168b6f1dac2db480584862012176c2cf05d9213610d884c94271f84d8d4a118bce53fa2c3c7810b0d1ace37399be84bb1acc12e44e18f021382507c7b5312128363b2985694131714d474a078dd23ff22b1c3810ac5257e2dc895e940b1d3c18d42e989820ba2500c7bf2aed030612180c093ff12f47b349fd8ebe567a4fdc6e72ad127de1c08dc293831db44e049f581f660da4f9c4071e110206221808080bf0a4c02f48438732210a10bc21730a927c630196268d6f181435b49ed81c268424c5c39713151dd63b887748013013400449e98c066c224f3c7712e7d278e0bc817b0f5d143e3b4850e93bf1edc696424f8e32093a4edc7b12a95275e10f94aa93a31b3475149cd8b625782263c6ff098d27262d69a86938f1ec4cd949c38ed62e7a4e0c2cf2bd926ee3b695ec936b1dacbab49af8f6a693a4d5c7b5336126963b096b493430584c61499b807e5fa24cad767012d263e2e29562931709247f749858606673a4bdc2252e3925d618f954092df056c086852500225df24b6cf6317c91aee35e86bb0f6a13ac9c39a2c92bf1db4b00418f8032063ca0f48f98fc22b8a463c7ef162522fe4e088bd8fd2269a435c21910d60eca432c7490a852026842929b0fdb114494647778de2582a3b9c52122411d768f5848923dd1c36267951709666324b3146a990c65b04a57432386461d62182c77106090c6618c9ac717ca152c5e74319977a2ee42a88bc282e705ccbe083192d22053a34ed439095e624a21ec01927a610f2348c0192715157600c98148043008474e85b11c0d00862e380208023206c45580cd00220fa228cc16505d60cca288c21f05026152284c03901da20221a2c3450649140e046808b0d5513be3bd86ff07ce1a5433b88bf0921124e19595bf064d115e5dd85c517b9106e2f68bc8878f103c20b9326875700ec01c903a863705ec1d542e988621bfc24842a181464e3a13bc21b061a0cdcc08814484c30a1414192d684a7441c88182812219093637182410566098206cc0e501d640d2069c6f5049a02ec13d40ad80321d5cd8083c70069021e5f48b7107062e1a042c03d2bad020e0b081408103094c06980ac80b713242608da0808f42d4c9892ee808b) (ReplayFast.packedGroup 6 0x170c1e8804295cb562471c426f859a09ba571cb2315bf0b3c275818d2e8a1772568c37715a12b763f48cf295b71fa45ac497b82d225ea00eccff19ea34cc05b93910fb20e546458ce10566007256cc2cf19112b5e274998f0b452b563f48c2e95a70de458d4ad186f22c5a567c7e9183d2b2609889b49583342437e84e08aa70b3c2a94abf8fd2317a55ec37914ee305a55dc7010dfe1bec65a4ab981f655241c78196956f13542698094956b1b1c360805300b212ea559c7690eda34ca558da1517a925566788c1d19fa33744aa8c86955b106c5d5466d8ed219b2555da2b1b5d2aa66148383187529b65368c26954b380c1c18d5485df0d4c5e3838305dd2a8e65483871a8d092e1258cd29543023404982c880b7016c6cc84c51b252a7e9c68b88953b2a743968729248d2a769108727244d2a6e1c18c92952f1ca497d4a958fd236722efc7e91b5d0bbe69f8d6b18520bbc66c45db8bbe2f7c2ed8bd28bbf178c2ef8bc895271b243608f2293d7300c1c38c2493cb27944f54a91952237146c1838119912a465488ca7070e3512548c3850706325a545ca8b16662a3c64b87e919392a3e1c18b4895172a1c545838717212a2e6a687e91a892a1e1c2838116f52a06121826583ba4f84ab38265140d29feb7881ed05820a9a536c383070229b2189c783062529de534836d16fa5aac9bb82cf0dc61dbca988b9c94e31ba4a984a6d98a64e446024a6986f22c72420c2cf363a5aac346888d11161ebca36886f065e21021abc65b0f6e305c6138c4d188e312c167876b0f0e13ac9c1835694cb311462689571891221e110888694bf5c542f285e3175129761bc8b2086ab1dac16786e7295e0f4447f96bf26ee1af41aa412d825a4f9252cc0b71831294e52986350c6e4c5a529d2810c6249fa523c03100660b8a51cc40710d528d671098868d7f090c37786be93c3338469189e119fd28c6ca78c3e945734ec1668ce8944f33c41668d42944715fc2198b7c943b33b41668d3e94330b346124a15990207cc669429d853a533c36c4a0394060e145a08b15115e2cba501cb63165a22bc5f845b7826216da4fcc36d16c927be1b68b8093d730d41c08c1093cb0e141c18c0093c365ec448835c93bb5e5c4ea437186560dc411886a68d771e042f486ba93ab5964a7389b2939f037406d802b0116082a19ec771067a1ea24e5c39b0fb527161c89aee93670b5419e8304935b3a94346836d06f2371463b8243059e1ba40ee9567140e23fc132c90926ee216c1ad81a504c926a634795669333082c11782310f51264e34c95668de71bcc3f48be08de71bcc59382430de22e7437e86db13262f5c5df818d0d7e1cfccb649938d8e172ca688bcd06ee2d6c4d486f3164e090c1a986f10f661b6c4cc8993175e55ac407986b07060e145f58b7331e62d024ccc6f30b961b1ca688bcd0de217b44cc49a98de61bc45ce843113332ebc4c9cb9d164e1fa45f085cb33320ddc5df9761320a2d6c4c4c0b70262170c82649838122560211ec237047a0c124bcc38105d90afe06882bf34c525aecd68b0092573444698876d1cc50f061e083de849769f41c1838719010926124824a92375f94c2948e1807203aca0a48d5809a632c2059524810705842ad9461010520b632e83e7123505362798601029a340a415c4c109dd208ec0c81508fc71aa4ae994f08ec723b4478942d13bd003e10c88231032032c006800f1d0d1d061c295f08e7710cc2d8857e8e6f09441c782aa86bb0b4c0c6835c8e63063449546ed8e0655e22eec8cb10da1db409889c12d62144a221c16d2f89081e2ec82072ada176410385dd28aa2ec2103c5df17ee1bb42ec85db0bbe081a1fcc2b30181081e5e98711335a6ccc1fc95cd040e08c40a68a5d088655c425d842b01f60254a5886ac829b5734d998231040e0fe438899ad150214fcd35814d02ea293c00c84ba8ddb17742ef8bb68ce3412cc6784ac892f144cadb861d03650bd606180c50052573a0dbc039007a00fc01d9169207a11d48b2406b800e01ac01e803b036e0dac1b482f5146a27bc24b86ed14a60b3457a86710ed668e2376c03f007200f401d834305b224dc1c696f1064e4e048b4903d22ca11d42eb44978dd22bd217ac45f05ea1bb44f242f58fde00e401e803b144e27843b395a7129e25344a8885710de20bc132824d05ea06d411f8a03059606141c78366836f26b4035873106ea26e40db8a150ece1cdcad0894d092e297a39bc6e514d906de4d6806b0e620dd44dc8039007625e43a0887110e651b441788d10e7606dc56d803f007618d40218ab08e6301ac1be89b912d61cc4121824114d227e49c887e314ed1cc6376834b0ee200e401e826510aa214442b93ef26ee253c3e187310e6e1d8c1aa837f10564e443ec87a90df21a3433c81ef2cb21fbc5018381148d20ae3f087ef15c91d8e3f78a688e831d9c4f5406b86f20ddc1b6806b0e8200f401f8a7f13aa28749bf86ef11f619c4558474186f200f401f874114b228544e5876d092e4dfa3a0c379007a00fc01d87630eda0b3c24b82f510e6234402188b5105a00e401f803b036e20ac4f08741139d20ae01d8039105a06dc01e803f26fe18d45454763807200f401f803b14322714513937f048623349b2804310b220bc45c81b70e8318cc22d406b86f21dbca8387411446))) (q (ReplayFast.packedGroup 6 0x6364c9b49df98d627dc604496997fe308460989f7182924261678a18917333541698ce891470e04644485987020e146ac480593d6310a377c1a50342454235ac60b0ce2021c91940f981f20252338da37170d176e2ed8ab117d115fe2bf92790c6249da2bfc6370c6a4c32217c42f218e413c0d39070885f10bc92781b1228d10be0d281a92365072e3f48c5f1a1a35a472d83831009053662f8d0d15b232ea034c2cf1501011e023836d17020534034804706ee0de42178b53059e15fc5e38671177a072c5b58383100a2efa338c04706f205341bb8b53059e15fc2dac7e9178d15fe9c88df333e66bbc5d38bbb03662ef2217c04714b90536023837916420db40238069029a2e041bf837716a62f1c167939119122ce20a6c76f07461eac2b0804706da0de455f85df0ede0e8c3d58561008e0ddc0a687e91a1905363f4806906fe20143b783a30f5615840238e5a80d301a40a6804717290536023988f029a1fa45de439f870a2a6a168c1cf04b206d601482e2829b011c0a68df3178d0536c478047177a0de4023876f2a0e053416782d1272206d45dd42d198ca396470a8243031a6364b7f41b5974e06ce0c686ff2dfe10d447688f1285a277c1ad8245180d053602389ee80d3011c1bb8b52808f0ddc0d981b5169e0de41bb814d03660e7c0da876f26de0b440238df307a21da42da84c9016e116c45a88fb332201a434695cd0fd234d2023c5b50c26136c26480b707a2116c02388b50e526a8a168c39f0b6a06d40a6837706da33d442d8d2305a237cc3f48d3285a3090c3db86ef1a0a4fcc37f843111664ddc48c99d10fd20dfccf98d32836b0534371857f059e090c3b6839f0c2606cc1bb83790ede04c42dc86b511464e3405b84c912120b443d596070fd206d444788592d560d6cca6837f030a0ac49b483b509b657f482441b5816e20bc45c81b526ea11740c2842f26d24cf471a42d1816e0cbc1d794ad0f4a0bc433888730c6a20bc1684909873e228c0a6938d0d6a53dc1d199f30fd22fc2482c37706f207b4b5c834d29ed228e0d981310afe0b3c0a682430d6a29dc1bf99f3120a380c0ee8a071c721ca44518870920b1fa41cf46b9973a2d9c35c8a068d6b1dbc2bf839f0b722b7c0a6861303660ddc1bc87b90ba21f2c361999b173216e409884c91312633c8d3457f873e184c0d9814d06da1dbc2dc857f0ba21f2c3f486b51207371c9c68d9c8d6b1b049c88df30fb22ccc1d2805b09b60acc97c457f829a0db454f839f03660db453b837f33e62a521cfc1b306ee0db41bc86b5073e68ac679439f86ee0db45a685610ede1eac1d794ad28e21a340e581b3029a0ddc1b6837902620e7c3e48657319e26245ce8a2b140d0e7e0e5836d3392167c1cf82cd16c90e7e0a6876f28e21a342b087ab065e0ebc484836d138636f43b785610f560cbca38868d029a270c1d19aef06da371c3b785610f560cbc0a681b3039651c434683a3075e270c09894ad06da0de42bf85d90caa633c1cf80b71b351ad60d9814d06ee0de43b786b5039651c42b0868d0f560e8c1d683af295a6bbc4848903059e25a42cf832f1382241456f886d26ee636c5b74969b5de1a3432b87cb0ca2633c21585fb09be03ecb7d8a03294124262e589fa92070ddcd4b8b4f0e6b1cd4691885b816e1b8c121843332f6063438fc8ed11e222dc42b942d08ba653438f89de8e6b0f44a578907121222e442d8243016e6534396845a8d6b0ddc35a8b588e6316b456f46b98d1a243a35ac1b3029a68cc5f041b386da623c0d98b8703661dbca83988f17aa06cc37899c90b3e623c1bb876f15be2d622b1c057046202520d9c377029a0db40d986b5169a0e8c1a1832f0d721cc4a188b4b0e020acc2b18b5c8d731fa45b146b583661dbc1bb86f13392167ca83814d06da1ee4a7b8b57169a13ac3f486e30d1a063435c888d111e240c40095b70b0a187c35a872f05662d8c398d391165d1ae60c682430f561cc41ad837f05962d8c3ec87db0d964f0a0d9c7e9036515fe3b78adf09d604c43b6891f05e21a3443689c311ce15fc35c994f0f06351a0d9c1b30ede541c0a6836d0e69247e098876d0ede53dc3d3832f0a92665a39ac76d17222e149c88df30dc62ccc5bf870105661314a7785a10a9223b43d3890312d106ce37899c90b3e1dbca83814d15be06cc5b78735121e0acc34680c117ad241656f8bde83671dbc37899c90b3e2b7c0a6950703661cd65ef9391167906ce56f82cf29024ddc5388bd6829b0de43b78ad115a62b8c569890515a204c45738379164e196c1bb876f0f724dbc53485c30dce0f4404b999b233217440a68c2f036631dc1c1918f074a45ec394872d06a906ce3db93911be667bc6058c550df2091448f414d920a1dbc9b78ad114d2170c0988379164e0f441bb87b9012e666c8cc85d107a2170c26487e9232e136c0a68df30c024da463d919b030a01a4311873503652b4e1b68ad2920b2b9c1bc8b2715a20db43b7955d28e215849b7868d0f560cbc1d194ad35de2bac6128c37059a52bc48289ba95d704c432d876d0f6e0b3c4e0887110da51b4a578c53184e29b43c19193231e140447e4ae795a21dbc1bc836d164e243c3468b1b15ce233ca3694af15d52b9e56881310ede0de41b68b272b86152458d8ae715d729a4571d5070de267242cf8ae295cf) (q (ReplayFast.packedGroup 6 0x13a46478ca1059a26ec48f88710d1a664a12ecc1519de32046758a150dc6090415993ed24be45bc48681ab04c501161bb836d008a33d412e804506da371a12ec045008e0db46dc8045039a52b41d683a306860cbc1b6825d059a27e212ec78109d21ecc098876d137621b447e87e91e423c543e8872d1e663ca431d8dc0808b07341a1804706ee0db41bc804504ba33dc674988f15b909761bc836d06ee011c1978343039a01141a681ed295a0eb43b787690cb604c412e81dd22c20bdc3949ad910e1097661b8c43187a2424a838781146101162cf825d188630f46128c150f6613a43c082cd008909762cf80b7271a1ffc67b8cd319de1ecc3c184e9008a092c47387e919e6172c51385e90e75092e1e888ff10a222cca57845b04ba1cacc8640458ed2196c28788fd0a9223fc02294ae839b092c1d1876f0f961b043ec834d06ee0de40f686f1295a0d0c1b686b5039a2bec4f28a6d154a1f8c5408d0093cb33a46cd8c370fc704c40ee9168839b1ad4125876f0f961bc40e68deb09ce0e8c36087d9069a0ddc1bc81ed0db652b41d783ad0686011c1b68a1d146a1f8c4f2885915511f8e3f18b271546290c67a47e387a24a348cc87d10262067c99887e319e2164491b4a35978e310c67b88691b8d287635a876f0f961bc40e68deb09ce0e8c36087d906ee0de4a5683af075a0d0c0238a1d178e28d41e892f1251a466439681ab2652633c85b4a3595662a543db8d331d06362409885dd0f123cbc47e4a1d8d6a092c3b787cb0de207346f584e707461b043ec86db295a0ebc1d6834306ee0de41c18385143a28d45938ce11932290e4c495f32df528d61e8928d23321f44098819f26621f8c91b859119b928761c187b7008e0ddc1b683790ede27945548d6519b2196c3c0876b059e201647e95308d6b092c0e684e707461dbc3e586c10fb21b6c1a1832f008e0ddc1b683790d6a170c5e389e515522164177c38305de336235ad4ad0ede1f2c3788379100a061412581cd07461b043ec834d06ee07b41a1836d15f616b435a8ce91b3a366c61b8d97026207743e8859122d51ad65368aa50d6a2b24d4a480584960e8c3b787cb0d821f64378834306da20144f285c31c061ad46cd49e586da2f1ca228db0900b092c0e684e707461dbc3e586c10fb20ddc1bc86db0686011c1b688050b862f1c554885907062daa42cc7b30cb628746768dab2a621dac3c088fc900b0eb41d794ad29520d0c3b787cb0de20ddc1bc832f06da20146748a2b15e230da402c3430ede1f2c37883a30d821f641258afb075a0ebca5694a906ee0de41978a6d0d6a2a545789a948d6b0e0c5b3424b869a0ddc1bc81ed295a1dbc3e586f1039a37ac1d183af075a0db4a5095f3320a633cc8796fb04960b8c40285c30b7a1ad4575480586f21dbc3e586f107460eb41d794ad294257ccb7d990514311ad63d2872d14e10b8e59382e3056632ba171c5c31b6232f456c8d0e84974a0c8ca819f246107361d1876f0f961b041bb83790de21b0ca5683af06860d3c023836d0f720b8c3d28759036a030c0e6856f083e1a1412541cd86f21dbc3e586f106da0ddc1a187b90d860b8c3ac81b50186291ca5687a507460ebc1d6834f008e15a40e6824b849652822dac65b17d5092e1bc876f0f961bc41b6837706861ee43618759036a030c12541b5805606d20e6c6c10d0e1a140e68a4307f6266406896fa84971ee43b787cb0d860b8c3ac83a30d821f6437886c9075a0d0c1a6832f06ee0db41bc839f054e092c57a885915fa32c2125c37906da0d0c1d1876f0f961b043ec85b50f4a1bc4c7494ad075a0cbc1bb824b0d6a170c4c48aee8d6b0e8c3b787cb0d821f641a1832f06ee0db41bc8af88497092c4c48af68b6b2794402439f839a083a171c3a30ede1f2c36087d90de21b1c36194ad075e0eb41a1834f069a011c1bb836d06f21ee4aed8759148e2bfc171839f2942641435a439f875e0e8c2da42e3808e0d341a7834307460eb41d7876f0f96576c3dc86c30eb20db41bb8a4715fe1b043ec86c905c628d4353842b073e0a9c0e68f3a946b0de41b68377008e0d341a7834307460eb41d7876f0f961b043ec95db0f721b0c3ac8a4715fe1bc4a56869f335a1a4454586c72df657cc068860f0b2a28d49c242e38f721dbc3e586c30eb21b2436386c115220a9c0e682e303c21ad62cd86b495ff1b0432b842b2a7a66b42ae8ab701f60fecb7d955295eb33a45c58a2b1b362bd461b4afd86860cbc1c18a6d1aae33546aa868f059e270a57dc36d178e36541c18d4e95f32f1c57c8ced0706336257ccaa905de2bde5c58a1d1b622bd634789c285df0bbc1c182cf1ad62bc639489c295df2bbc1e88d3307063382577d2f10e524cca575d5f3319e5bec32b814d1b5d16d62da85b9250618d498f4a7786ee29dc67c45b587461dbc3e586c10fb216d21cfc3a30ede1f2c36087d90de20ebc1a1836d364a16e42de8bc7073e3652573d28908aa4202571d20b0c6e491230fc61f0c464812569d0f524c60a0c9374ad1831a2dba55fd96317212af631b91a89563068c0cf91b294330ddc53b8a1929520acc6414a9f9962314c6809a471c052a6e27889ea952b0b3c1698ce695030e0c66a4a71a63a4ae4334931294330ddc55e4a038f061dfc3c08d748d6b176c35a49fba48218dc90349eb831a) (ReplayFast.packedGroup 6 0x1dbc3c587890f56551c9be856f011e05640bf8337076a21f4164889304fa0e2a177c06909d206cc12581310eda01141bc876f18ee16e42a595ff1196239c4e48c732a0e29a4a7b868d03322c9a0d9c3790fd22c9417786e30f0201a4274824b0eda1dbc0d98be085df011c3f48bca83670b3c3db81b284971dbc1f6955d0c260de41b68377008e01a41b88b630f66092c2738cd519d2305c45c84e90f02636c44595e719fd092e1bc836d06ee011c1b882ef19b6306c1258cee85df0ddc1b68b4d06f20ddc022806906e22d8c3c084e90b861ecc1778c1305a62c9c32d87690a1e24842a4946d34ca1eba177c37706e22d2c125c0b7048601a42e183ed06ee011c5b1876f31b60e0c446937710ae0bbc9b287cb04961bca1f6c37715b62d8a1b8c069008e0ddc3b795c3121e1524346837107da34bcaae852a87db0dc41bb876f07da153caae8b4e89cf3464aae8cfa87db139c2cf837100d2011c1bb836d06f20fb468c8c1b19de172c42d8d1687db139c2cf83712b8601a41bb836d06f21dbc2a785cb0a92243c34684e907da33d458b885b16ad153e1bb8b5889cf1dbc3e586f106ee2d3c3b7837906da0ddc02380692b861f2c378854f31d21b1c487868d0a92154c68d8c1b19de0fb41e880b710b6139c85b8d17320a166a2a9c37700d2570c2a4876f121e1a341b687cb09d206643798cf48a9f170c5a743718ede243c34695c30a9201a4023837706e21f2c37887e90a576a542954371ab860114aa380470c2615bc1bc808f26fa0dc4164837706da153c2ed81970c161fa46118cf732c6323415992248a9f167cae180470ede243c346854900d20ddca8387e90a5734cc68f8d0109d20fb21b8d5c3008a551c023856f02ea1dbc487839306e101a61bb8b5314ba01a44f7445baace099634694f680d32efc02286dd0ede53dc3468068839b06342c341cb84860b3c37482648333170c1f6406b848604c43b682cf0f6e13a43c085dd0a264ddc45688fd11a65aac1ad852d0cbe198478e88750316061c3e88e390a5650dc01e87f9027d011602287b7039a167ca5683a306860cbc02383790ede0664035845b0eda0b3c0e593912862153c6158c31138213a4cce454f93be13a43c4854f181a6b9c2ee454f859e1db43db865d11fa17720e5c2cf0b3e154c0e5854f18de0e0c3c181311e42653a2a7c4eb059e1db42a741cb859e30d461586bb0395154e2a98c35185a172c56a45538aa631bc63385cb0fd231a22a9c2cf0eda13a42a7c7890a9e21b44e0454f8f6e23f432d8b2688b701ac02281cd0b3e0e8c1a1832f008e0ddc1b683791826306c22d8c230706568c60e85cb159d116e9c8943112d101ae0cc80450f6e07342cf94ad075e0eb41d18343065e011c1bb876f0f161b8c121845b27221f643ed94310e2a1764035854f0aa6336c6718cd7105a3354a839a2319b9154e597943113ee2d722a7d4310f6e167c3b7876d13820b3c0988adf10e221b4439891126ee23442a99481167613a43c4895f0b46144c47e84110a9e197478a8f0b1416627a2a9cb6d0b3e13a44af891f0d1a154c6be89571ab9154e2e58b7088b701141218199039a167ca5683af075a0d0c197804706ee116c2a989c1059e21b4439887526ee23441ad818d0bbe35e46bf895f0b96360a2efc2cf0f6e2db4098876d09d2257c2d18781333e1d0c289865b1e2a3c2c208854f056e2934b8e45538b3e339c2ef855319b9177e42d8cd50fd2623c66f45538b961fa466f445b808a06640e6832f008e0ddc22d8ab316c60b4c3db859f0ede270456f886d10e623442a984e90f12257c48f88fd135a196c2e58e968aa73a0c73b938d2a0e37a222dc04503320734197804706ee1dbc1c187e931b62234445885710de27045ac82ef8b3e55742e582ef19f6568c67e42ef848622c439a41b38cb620120ccc04507460d0c1978379033206cc6148c65272250c460389f718c106ce0cc8045039a167c1a1804706ee090c17781b31c9a2a5472c9613031a27ac1ad8de1111e623c4009af71cbd06ce1778045075a0e8c1a1832f008e0ddc1bc93910fb250c438a845b311e154c66c8d691ace356c16781b28aa70b4c2a98cb9196606cc65d455384861b8c159838113ee52047e18e531c2226ac446445b88b6353c6ed89f71959116e121845b059e154c4518b6a8aa732e454d8cb688b7336464282d311450bbe1bb8b530ede541c0e680450332167c1d182cf05de29dcb558c89111a22dc9f98bc7272250cc65942ef868601140cc8b6b07022f1c131d3911671072e0c6835b112224b20ccc045039a167c1a1804706da0de40cc8c5b1552072cad18c5c83330ddc1bc83430f9a011419786e305de0ddc02381cd008a167c3b781cb033239442a98d0a833306340cc8ac10aa6391212ed13f240206ac83341cb86ee0de41a181cd008a1dbc2e59507039629da022c1cd07460d0c023837706da0de40228c3b04ba36d46d886e31b561dbc42c84f104c636b217bd897101d098e2e585de84bb0d0c676832f28622bda022c1cd0b3e52b41d783ad07460d0c197804706ee0db41bc804527221f64a1895850df21c545c5825d02622e2c1318d41187a328c0f982b322dd098e098876d171613a43c2826305ee0acc6128909187207cc1f38f130cf50bde5c5917922de0a240f990d11a7a5ef41f3917c84c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168e11082252561161e2c385a3044e086496945a38b0e4b2410e92e68b0f086c1148225259d1576932821b24f5156e11098388aa70a4c116820a8a9f0edc6e6413f84420c2cbdf887d10fe207c41f97a5027d0ccec0883328a5b02dc594452b899213146e7451795a22d92007c283001d0c8e299832289fb123c4b744e7a40648148dc913723fe48048fc805108120c2c44344b58c3e2b8a22dc6231579100e83b903b20a641ec83a815b061a086c1759b4e84ef453c8a5815f04ed0fd60ae815b22990fb681790d1034a439a1f5c409090e25ba1b8d09d22ee069490f4359a33e465c51c917286af48d490c8a392475072e24781ca85f32064c0642ef8e2e1f62171c5ff28ad0b46517895885431584a3b42658eda578a125c17d020a15720fcc5ab338e4f7ca9441d98ee20be20eac1610a42156a00cc0530031072e070896e83670edc44c889f2cb60faa0ccc16702d605b48a740cd8da21b2c25a4001809a59ac06680010ff5062e07b97b9095664420c3c52103f26312035c1070856137a034d6912dbd01960bf856e808f0f445934045811e0fd200ec06900ca061c1ca83a7074a0dfc035804529ee1a343b787ab0a92551c9c8804706ee0db41bc81d5003a062caae81b30332090c0ec81cb0e622f5a0cccb2706ae092c27581988367581c2a4870f2ada1e742ec863f295206cc593824b0b5a13ac0c686a90e6222e4341424b98ce312c27481988367090c0ec813103960b8c0d941d992aa0d645a7418b803a1dbc1b6804700ca4e4402287ab29ee551c0c3839503aa0de41bb806b06fe0e941d380692c0e4df42b7808f2e0a1c3cab6818b0f961bc49b780c51432529459382431312278200ec76f06da011c0329391008a1eaca7b9547030e0e540ea837906ee0dfc1d283a700d2581c3e695071a564dbc9be856f018a023cb82870f2ada062c3e58a190db652945938989003907563dc819732aa34accf883fb0ade5c1cb8281e10e1e54ccb76418b8ede1ee43e4879d0ade5c1c0c586090ba210dc36c82d10eb21a9cc7c84fd005e00a412c418b8b12162c3ac82d10db1061e02280652a8e1dbc3d59391008e0de43ec87db0d82672431c937d0ade023c0bf9aba80d70db45c0836d06ee2d34022806529ee1a341bb876f0f56581caa39391008e0db41bc813100d6061ca838d2b33e22aac9be856f2c0a136c02d85b9018a5c148d39157209255b40d0858d2281061e58d84e902621db4a7b868d0ede1eac2a481871952329422d85ad2a11061ed238b8880d730f46519a471b7101961b6837900d2092c032818b00d6240c621406b83b2062c034806b09d20194125876d008a011c1bb836d06f21dbc3dc87b30f02061c2e587cb0d860a8442a81d50b8630dc6cd82650cb6250447f8c9f11fa0b2c51595c3072615ac9e999c483ab0de41b68377008a01a4125806500d613a40c581d9030e0a8445a87b90ede172c3e586c333361e043d981310eda3cbc0ea89e504ca5ae447f890f145623f20eac1310b9661ac1f087b90ede1f2c361999b233207549f983d11312368cc82999885431ee43b785cb0f961b0cccd81310eda23ec46682650b86075428989890a9257f4c67865684cb30dc22d8d9a83b301941b68b8500d607640c5806909d201941b685ad0bd2288c475806900d613a412581310eda01143b788cd2d5e144a0ecc18b00d20194125813106da0de46218d9d1b7e02dc55f89cc831701941b68b91311e061e03287e9346901ae1b68065008e2e0a032c24b00d204c4023876f059e061caae80650dc6090c03585c3031637940ee89b51c7206a454c418b83b2062c032806909d21dbc035859f0f96090c125876d0806196c37941d980ca01a43b7806b0b86061caae824b059e04c435c406b8ede01a4125818b00ca01141bb81d909d21eac2ee85492c0e4ddcc6d806a83b31dbc02380690496061c0c580650e6207649c68bc90b961bcc3e541d98ede011c034824b030e5574032873106ee1ee46f185cb0f961b0cccd8de5120a1f8a032c76f030e557412580690262011c1bb836d06f2019462485c303aa2b7c63341d58ede55743dc85cb30d61f2c1f086c3164e666cd7d406586f22c9c0c5878100d213a43b781872aba092c16787b702621db402283790cb61f7447e893312b621b4465890d1c72074c0ea81d90b3e16b462582650d1a19a4032426586da61ac3b787cb0d921b041bc955d13a61e0402280470f5653dcaa3856b04ca1a8452a81c1054231141fd85ed2b925a143a08a6d04123012150c5f7156e194a132c9d314ca1a9ca8285f7333208c43ab84fb0542074401a41d980d2092c3b687b7059e062c3c084e90cb623f43b785dc83ab196c2e183d115ad062e3b781872aba092c03481310eda01140238379031631bc62984e90dc2170c59383d10a2e233ca7b946d29c5062e0c3824b00d201141bb83790316054c3b7955d02621ee4ccd8e030b86216c05b8e970b962624cb898cf03671cb48d3418b859e04c41328a06830f011c0d98bd30366092c0228187135a53da0c3c2ef048601a427481b302a6092c16787b702621db4022804706ee16e42a595ff1196234c9bb88ad10ea5aac1ad89c11c7207540c58187007a07641b888fd0a5a197c3fa887d0ede1e2c3dc87ab2a8e666c2b7815902ea0cdc1858f0486e30dfc022804706f2) (ReplayFast.packedGroup 6 0xc6c2dd9b511fa61ca481242a995a605ec3dd8b010bf217fc15493c50d864044ce484a685531eec0bd813b026a52b49e28303173200a422486c30da61b2cc6e9b5105ce035c52699c905522d0413d84a7166a2c741598fd296032b4c3dd8b0097331dc417e87a896831cb446f4b01aeba2c4c18d4a1596022852583cfd30e5a4042569c01d15a509861308b6d0c4a2d042e185ad17312b4e56986390c8217e458384a716da18925bac2c706f92db6138993096832e9c2608b94960f2b4c2fc84a70c7218fc3208b0695a72b4ccf89a1b074a2b4ccf885d116812c063968b0096834df45918ad333e2581400e85bb160f2bfc5834b2388521392589c66336762bea569cad3161300742eb4ad389b618245848ad313d64df4bae9391059209c4130c261160d2b4e3048b0915fe136c560cac115a62c1a560d29b1582455a588d29b22ae06c48404b0da20a1ca488f4b0980ca10b41d383af0f521f643a486cd0b352c063939304942b4be4394934886e34b0c50a91a684c32b4c130915686b321b4580829906e26524a6c435786ae0d6254dc80f0e56187a312ca9b0c492c1e92191a7033e4a6a581d7791e552b4e0d681a322810ae651e927715a6280c15c4b0185320fb48e0937323f92bfe39694a895fb2a744168af9033e1ca48d542898d420252130c93f1581094e130825305124ba257dd71913fe1ca47e5435793f2058c0cf835721d52be6910917f033e49ba57bd1a721820694921482da74a20b257ad29b234e06ac8604af1b1f64ff2577c483084a2b6a575d1ed261e4b7c88e8ae382be003a56fcbb5174e2ea4cd78b7e95bb637423c4adb89062b6601683de95af277c567cb710fde2de2518ca31236a06ac8644a2b94562b3c0d781ad20812b56cb7838a87f70e541fd4a9184762b548a4429995220a640d0904095ab06ac8394ad1833e06ac8354acfa14e06ac8c044798d861b4423c4ac98d861b44240428985124b32093c7550ea6049a560c1a7240927ae44f89eb09822eb2007c30d001d1bce02686f29553024c5544abd811a02242b949558b0e25544054aab885a1aac554c08f0ae50f0621283c0954b461c0d590ac945b42940d5917e87f7556ccf4995d07f600cc10541c7838e28b2551c43b0c0a257ed96847c84cf09cc13346698cd2257c956822325cd2a6e49f91450342413254cc18106a129760ba8a5c952b0bacbdf4a91853244ea545d065035644f2540c0932cdd08ee0cf81a120a105bea448ec9362205ba07cc23b01f129de82b81ab22610986130825294e35cbc0664a6da09206bc8d34a65835606b485d4a2ba4e228ac8a649e593ca4d248f6930f14320c2c9ea41cba5f645fc88290a525ea072c8eb4a5d8f766022526d863017d292634c86951bfd291e4818a43a4a2067c8da4903835a068c8a4486d90da240a51aca35083f457c84481a52419100620f840084d309a4abe4a3f834a420251cc6f508fd28d649f91b5146306b40d79050945f0424bfb4a2b836241e2513c1b1211110f616d843c839307240f54a238e2e54e250ec6c733550f161e289cc86b30d6486b466b8ed619ac69088fe8a5714ac5f24a19882610349914a1585d64c3a501ca0322ad282e94e90f5091e4a42503c6df0dc63142501d27705d649624fcc051009e012c87f487f807600fc01c904681e721fc07946f380a21bca4f7c225043e458a481c903224e057c8a749eb913e2e6a4f2c051009a47a2334c95f0cd121fe077887e81e721fc07980eb210100f601d803d007240f24f0cfa331fa2c9a45dc8bb17da1a545f543c788120f1a496c92d044208a496340c196962dd45b28b1916e61a3c06049df93be4c248f1830d25a9277e4ef91df0612474a4efc30b061e4b424e9c30b061e498245dc6991175049e0938a48939b1994a4149c9880e4cea21fc4b7096610fc1ff4955809a25524d6c0ef01e24bf241fc0ef107d1cee39d883e90db058c43649ab843e089492a473b81e61cea4afc227043e08944b492b691a7257c469496f92de4bcc20392f692df104c20692ec8cd319a44b4d3cd0b0d257e207841725e519a6110822925650f6601e866908260f624aac051009e4742496d2b504464c4248fc057045a0252235c19908d524266f99a4891f31fa447c48b18fea22c2482d75917c9240e0b2816302b6470a07cc05301f1234e97e841325dd233e8408727211122e68a08727229122ce3ec860a91632fe43f88be681c303840769104915b1c9c8ee48a3a20a1c9c8844887a1561c9c852487f90fe03a407890a490ff41e4076926e8fff1ffc87880e120f1038e071888710fd227e26484c51725221e07680e7205521fe84080e121e9038e07480f101c640ca43ad20d0e4e4812067d2fd019e4bd2439d1570e4e457a436c16902ba44aa42cc05301ea025241fd6212c3a4412416d26f0e4e49d2407d1850e4e45fa402d18321a2123c8be47ff81d2038c81747f9885a15d23fac7eb32c11d0e50187d28937126c272416782c6059a15cd5af05711cee07290f48e6b1aacd8180948e631a643478c788de7012c86e46bb81ca03ac81546b9809a28fa0b3c16702b6471a35ac15d02d644ba354c6670eaa079c18240cf80a2033a330c281050a433a32fc72d2185187e39691aa8bbf05fcc0e45dd8d861b4423e45db89125f6cb4589f28b47168c971821f2569)) (q (ReplayFast.packedGroup 6 0x28b651f9156824f02ec3eb86cd0d821f6c2cc99c9024d187e60b8a2d24dd114eb9e8094824f0e9c56940bb824e5fec05d43c788a6113c83f41278c3e049c05d83c7157a61921e3c3c70bf23ecc05d4883957a590230fc3c7017617e49fe863f0c3e18e44414a39925a20b24f2cc0123ad187e30f80bb29be0f1a496c65f0356112230fc127078e19042ff836d0c7217e430f8c031682129c2608af4878f15b4093c0bb024e17e40cb80bb024e17e431f8639078e0d7c9fe87d9123b5e64c9743c78176049c2fc863f0c720f1c04e87bb32b60d7cb279905032a1f641b981250d96129cb4b8a14878f049c05d85f9078e065a441d79909050f1e1e3812701761e8c2fc87bb06be0d843ec86cb2bbd0f1e09385f90176065c05d97e3024e17fc48e870f08021c5ca9786f30c8218fc071878b000e18e436099c92cc61f542b485f9076a0dac1b498ef27fa129cc6a9957296a24b443694a113ca0f1ca0a88830e4e4c4496392a723ea2a548da491d824e17e471180ba824f02ec093937d365a1c543028e228e472d843f78b58833b1d1cb8387a8824f049c3cf80bb0f7610b42b7970703c201940ce891d0e450676093842d017601942b78723033a16462c6957e833b02ec093879f0f7610b42b7970703c201943918391072a0674b4b9391003a28e40228c17145506762c8819c94731eec0f08a228e474e443cf87bb2e0e07843d297e334361c8c1da8591008a5a5c1b58a2386ea54d24e9c72d14551c8ea188eab17fd049e05d872307225374511847b0e460e449be812713a602ea511d37d024e590405d4723a6fa6c1409396050176686c3ec858d0e4664bc212869132b60ed24bcc9a704c31fbc4de4127817628e42c6812704c2120c1c88978824f28e405d858d2c0a049c1d283fb905a197c0d78a14824f5d749c88a390c0a0fec05d97e3180e084400e87bb0fb21b2c51187a3024d288e2c887a903c21d641a58a232a692a8e6fd8bbc947302eca729a1a9447164c2c6991293a702745268979b2aa5e62407c09d06c2064a391d37d2c810986d0d87d90b1a598a093c9eb15ad02ee13080bb0c7e18e409387bb15ba0c6a354d8e5090506de92390ef091248fa093c0bb0c7218fc3208127036d11fe5af87eb16c106de23f80bb0bfe190431f8639036e2af4554963515d602f435480292f911aa6a1880bd075a09c4015809f17fe0b241078717055d139ea188943144511fe13080bb036e18e431f864115d60e942b487d9325e2b6405e443989061bc423f843907bd06de05d82610c7e18e4b3187d90c82049e56083a515fd02ee13087bb0ada6c14bae937d036e10a4bf09b2d0ade1c5421b818102f6139c238847333925b5c05d939b06fa1aa4bf240bb8176049c20144e7836e10a42b7817b26fa6cb4cf8856d00ca007415cc5d303e218920dbc56d2c0a06dcc128181069604ec1d68a9a836f06dc9c8937d2eba0ae413882c888f710ecac342b9ac0a15b4bae801d0f762c4c1da831b0faa0e5415c99f10ba62baa15cc7bb2eba2c4c18d9605272206dc9be82610c1210ec54d842d08064e6c016802b300e0ae2201c6f504d61b6215cd6ed0d4d09269598727255d06de2b6937d360a09840db8691084a5a1c7cf41b78ada5d74407801d27224df413087bb0492333c16486f50d3a0ae43028adb1546167cab0960501c615b49c8937d2eba0b2412d87bb199e0c6c00e878b074a09b41ba836b28622ffc0db8211159e30544ef8723080618dc5f38b8712f22d62201c4e7080653644e986ee857318242e9843714710926b02856d2eba203c00e93910f164df413087bb16260ed423d831b0faa0e54302843b15b6036c2c48acf15361e7c1248c1705330a64a43424990da0ed41ca839101e62c4c3dd825b06ea1bd413489cd0db2601c1248359182a1cb460482b915a20a0c8b94afd886e62e256dd371090613e4bcc447ba6fa182457e85d30e2a10dc216847b15b6679a57ec5d318352a6e4168a9d15fa067c54d4a1b8ba664ba1f6c76514350d660798af907da0d6414c848924d9306e0f88a1498331bec3808b42982f30541598b250fde2caa60acb3f0fde2d1a609c1ab05d6417a49fc93f0c4a068c0d790388d7703bc35d4c1180a65a3c04d8126981f469c3969180907f1b04d39473b907e1cea606c2492d5209ea1fdc3fb2861302686f910b061a4402603c343072a2ffa407d7c92b1a00bc08f8343072a203a14bc29728712baea5488ad8e5a2b02443caeb25f1010607f804090eb00b4d4e42a98e5a22b2130c2a90c3e09840bd88870ada15cc32086392ab610b45b6887498072ed4467c7eb176521d645d8875180641cc0d7925090eb233c43a81a9254d300e0d081a32191221e130817b0552187c60186410c72608c4434b4196822e82443c82d153a068c50a465f910e1ca432f4c03855215b2600c72923e12ffe4a1849284c30aa413086390ad92e7e4678875034a21ca407ca2906490986154861f101e15b42fc85ff0c822db41304b418fd62e8a580c4a935f12b4e2dd8624901f0aa4554861f2b96285430f8aa92b962a742b68641034620b230fc4290c7e15d64c185748893203c394861e85cf02fc13c97e485532b4c17382a90f760c6c1d68cce85cf05ec31c94ad0ade551c2eb42a995a61eec154863f05ce6724361831a85cf136ccf887bb1646) (q (ReplayFast.packedGroup 6 0xa1c54a800f017655b4136851708520d5c200849d093e4e3c05f98a70ad90d5e28b84290176003c1438a9504da55b4a8897a108ca1c541ab44658a2e10a405d800f050e2a5413684df08ca11b42f8858786d66192236c5170176003c1438a9504da6cb4309842909be11b4ab68aab2a225e8437996e70e460db41bb83791552696cd3087db03da22ec0ac83952c3252a410885870d524a9c90681a722bd1aa648186a88e47300ca548729148e0b5a28bc287152a02ecab686532ce20d964168449035a28521abdb07271e02fa143c0bb28aa003cb1a956d08021bcc3eb86cb0fb60dfca888a950f76145c2cf857b0e760d5c04e8365105a112401d8163003a0e441ca995503265fac01781e104261dc43d1858715b20a1c3918613037a20dc41c895530a228644e447238e4604c45e287ef17790d9604e879f03c216bc0ca83650b1e5a5a2bdc47112610d5e05d87db072a0e4400e956d0f1615ec00385690ad6184ca2a800f2c6a2a5439d85170b3e100437987d70d9a0dfc54d87a510da2b643f996e70b3a55bc49787310e5a6cd42b180c504b60d5a3f9c86d15361cec37985d508ea24bc1438731037a1cb44198837102e6cd42b18a3d1016101c88b923b2d424b72398caf9100a067c912848b21cd15ee05d8a952ada5d74d9d8a9a8a2f02ec54a9455001e58d43eb86c133921b343ed83910be21664ab6840115d6040421484e30f16001c2b5861309be11b41ca837f29521ca4a5486f30af61e942b1886d08ae2b6439885170d52486c10d922a8e632a8c95246a9ae3a145c91b84072479145e0cf851722ea462c186913088af115c2d685b3178915ee2bd861f94864a9a2bdc90308ae48342bd92a88be302740cb963703250fae016979886b3384c2d68e2a855b1cb498388a325ee477407383ea84db0ab4080865280bb112450a81a71539003e02e800f017655b4a88856d157a09b406d80d50e2a21d4a8b426d8be20174007856d0b9219143238abd155202ecab68aab314e1004a888a3905920dac0cb83ad06ea09b41ac45f18176003cab6805d155617c4ab685de8be305fcbfe86a88bbf22ec2baca31254e289c8af43c1b552563213dc27b06f9017605d945500ba02ec3f9405d817655b4007856d157a2aac1e0857500ba28e22bada5b339a194a1e0c0bb001e15b4ab68aab2ffa191c19cc65f089206c450a42d7a55243ec247929684ef10a46fc41cb8e622c9a093d2fd0396103497a40e181d60382079d2f30e5a4cb202ec4290c8a15d2007c0bb0fb61f5c36581270ee22974ab69455080254443c587bb0672177c3ff883b06960da41d283c1060a1d5c16b821300ba53f407984692a021aec0cb886d295210bc312893f04ee06c400740f3832e28b40cb8ad080bb02ecab694552a221f6c1bf8401024e1f5c365877114ba0ce42ef87bb0ffe20ec00e834b06d20e941ba83c1060a4df4d9680db13a2167c3ab806d030a187c0798ad90be201742628b87177a68045f3483b93660f061e081d880bb1cb431b8c41185e302c02e8c748be31cb4936840916810ce605d87db074a049c3b880bb0fae1b2c366956d28aa10043ed837f2a221eec3e6801d06960da41ca83a706ea1ea452e868d085a22e4a9781e1032e65540c999570056008c10988870c2615ac2f8859f1262042404a8215024e1dc405d87d70d962974ab6945508020b943ed837f0f161bcc35d886d15b20a1c49781bd106e20e4440985106722a922f8c6130af21aec4368abb0ca6165425e8757060a074c9c2883b15b22a8c53b81bd106623cc53285f0910f175c44348b981761f5c3ed83a7003a1b34a2a8aff0b3224c456941278176049c3f9c3a50fb50d665168b9f159e2a2c45c81ab182641c48349029091e2d42093c0bb28aa1f5c09387ff0fe6177cab684010fb60e541c8801d0fae1b3c360951128aa0df413d93d92f3200b401999552e7e03741ac8469107f52a43948a3486b30e8c516872d06b11ffe36686c1107e11f4322892c8d771aec3ff492da6fa6cb23f9c175307a05422efc6cd0d821fcc9be85df12bd1fce323864b2cc5049e05d87db074a2a5409380bb2a2251543ed952f0fe6167c1ca8391003a5f5c3eb86cb2ada10041bf87bb125a2b7a498c64509b524b600e85d70baa6554322858f32ae03cc497892d0f3e5a5c0f08a2306f924be9438a0b0e5a2d023f9c0bb0fb6049cbeb956d28aa1004a88839507222a543eb86cd0d9e1b043e687f29077281c41d893105660934497872e92632d1c59a85c1167120ee5958b1d0b822c823f9d52f003a0dfc3c581970af2165427d8749032600ac011899917261e941be827b046e221c3098a5501be21b49c28c01037a20cc41d88f3126217c43f98c0714ee29962928a652341301e2e385c517293006515886d04ee003c0d88adf15474a5424790f8801f41ec8159053001e41da13bd12722aa149413b488789b603cc4e98b11110e18bc5514b9387461ea25a0d27324da43c48a684fd23812bfe2ea84a70c492bd6247911c95bf2e4c59b8b5116fe2ed456dc6e105d92b6656f8b68959f1c9c11d4a8b951606840cf9042824f049c56786450c8e02ec3ed8ad7874a2b4e5168ad18e5a0a62567c0bb0fae1b04ce486cd0b32129c3128a95817628fe1d387da824f2c240934a2d945a45045689204945b28b456881a12091) (ReplayFast.packedGroup 6 0x3cc23a98e880eb01444f98407091e202c88f821510b1005e2438ea6801b0d9448485650a36003441689e52cd22c24225846907560134416801724ea45341fa926b1276104c41288ab00ea037c35d9b2d090a127c5524075a4ea0214a0a92532782087417d93cd24bd005e551872922be4a3c49d882512aa22ac87d89ab090a127c4f99296801b005c1b2823b161211a422585652cd224242cf85490a3601d4067800d01be03a435d9b2d20824284242849f021a153c851400d801a005685581ab230900360ae804d10fe0924820917b0826088ca0a8825028a050400680150226044405c4223843a088c114916f22c2511c8bb40b988263c5478c804d1016553c4038815113a02e4bd983d504b645843b494e70a2645bc465831111f90ade2098835106e2274405869b07a909260ae804d127606ac41290a108260214a0a908b043a08a484994472139033e0ae84690aca59a4484887f0896146c0778729049241448ce82b7037a188c06791b6856f013441988351072205c40f88130282003405c82b7056650544f6840721b60fec8d1424982ba146c49d81ab103e20cc0de86232196033e00e982e80eb24243128075035644a203ac9090e5206ac89a401786ca242422482a902ba013411d851b1276209c4108825103e211444e8a0b1552027403a80df01e226b4c329641273e609c00b40759212112401d883300ea60fc97e40758e4e092403a88d3077a033a124c7270ff6021410e822904924b2c97082fb04ea5bc2554c9091471282e154851b06ca2424224893b103e20cc0ae823b01de28e43968729037a4064311892d0b1a60bcb27876f27850ef623a83bc84770d944848565047620b4b348a0b290d2a964f9926c9417282c394920c95471ca48444a0b8e5242240d2915e93cb473439491c084770d944848565153659a411d40178896096c9778017049124265cc960684770a644f289090e5208ea4f2c1ab03421ca48a449098e5241ca312d0550e52416a1fdc49f13550aa615489e4873f1634298982f0ede29b21b2c36515860e7cc388b06873f0d945618429073e242404b83c92cce2b2426d436586ca65cc1fd447381fa62a21fdc3652fe262a423983fb06ca20b450a862502f62a8a312c82d142a5fc43128aa2907f68845f243fb88e60d94bf898a907f511ce1b2883f365e10a42bb81751be65fc42728aa5349211cc21b87b90f96100c3a48a0a954b10a42728473086e37cc25084030f72221a41fc365085215dc0bf8181076a05ecd97936d2afe20fa4e4c4f326e121d643a8482901f0f7c24d436586ca007440799f3110d203e1cf801d06ca203c3d283b530e2159c0e180fd13920c6c47c879f14da14c454bc7db110d203e1cf8a15003a61c21b2c3a7073e2a5c3de84f306360d943cf8aeb101e274e4e9851686cb0e9c1cf8364954706b42244a97874e00741cf81f113920c6cabf8aea94f729ec1934323ad220c8c0a7446b82c611aa54ac7b533bd156e0b2855a83ab102c0ea4a8f87022a3a20dc5eb083514661108518876708641d9428781fa0a1a538ca71096d1ad60bb8ff689db058c35a422b8ac2662a0e3c22b038d117e22f84ec90d7013c43544cba99a132a53bd55d09bd077e11081de94cb1d9c6af4a359c6213046fe439f8aca0e7c53284db2cce28d2532cdf314c9299e3f487e11cb90e7e00e839f144f37cc443435f86be0ed2312c3c12c0d0e7e26d839f003a683c443439f944e59742b296671356007453287bb073e18943ed439fa7221eec00e853514ce1e941d18343361a67a41cf81f104a63052536c999032d299e3dd801d076a18961c881f10636065c3124a65803a221a52ec1a303423b72407c75903c2203a201d7e50805292629893710c19291e028804b2235290e37886d886f705ecb03837b2a8927264e49012947b1ee418d4a35b1ba2b22518d1a1247a069485d44f5af324d5427a8546944f10a4511c10509c50efe21283be94335fc4d978a4c941712742a349d197ca1f94d8a49c98e5a3f524d5c0fb365912de36886cb096d25a64b4866893331efcad8495f9276255641088251026206ccfb82b313d924fe49f85a70b7232e249fccc30b5a32ea498c283212924be3dc81e1013a61941b9819a8b336664a65859891f3303c57b872d3279100e201939a918f23e44638ae8925b4c1c54b934a91e7301c5d185c31789221e44388b98fde1fa45fe488797ce220e3f08be890eb109421c98e886b30d642e285b31c1920ee243848b21a920264d59253044249a2200ca4908011ffe1bc97d48fe7199433186d10d966a821e3c3c710111c8e3919242878f0f1c573472b8e561fcc0d181af20e11fce90581a9210d114e08484528fdb1fb43f9920b034e45723f9cab1035a451a3f6d24f2366067c9524731aeea3e4a395d0c7249e06849524723a4461cac92846a98fda42122f8ca671f2915ee312893f0af641740d891368af706a40d3903a8a2f2c4453681ab035a4302236c133064d11960e9824c8803381470043c186ea55121abca9d034220b2143d7552d0509b657a9336817705ec9e2400f801e02ec3eb86cb0f760c6a007c00f01760f02007c0bb0fb60e9405d945504da0a1c54a800f017655b42bd8357155615b42e48abd15363eccc324357850e003c441800f152a0a1c136857b017655b45558a9a84db)))) (q (q (ReplayFast.packedGroup 6 0x2b6c59c412f8b8a638451b8b26824f4d9c3a041118dca2c9a079c02b3495038616689ba817353247ca400d801a02e436583ad074a333c3ec80df82a61fa44e840b981e6037c05c800d07620de400e837706da0384bf896070e3204449b68197024e2db42bd41278f7210dc378840310e9044638c801d2fe21ee43e481110a6a18045808afd0ba1044638c81110ba2110414796f6822310dc1479aec81e7037c079800d06f200749c880e081e7037c3dc80f30636044405c800d07620de400e812732b62924c98412790ea145c089c52b0fca0042088c0df0f7203cc18d800d076202e408885cd0b1a2db44f58a2c82231834079c0df06ee581c006801d074a1f6c1d880b901e62744042845b10e503ce06f801d001a10b4c684011802228d42628dd081bf289c06f40e1954201142bb40df801a037c5b683b10172221c2eb87bb063627ac28b40df801a0e9405c80df084a03843ec99f31435038606f85653491037e00683a50172221c3ec99f3116225e42b382c70ba6598cc9783eb2ddd02e6006842911c659b405c80df06da0384300819681c36a7c0cb40b9801a10a44718df32cda038406f951f0171037e06f800c81c3003421488e31be6038400e80b881c3003421488e326d2174a06fc429144e238a069d27d24ce0c249424015951e0e1c599400d801a0d9400a8afb085259a406f80d3003a03840b787470aee06044c183b52a0e55fa070c4293069034e1b2800d002a2bec06980f30d960384d2487d90b221f5a070c4290ea61d1c2b387a90bae60bc1a6854701c208e2079c6cb0e8e14dc3eb9a49121e4f8a06fc9092f3900561b2800d0cc61a8c365801d002a60bc3eb8886802b0d9400686630d4600742eb8365001a198c08886a28023132451a400d86ca0044006817f31ae037c1cf801481bf0034008817f31ae0074069c36501e6175a067c6c50daa11f2055cbe50f1e375a008c00d002265ca024c93b0282043c89b401180222c241b24011801a1e7c3d28567085a0d94055846f019e1a9c089839f11de0124054867d0021033e1b2800d0f3e02ac23787a50ace5974067839f11de0124054849d0023049c00e8010819f0d94055965d26d202ee00e85d2815700343cf8567085a02ac067811281570d94006879f017608dc055853301be01249f18a6d1332034c4d9950706f9037e05585370a66037c1b240ab801a0d943cf80ab0222027402440ab86ca00343cf8111073e012427a80ab2d0e11f43eb87c9110d02ee05d8a3d287d049e19183b4822700740798364819f012404e80ce82230074079c5d32cca221a070cdf309a2231c04a40df803a01b2067c049014628ba024c8ef03c206540c9836111b10036024800d365e37cc05cc96d00eb1fc4039c7e917f501260068073009201d4bf880c5015b0de4458404986ca5fc402496410ba202fc27980a10b3902163f887e9364d01ce1b2807308e60034bf8808506360deca1f408591621f1c2e6892f153501d61b2865f0a620034bf898a906ae1634c1787c714d901ce00680498cbe5fc4c54835700775fec51c4017b4f62fe2008c54709e6174a006c567001a62b41b28b09001a004429b8015803a0e9c54b4011801a11cc00b8365001a004422589090892146c32f8015073e00660d28a9c802b197c1548449002a049c39382ac802f003400b84730cbd005e28d800d1212112400882a90a6a24b40ad804d089603849aa80151146234c49d8821104a204c40d99f7301a27b437182410dfe122c2468fc91f9a4bf448c808510a2093200ac72d12be2c32008c5672e9500362b3856506ca146c00685330a6e14e40088b09121220b4b3483ab089611bc2318469276e005435d801724ea4534939926d24d643c41db848f07d25f44454889d07aa04bc34d80ce802f2a8c3949297251e43ec16b89f311522264409881933ee0accb1c4015905a26ac00c84a5090a00547c0927524da49ac24c83b713e622a444e97b324a6076413481c8802b08541d58aa301d61ca48af9297251e5f4409780ce80230d94584856506ca005cb34800d1212004400a83651212003429b85390aca005cb34844b002200ec234896f08de118c2b380730d7601240b1904122f6201486881b305f10126028887f0092428485483b70c4602e2024c04903562012024c0490356088a039c53912de21fc29b85670aca146c4d58019090a0854039804902c605a478d80ad22ed01ce85090a90366188c47a85ef0be615e43e8909f15720a62024c05101d201240d5917a8077428c0d5917c802311a42b296690a7214dc2b3851b01de1ca401d80df002201cc0b19051233a436c8db83b7091e5a34c0640118e5203bc43f8075219642e481b8623080e123c008946680eb1ca403a81ab21b6123c8db40758e5203bc03a89f3019e226415a881913da06ac86d40df88d2118c23785652cd214dc2b389ab0032121410a80df02c605a479c918d015b12643d199a1014a5a440e780ac81bf21fc06780752171033e0288a3a80eb06ac8ce403ba34606ac85e401786ca24240068537125a14e42b385650a3628e403a8b09125a188c225847500764bf44d692f7002e03ca01dc44b125a188c3938fcf25ea4bbc02883b700765a3c39d403b8892058c01d80b9856e06f203ac623121211240b1803b01de1ca439681bd267620cc41b88a700ea) (q (ReplayFast.packedGroup 6 0x7c436a495582a20554017811f2d9124f61eb84a108b50ece3f483b291031f1c3e480cf0ba121ae15b89d0908b349c72a884518e1219e8c487952319212ed878680844f1e5411347ad8fca6c62399d49514821eba268d72d1b190ece3998dc8835706ac3d642838c6e18d485f81a109a107de10c8283076607dc42588668ab721fc86687ad076621ac208886722a6495c440855a883f2a4420f493ba976150a49aca2d0c6218dc3d649318f2e46c2497d2bb25d2097c85948a9a25a067c8dd489991321f9c45449238342431248dc6370c6a067c92046818d025eaa487c13b02720224c1649098202246a0d8c1b124550fde12b83f688d711ac7c044ed8f7e67b2067c5dd1332033a0b3c4ed02cd188e36886228f371e6c8fd462b84d609e436c4617a686469c2859328836346f487692230c56486a0d3d927036206a40d39042836341940d8913c8003012c000426d84da121c245911a82cf059c30b8161224d06660cc9276835706ac82581a1228506ae0d5819f20d91e6e3cd903f034244e23cdc1ab033e4182349c693253210449444693882a103c94541998d26280c0cc8d3088d73d840cf8f1a83334a643cd929e82cb11ac0cc816491b323644ef8d4882cb49e40b2816922b123f62459118844f089cced42898d3e0a2247ac16b28a123662628da491a719f438d48c7827604e4b039694918306948d648a98b4e16e472c48a791225bfa451cd0b19e2242c66e489d9ca6242c6be48998b4e16e472a44fbaec204e427d937090eb0b3cd0948138b4e13c4167818d1025216e3f88dc8906707bc419481390265cda422ce95271a37c2410ce351a0e374462c938d1c29206640c8821035e068c8314821a44606848534819a3fa49c40d490788cf764e433d81af0346419233dc67b23fd1c2e385918b24f606ac857470bb1fe06b40d790428cf706a483d452f8a5e097218bc1f3070e1c0c32e82cd0f021c2c499867b10ee149418b481589d2263a3b3c78911891ce63f28e0685ef0f9c17b470b8e160e1c166959734991abe4a887672b421abc49147058eda1ce2063c5e70f6a1c14063480b8486653442888e726ee4d6238fc6e30486063440385b1086602dc38f44c38866130c35f48058b5a216a3c8ce291216357239fc5130f22270239ec2cf0eda204a248c65d09211ce632d81dd15c91cce63e8eb51a6e6c9c4da4721b0de500c9f946978ef62052261c7330985161616a83048a5f1f440f043f18e220fc434f868483ff07fc3508686898f0e04d0e40c787ce197427894f31422208447680c7047e244440282ae89871cf439c873f1026161224ac7b7059e1db4b114491859e2112230c5c708c1091e2d997c703e65172065c3e70e0a1e1432e84f10bce10d440588ed11d6230448888d7092a124426389570a4e14bc39084c30d2e5edc5078a951032091c06548738f621d942e295950d35216627482cd0eda6422405c5e7101511560c2845490a7251c473894d0f6213c42d99964902b13c40c685e7102a202a422c131289120e61da806b0f5d20de5ba83b4906b5a741ba89dc838f071c18248338e221a1a416c78913b5208621a93e92f8d206e278865d13b5039e07398b12c3d205eb7c832c902b0b3c3b088138f6e6a62405c18d3289201e2789936900b07bc9f646798e0619e43acc4e92c991d06b26894480db01b42cb465f9516197a230c4611c5d1cee3c482d312691bbe94d92430342430236acacd1f1d0e160c684e0824f0e14093893c8d8b05eccbc469b8dbe1d943e144558e824d9c22a46619f263cd40d58ee084bb0974377907d033e411232fd14f20f606948ff42df953a20b40d0865e83a3095416f81d08c5703945714477a6361cb497544038e921ea2173c40305ce0312201c4770805006622480190cbd18961b3837c8c471ef436386cd087664d230dc51f0a3a471230bc4ed02ce45622eec097079217722f9ca630b3517be04898ae8acf124c108456585522d122a8c4b1318e12ca2a7c7ab0e960ca229ac4270ac512be25798948a6727d401698448a631e843ac44f586162882268c637248113262e28bbc893b221c00e89d0891b1b7c4ed4473ad6e1eba001c08f2bb10006b3580010ff62064001961a88b70404c6795752ca911561c2947287f761f49cd43f58de267821f5c10731460b24cda822d06890fa621d844109b50f66080964087ab0234a0443bd84120caa1dbc7712d590eae37883df09010e7e5a48a8717210dee1a187ae86cb2a84b36436186820cfc04a4357b5962e3a191c7e517f10c4631a901c85f7196c3db82cf32664d8217cc8531c9a15442a58e6e85af13a428742b785ae6c9215ac2b5056e186c31192a085af18ac317862725310ad630b82b4856f4d3431a92a4856b189c31792a2855b2fec5c88b7b12162f1a154cb391662242c599428f812e0f644cd8fa0819f033cb439950849b3e440d08ede8493465491881a5216508ee1ca943117fe6cfc19541e183c2457484381a5241508e611c823b05020a14816423b926240c211cc21d034a088e1118281050a4392111d0e90506485a10ec66122e20a0c86941e183c2451c0d0904e83c306ac0cf907083b3025c22a844f1db1073e07d84e281df03bc93880eb210903be07780e9214d06f604b8413080e40320d9c33113ed058e02980590965056e5c08b53172a) (ReplayFast.packedGroup 6 0x1634bb089d287f703cc00d858d0b26655400886050c0659742f784db275e576451583fb08ea0df21fdca2b317e262c37a84810846558411d872931ce1aac2ba409f880e104480340118892004404f84a1281e560c1fd44a1a81e006cc509ac5349111261d580111336619a1d5c0112b06027c1d5940f07f71ab422443ab803616342c999550022503cc5083ab34910cb63cc8eb88023027c00d80110c020cb42c683fb14561284394857532ea1fe443544a180360cb42c6809f07f66924515995508eb1ca42ba842b07aa59e4378880e87f7006c196858d32aa00444cd9865324a6414046837d0de20f7ca0c432d813e0cb400d80110c0215b418c432d8036004419684a10202266c1fd98ce865b006c0088601013e266c1be856d065a21aa15cc7bd283e18ac1be4011813e006c008858d057228ac394857507aa5a8c21ec72d0a2d0ae600882b91336649215cc01b002216342c99955133661941be9905011a1dda008c09f00360ae42bd9a490b9a274426d8a2d00221f9c29542b98036183c27982b907d2136c238859a8573006c30784f3013e69241bc82b9065b173449e80c485732724d014199901208944f7821f033e483a08bcb3116ca2d2c0938b7a813f5d84bb48117013e04ec4c1997505bd059e93c928109ea471a08bc01b09f61734d2440c18cc61ef422095f4813f69241bc890e80e7045c2d7401b80360eb400d83b100e5026e4d58b8c80e701cc0b3801b032e026c32f809f018206640d58537301d0666a1881970f322f943188a2d28d222ec20f40c182ce027c03981970136097432f823b018206ac069c00d001d03060cb879917ca18d4a6c830b16ed027e039893f0137059c039801b017a2db4138802d01420df43dc86f1013e026c561998d0e2e1c5455088e32c15026e00d80ff02ce09c4039809f01a62db405e802b31aa026c01481971f5611d4060939128621a8c0cb804530b60544411851b03322f94338878f1c1e5e9c0db4199895a246c0cc92930c6227ec87b85db2515030607f827101a608ec060896c81a7564c9c882c8818350c4138837d017a00ac5b686f10d463eac3dc82b12e5a663438b8213095a22ec060891b01a5027e5b6827106fa1bc43dc80ff0c1a182c04f8ac3331a27442508719056e564c164409f96da09c41be87b90de202f404f93b30056008c3e38fab057214dc4e8808509590ae64b6861f06563454193843d045a0a541064073857202b400d939100e50ae6306816700360a140cb82b901024e0409c8d81006229ec35a42b9815a01cc00d428584e2243a0b3c3a5003501ce022813a809318c43cc849b2101006e0cb801b00e60cb41d183af04ba15ec14c816f09ce1f343dd8557060e603c4a1851b1be60ae43e381730c325404d97896d0356059c31a94d9219a01241428ad48c33065c272455789ce006c196819700e60ebc14c872d145a14b4303850306330c640d5452dacba17bc1a8450395022a62273c01b065a065c03983af0746097403a833f05322b4ca148729083d13963968a2c80eb01d4043432d914a01ca108ca29065901ce00d819700e6084427284e7020a0e9ca18850313c9139e14c872907aa107a272c01b00e608440cb84e50036084449f44e5820a0f5400c4211842201ca24dc52d174108e63dc93c913c2581cba3855711b101ce00d849b10ce560ca07807309ca277a039c8673152389ca07958300e61eec24d80ad0036065c1be8619074e1bc4a188bff0d56279451184a10946181c21b84e70db26a3418c8565117608e498049eb8fe225b24f2c1970031277e0cb89dd8d5a0062433c49b032e006c03982990cbe219c0d589ad801a15b2433c79917ca18c43948a2d083e4ea4215955680e7126c4d698a9281e560c35689d1010a219c03949ad8936006c49fc1970cbe182c0cb89d1127e00340d5493f8f3201ca24dc0ad0036065c6db837d0872126c33d9607127e0adc4c1813a927f065c5f286710f32068c924449b832e006c056837d0ba210e63dc8db727021bc409c813b2c0e00c4048890333361f1c1ef849b0871240e2ee83d7063223667c68f7103423b6a35ac9d10c3f1fa415642b9832e0ae22adc1ab0f322f9431a855a8423022409d41a3834641b40d792068347068c0d4908280371ad444c82110036065c08083af074650c4249c5031535006e10883a3015a226435a939b2aea00acc0d943100565be41d797d5032e124ca5486a30e52187c481801b127d124e0cb8fab09250b9e9da83fc842302b41be97d50d6a1eec0cb82e72b06503c07e8619074e389cafe981f09ce50c43788bff04221aacbf2871514462a7433887f111b226ae0c68bda85cf02b41be88990d6a1eec0cb83b50faa0b9c06280c3319e119cbf287c915d5119eda88a9a85cf1ad41da87d5015a0df444c87bb032e0b9c56194a908b622b2173c0ad0d6a0ed43ea88990f76065c7d5846705ce065c49ec3d515350b9e7d582e70cc6124a498c0fd1af52266056890e8d6b183430588992b06503c35a80fd3152389c4cd95fd2aea69243dc86f1127a4ecc355844993a20214224486790ce1e6449848999336243cbea860b0a36183424281971356274444c808521b2456c8a2962b0c6a44c429b91ac9357243c7d589d1010a0034256499b86f269224b7c0290271124e3518a9a88db124c047846c92bf))) (q (ReplayFast.packedGroup 6 0x15ac0b4805500821cb4db44169829a191c3a382330f4a033c2b086630cca6a7432286cb0f3a054c3aa875333ba184c3f9963504b2025c581840f089615a42b5803f00265d340b48991325a0104ba0819936d10966059841b1e0108ce3aa87470ea6033ccee818e829b053404e809707921b443a38259050603f452682330f4d0a0e12c82b884d33ffc7c642598e8e09640a698ab02f3033c32a404f809e01347a0414d8e8e1eac1d787470eaa1d4c06799dd0caa0ae4080847105221752067c269029a033c31c82830311033e3a387ab019e05e418c959d275d033e3a3814d04d2025c1e487530d8601240b7858d0c76033c0c7c01d0ba905360a6809707921b0c3a382850c7215ac2b4863f339211e4b9c818f06590a1614283198da605343aa87470f560e8c1b342858e8e1e9c0a681a9b6a2161a0a6c747067e18e43d581a90e8e0cfc31c87ab075a1d1c19f86390f4e0a140a69b510523623c1bc80c4829b1d1c19f86390f561e9c331863b2a7a5534148840504d20c64db4828519565674ba083a31ce20df4bd0825b00de0d040a6872d1f15053604b803f2f460534b8d4341843e08647cb433f86320a14134809707921b0c3a3941f33920ae42b585690c7e11e4b9c832d894e01045834319850a53742d78025012e0f2404e82690da21d1c15c856b0ad218fc0208a4d05f3022c58942b98cc61d1c3d3865734a21eaa142c269050a062431c816f0e8e1eac0d4d59d114906260c48ec91f1e06a47ac428584d25374141c0490e8e5fecca387aa84d319047f44259875e1eaa11cc6d10ea66a4c2538f731dba06947984167804a059a111c675159508760bc83492ff204d20f2c07f00fa6b920c4ca5d1ee606bc763416982d23e0c0af8f3c82d305740b48f4482cf01ec09a4123876e14ec9e34113a32249fc0cf922e8213068484c40dd80220ddc45840bd8946073a056d0c511824922050c09707926414c928478810b507c4af4075a53249040cf91a480e757f4062993112c10046008836d1161016e40b832680935c8471b401b831a2e32008c05b2702006c00883ad074a0ec41428073015a0df409d81392c0e02440478089006200bc014810b03ca0b2404283db130601241499421065667c44e8807514a50126071896d0afe0a0c0248693238e496c0b39653104902162e684fa80e75d8402dc0110762004400d80ad06fa016ccad80bd16da028406e405b80360044056837d075a01cc2bd865f0b9a021430186050ada136c02d408580360044056837d00e615ec2e689d1010a04241618113135a12b2089c9d109b62c8c30081ab0fd20be2084caa1008a0d942bb84ac80e7006c00883a50b1a01cca1886a30bbd01ce008801b0b1a0eb438580ad06fa0614039851707ea044c30089d1010a15b42564073b1a615d43cb83b317c9016e0d5832d1459004602d80111262229402d8011003601cc0919a5d0312031421d810883130044091801b133618140c48073074650c4296953b15350626048809306a1048e056805b00360624091807328621f641be86c10d9a08447d585cd09260312108d9c30f95062600d805b00e6004419f8341133606241be8a9b31ae21ac2e683d50189062608098cf03121334bb841899f565f34c40414d8446067c10e412387460042039c05b0b5e047409180f30036163400884490c0618140399a5d0a0614b4c3282b706f220fa039c39500e5016e00888a500b501ce19f821080b7006c02d8605002201cc0a69583281e0ea451194310d5600620a6c29909ca15ec26d85cd116101ce00883af0022006c2c683a300b618143018a2b087a03cc296965d14521f649a886c10e961f2c458405b80220eac02d9583281e35ec08288a513b9016e1d58011114a006c2bd9a490746173412e89d100ea02141a0805b145a12b42b68601113d016e26d860112c60c62008c05b0022006c03980ad303e57f4050810986fa03762e699c32a0d004600d80110c0a016ca078a232b0601ccbb489dc81b705c44aa405b876a036c44c80110faa006c302805b01b603742c586030f7a04242e6856d06fa18acb96883e821300443ea801b0c0a016c06d80dd00e61ef40c4837d018a030c3e484672fc9037623884da81b7006c02d858b00e6004430286030f7a0ed41ca87d5072e053412c80db021203741be84390f8e04ec09c999b0122023cb83802f07ba079411c40ddac0e4e043de83790bae240c3ba999a81b70374c4680da84b328b432f832d0ada06aa0a6c7bd2cba17bc26d95010ada055448185cd08de11a435d813b06fa0a6432f816504b609a4606855b0f35016e039801b283e004430286030f7a0ed41bf87d5072e0fec02d86c708f602b4cc3405ba83e0fa43de859b04b218ac2b6874905722b0415b95070a56016c3c7814d01550fa63de83e90c56116a1fdc57b0cf6581c12c83e9056e2f943cc81a3051f492413ac92325410966a0f87bd0b361d24ccd4073803600443028073281e6474ac1858d074e50c451186ab04b2619c1bc987114290966a078a23067101ce079801b0b1a164c00886050c061ef41fd8073013a16bc13a83b50faa0e5c147837d018609645618a42851f18ac33186a30ada134213ac11d10da58d4b3384db324a10a420e842b04ea09ac379866908960ed43ea96550026132c5358e3d0b720a3a1fdc01b07f6) (q (ReplayFast.packedGroup 6 0x5e14b2184bb34fd04067d597910052010433186a32a6e5d1c1ba9381118e076c45d8e67179d01be02786450d9618ec3eb81530c9201bc0b780bb80821f8433186a3012e284c00b80ba80df1d4c3aa874708e20404c5599dd00de0312027c04f039606a43aa87470ea618e4bfd99dd0bba581c1bb85d48353072c0278239035109c63f0801684b31f8439c42398d961e7431c864702a60e9433087d11da5072e027863900821d4c3318665039605ecbcb960706ea5f54aa284b7011a0f4c55e41cb8da61d540d49b4916da656c13883a5075a0c142e7862481730f4465f40678082198c734404f8472019c12c85cb0b9e0a0ca56804f00ef0ddcbb0404faf2e06a468a8ccb009e6d2400980510caa17641bc86130082198c1bb813b01226ba4ba38077108a02e427581cb0e4e4eec200428380ce09640b7c5cb02de0db40cb42598b9e0de4c9881a880cf019c11cc3b1035106763f0832280cf195403385dd033a08ce2c685d480ef01dc0208097007e198c351974728ea510c2d2419d80ce19542ee85d50082198c35185dd0bf2054c05c8995197d05e60209b6080cf1b2c3698179295a5e5c0d48fad04e203fc68a95451996023c03383a5055d05e6020866302f2656c0ce41798da61d540d49b4904e20eb4182817883530104331819d8d462bea0ccc07b00f2070a0c7c5070d71062632398a881fb03f404b41878ac200320bcc37d074a0d9a025c04b30163f9a0b4c1691f1a189c7c741698c5e0c420a6c1491efe03ac76440fd8a0e143479640e7958616ea05dd4a7204102ce29e8154813f025c5428aa707a22b1a043c09f012d01460cc8f9b1f19012e028804b1de901de04b840f0822403a020c04100ee021c0bf98ad00ee021c0bf8041290a021c03b80412b062c4a043c0770082021c214800d212e06742b740a1a04640443108f8e810f02843a380870f520d2c05d40a180ee010400680a100ee010436587f30166198452f87d702a502ce050807700821b2c3eb80b302a5028603b8041001a010436580e7009202840b740e78e8e021c3d480770082025c1e486d101ce027407e937d149903f603b80410b1a5374304860b28165e8453840e7875a03f453880e681fb1b2c369874d2f42304440e831d054d039e3658f9f0c1d02ce3318665353a1fccb1a8a5f1e023e4c80a80b30c6e2eb2067c00d0add02eeb038076814316342c888b2810f01dc020800d00ee0104331975d367501de3a387ab00ee02161a588a480ef1d1c3d58077010a0234db394cc810b01043a38d7b0f5501de02080970da21d4c03b8085010e165402482691e4a02842a0837903e23cc48118f8f1ea2142c30e851f1c85021e3a387a70cc61eac07e80870082025c1e486d10d8611f45844087810a01dc02087530cc619940438f250a8202ecc1494cc81771d4c79285412efe025c1e486cb0da2382c2588f472c6a39e45628e431c320f346b080b302163be47808ef51dce061c77e408580ee01043a987550e8e677405d808480ef05a403b8049010a025c1e4809d0da229343a39b510f4d0216020801d010901de3318747029a01da043ce7306f23eaa03bc041012e0f243a987470f4e01dc2c6982f06f22204da8986480ef0074b9687470f561e9c020809707921b4c3aa85d300ee180c0a983a306860d9c043976d14cd01de0b786cb1f3e198c332982900821d3430780cd18225c1c1a181548083025c1e486cb0da21d4c3aa86c30e8e184c067804100ee05e42b0856b2ff604d4cee80290312191c32584810fae67243f98153094e683476e902320223dcc20d8eff081e114407341898eaa1d1c3a980cf00ee05e4bfd99dd0082025c1e486d10d860624322847d031d06660b6816b1f0501de02080cf012e0f2436887530d86198c33280770b2a120402481990ac2192cd4e99c90fe6129c11c98751dba3cc481190112012387c77f80ed0351066602080770092025c1e486d10d8612043a980cf0b2a1b2c3a3864d2ede1f5c3d584a702a6408c1d487d11fe501de00e80cf008205e432386610d961e740a985610c8a1fcc04b83c90da21b0c23e816f0e8e175403b819904661ea41d68afa846715a42b587a5199e191432386d30eaa1b0c3319b510d4e547411e845306f9066636886670cca064453a41799fd205e40b4c6630e8e05363d387ab01fb512ca9e4041812e0f24368814d0ad6010409a802902d2066407e864b149906660b4814d0ad6010409a8029019e5fecb0386630cca1584d4e819915ba04041e041998e621d543a3875333ba5e5c36586d1300a0bd405f84bb06f2040422b826d1f0e2ea20b4c7550e8e1d4c067814d00825feccee86630cca1584d4e86cb0c8a1e743f9815302d25574b1a82590fc22ed20b4c2f500df0de42ea404182d2053402081990da21d4c0678595032e0dac05040418da21d4c06781690b2a198c332814d0ac26a742b4856b012e0f24361874701fa192cce48479149a5ce4c0284a70052010477f90111e62408c804991f00de06a620784fd1ea1066606786d50fda1b443a980cf0b2a158404b83c90d961b0c3eb99c902a6129c20d96a706b105a60a685690ad6033c3a987470c8a05a40cc94fd032e528c02081a915f506660a681690c8a5904cca82f882d3053432286470e8e2c0c0b487a9075a27fa0b4c14d0c8a1d1c3238b030ad2) (ReplayFast.packedGroup 6 0x1db4d3640bf8baa16340d58a2d082a02fc0b280ab2b3a004c2ea858d0f7a28b405f865f0b1621fc3c5868d018a0ed412e80fd06fa09cc13382bd0d3a1c6c46980e30cfe27e43cd830928c503f61b5836704a202ec41084c1153d03162ea858d15ad02fe1d68ad081571d2c3d5409f8156027a05cc13114c902ae00985d50d821b1c3de862b0ded027e2ea86550bf217d42fb85d50f7a162c05585890b1a1764346859f16da031405f83b506fe1be407e87130726027c5e98ba5178e2ff45c8949316f5027e3a1809f017103f61bf83a12b7a039e05080c981721f845e28bef176a2e3c5b084c106a902fe00985d90d1a0d0c1a583a30a6206d405f9b350e260324050cba501422f1a064c0c9002b00543e78116818b17543de858b0156167c1b58369018a023404586a70e26037e06f80cd81721f845e28bef019a2d8206fcb49174a2edc3908b2c819b4e3459540c9822602ee05c87e109822ed205cc7e1174502ae009862b330d02865f88ea917f9027e4ae895928da24443fe809f295e2f345f58957175d027e5df8a371789025e10e88a4810f17cc4a440838ed60bea038c15d027d01be2e2869a80cf17341fa40518e2607fa027c5c708bd012e0e48a7e8093058446a404188161ae2010c42914ed004e0258013004201c2009c04b002640940108ac30082198c0dd40138042013c0258013012e0f2436886c300922b24ac5814d01925a0a024c04b0026025c0bc9025029a5e5c1438edd00a2114480883d703b6132a010c0210026012c04b83c90d961b0c3a384790c96190cbb787d70202054a010c0490026012c02080970d961b443a9866300ce190432581790b2a1f5c561802102a6096422790170fbe005a033c04b1586012c024801300821b2c3688753013e129ca0f96bb0b2a046cd2181530c8603f40ec87df1bbd0126009804b012e0f2436886c30cc619940bc902500ce012423c96a70c860b9c0b740678026012c36586410fae2b0c05d4049812e104c3098013009640740248edd029a5a0c08a810b1ea2014422890110c8612e47a387950105014602580132ed2010404b83c9295a0c0cbad9b471c01012600982870299004e0258041012e0f2433186670026012403e805700b207940288f8f2c2e3e545708aed0cb2079c1bc85bf160901460248167009201ec03f8013009601042bb808701fa09a43148aae809f0104ac980668093012402580510026013c0f18041009615b404b83c908f22b2436586d10ea61654c3e860114310146009804f00de010433189050b7a0142037c04f0092004c02580410ada5fc4ac980671f2a01bc80b935726da039a037c041012e113c31680aa809f012c7c781490092004c0208097079215b4bf895930a3601bc04a842908f2013a037c0970096019c8128413007e198c333815902f606040ba8f311fc63d44086822910920c1c186820f1f75013e00980410cc6012cac98067204a2414bf881cb009e6294050404f8026013a033c0412f3d01462dc82388093012c00980410cc601240b48904809305e402585f0802701043a9804900de004c31f9b012a1d004e3098087009601040f2805900ae015404b83c90d96014456488f70026019c80085072c2a25aa009c1bd0026025c01f90211eae063c80640879cd601040f2805900ae01540258663204a3eec8048fdb044501be03780490096025c1e484790082198c1418087002e171c0d4408780a60164066804b012e0f2423c804103ca405c781844f119229f2024c04b15860122037c04b158501260bc8049010e0a14025809707921b4436186630cca02e4b5382e70c7e1b2c3eb81530082025c3a980df0a1a09c40bd806f319909c6020866304e23cda05cc6cb0c7e1f5c05c815284b3010412c40b98082025c06f80b904b10a163658087009218fc3eb80bb8176054a0d4c0410cc61002024c04b0ca605e404382830096025c1e48479008201240d49017089e09640a985fd001d0126043804b012e0f2423c80410da2507ca688abd2ff60122141c04b02f23d2a11cc0410cc65d920e5c04b0daa0126b20804883530104331801700ce26542e085ab1bd905be02590230082198c3519025203a1d4c29f90090a3a35ca0a6c0410cc61a8c0258097203a4094798850b00cd040602086630d46025c05d80df0a0e09c481040df8082284a05dc0410cc61a8c02582712049021e02586510d96021c2fe96bb0fb255fc06f97970096194432b82ff0175037e02586510cae0bfc02086630d4602ec18e97470daa03f45e140bb8082198c351804b08ae132a043c04b0ca2195c17f8087295a5e5c1eb80bb0096010433186a309965d1c04f40bb8096025c1e486d10d861994ca996a72e16507c308409f9bba381c2e18e6c810f02ec0a9405180aa016402081e51cd6027c7339001132a2bca025c0510096010436587d701bd01bebcb854680a3012c027c04101b9012e037804f010e3b5431d86450c92184cda483ad00a25d1cbcb8ed50082025c01f866300260f5c68a81db1996012c7a394751d0a66e4b0a4087809e01bc32486450c7604040a680410cc61a8c3098097007e05bca5683772f2e0144ba39761118e25a40ed80872e9a3d1cc2c88d882df1914365863b0fae010433186a302a605bc2e484cf3116385a0b7c6450c761b2c36887532f2e17541eb859d03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a091d24b0f3248b2009c01302450bd6009890885cf004c27642d1802614c2162c013095d0af600983b68573004cd1842af802629b2150c01330110a76009829c80d3004c0344173802605ca148c01314010a1e00993a0850b004c502428380260c6a139c013333502a600980a884e3004ca08424f8026093a134c0132b71099e00997e484bb004c24c425980265fb212ac013278908ee009968e8473004cb4c423380265952114c0132739072e00993d28303004c36c40c58fc2000c02f84d709b2133c31d859f018a135c26c84cf00ea15e455f86912b3a1eac3ad86df0f86251c4739377030265045e341819c2a36a468399170d7a1ac2062c46f08c6031400a80bf0227004c3df86910f5e52f4a4a81130cfa0a2436c969504a209541fb4113aa4653b2062c579310e072a02fc5790ba9005616c838d06c20ed419283270296247a001c003018a017c00a85c917ba19542fe85ff0b92044c0c08229359a001a114c5c903cb6b745ed4181822619542fe85c90b3e4e440c08b6f170a2f24d4d8b3c822717245dd4003818a00542e48bdd00be00542e48003018a017c00a86550bfa17242cf839128622f245dd8b6f17b213a43c4865d022656742468b5680070e6c00140c580be00542e4859f0caa17642ff85fd018a2ed45e289b917a253d447688f1122250b40f28b79359a0e545fa800301962e3a0f2c1e517ea1c3ca1893912dae0dfc5a38b8f048a0d720f2c32127222d1a062c05f0caa17f42ff80150b920314d6683950006001c0c0c943072a6b34ace834303c9031602f86550bfa17fc2ec80150b3e03140c041a98fd62e320c0d391030206a410ecba916fe2da4d4d8b3683032e045b581811671031632a85ff0bb217242cf80c50439088e5b482cd16a1087608888cf291620044a886df2b4207fe1b4847e82231fac5e140c5872250c42fe85d92b3a07fc062948b10020dac4a898e102222832107cb5d16960c8459740c58bfe2da436f80c483ff2ee45a98b6b178213c436f865d1059000ebb182d907366cac4a195d528624d4402d8003041907963d7823b076a0df4b8282c512a9017e02f807483c72f14cfd8bb480bf079400a85c917ba017c0f281e3002a1724a6186550bb20a84ad6859f03fe2f145b08b8f176a13aca7a82cf031a1cf43e7868283ff19542ec82a12b5a167c5e28b61176a13aca7a88ed11d651b40ff8b790f06079a0ffc34306d61ebc595868d2ace2fba0f3cb61118a2fba0f2c7e103c72ff403a801500be172432a82a117be17640e5cbc7176e06a636f8a0c80bf01d400a85c90caa18442cf81a900be2f740f18bfd03960d0c3d5874503ca1bf45c7838517a1079600983572b720df20f1d5bd17ba076e5fe81cb8dfa2e3c5e88b79031a0e0c270405f8b921954308805f06d2530c5fe8bd12c4a1e045e28b7916c20b341b58b2b0e0a2fba0d4c0150b9219542cf81a9039607663f08bde831f063c3f08bd2831f1b7c27887e1157e16044008951031d072e3f085d903b2072cd418e4c83b313c43f081cb957e1604400895100de2f1a0d4c0150b921954308859f06d2017c0d485c90caa184402f83690395017e1a1836b126e0e343d783b500165d8c02f93cf35e9072e3f08bd30fc22dec32a85d90fc21e245e383ed059a2d8a0d4c6df0fc239646948e771afe6a0c416865b1d2d063ead08b62802b063c00a41138fd62f6a003c7eb18062e340038bdb179e032c5f940c58bfe61fc5d58bb116a21e1440d4015802a1952061c18d098502165d08b8d17b6201c5e74015802a021403a85d50bea17dc1e481a92b3a02ec08987e1178a2f445da8b7916c22e3c3c084e92b920b4c062408586d6021205dcba517fa2f4c5e38b630dd62052042c08500ea56741be4085802a08cc03a83c9010a0da42ea85f50bee072c073842707b600b406180bb1459072e5fe8bd316c62f1c5038814806700b40198445148906d609c813b006206d20dec11d2d9e05420ddc44132ed06d604883da83530d0c2394085ad6e02120c7c6550bf217520c0c2d30702563a0bccbb116fe2cdc5d58b1f0cba1c1c35f416f89d20b420b4cbc7176e2ff45d28b9116921d94230416583561e6432f415397a217a45ee414d88621bac3d889c7331216d2097c6eb178e2cb45f88bb7025e02dc1e88431151904666fa84c11c59037e3c282f6802b037c00a8119010b02143d740b9859a02e208cc015023217520a4cb5f1786126cae8413f888266ea08cc6550b1a039a027cb4b16ce25fc5b5804f16e504565aa8b97133a2ee40278bcc81cf2a6c0738b6d083d039e3938a9b16da28b200ac01501bf175432a85f900eb067405f401580ea17543de86550bee17e42ec859f01be00543b880e70f55044e3f08b8f07062de2073c0130601005645281150d1a0df408982bd01ce005405041138d1a044c1da4117972268745bd4115af2e04e445281190d1a0c9c089c37f01cd037e2ea86550bee17e41b485d50b1a04ec09c88a50232044c2cf83b506d60e3c06f411386d60e94af4804480eb175403a85f50ca9042e5c6838316ed04066f08e1527e6319207ecb2f1676237459c409f9b5213046ce4075813e175432a85f90bee17542c680bf017601d205fcbfb0fd62ff203ac7e11426650c03a409f813e02fc32a40e38026163c4cc40bf8baa17e42fb80be818b) (q (ReplayFast.packedGroup 6 0x2f1c0fc8a0d18b102ee00380c106ea158400787c10fc202ea062c3b506960df2060c0070ac2191431c800f0f8217542cf837d00666a741a583b5074206ec3f080c0807700ec16f40c38e960c92060c12f1749027eaee82ae80bf621c5569887083617a45d4401590ba1ca400a404f8f22367a00dcc9535be3312003c0070036027c02785cb0b9e167c02f8d971baa1edc00e8df1121635441bb9acd013233f46f784911bc5017e02785cb177600745ed81e529f66aa4d668099175617645ec8bc9086220aa027c5cf0b3e0ddc027805f16fa2d3c5ca818d048600743588ba1111e242c4008b67282656da02fc04f0b3e172c1bb801d00be030c402870104c5017e12d8b4d17022e3402f8b6529f6250cd6681790e422cca02fc2cd0efa0cc44dd994f10e2197445b8b8b27e65b0c5bf404f809e173c534404f86ee03044a194fb08661ed42e585cf0b3e6aa400e9acd01321764062886311d623c440088cd285a1b8402f80fd01920914358804f16b903265a688dd170503165a98bc3174e2e0434b8bb881830de458d8b211632242c05cc01d1651027e1b68006809f197438388108037001c2e785cb009e0db400e801b012f025c5d2401b803a167c04f86fd0fca2f6c00e801b06ee0de405c993b11e220c40a440b99b66030c631409f8b3e2f7c37084bd003a2afc219809f06ee0de4b0880b909d664ec47688eb116e2334437845d016e310c61189af02621cfa05ccdb518ca030c38e880a813f00745fd406b803a2f0a027c6550b9e172c2cf836d29ba013c035801d012f1f945d0406b809e01ac3f2801d17b501ae00e86fd0fca01ac0618379165101ae00e8b8c809f2e9432a80970dc2013c72c8dbf0f6e658c03583790bf631cc08c8e2d04863dac9f886ff08624dea027c5d9012e2afc219858311da22dc1bc80b93252013c4028b26809f13ac2ec804f1b76310c2fd809f277502e66da810118ca17ec38f8e4c812f007474f8e6f1b9220141bc8c7c80d739dcd41854d2a163a5a027d55f1b8d00260d5809703c1001e00385c900d6000c31d80092ada54440279aa92da2159455d8085119e04440d4806f048a253c4a39377290205345b34085971e2fe4d708bc4809f000c03580090c76544400385c92ada5aecace87db34fe1b341bf8395072202142c794eb009e50f45a38b8f17ea2f145e88b610cba1e142748494810b16741d194ba809f172431d87db07220e541bf9a7f2b3a5444ab6859f030a163ca75943d02b61b7c3b2821d0f86253c4a6891110de021426f842b009d02160c2808d01161a9c027c115009e1ebc107832f01c1001e003806b00060024042863b2a2255b405c8bdd13722d1c5c78bf517f22ed417b80cb347a2f4404c8b78817318eca88956d06d2272c00b8bc517ba2de45a38bf517f22d843af84eb0f6a09ba04bc51f0a3a22a430d400780d6000c00480850c76175426b84710fb655b41c88197000e67d4bcb83a505321ca4351841e800f55b40034085800618ec004956d2b3a1f6c3eb83910d821b3c2ea84d909ae11c434887af0d4e52d411b827a80d70024cf88003099e175202fcbf3010a2d145c6865d11da091460c8916801301d40f180b9000618ec25e859f00be567400485c9045656a4035834302961ebc537868d00160ed449b82a280d708ac20e95a909e656740ed9a7f09be37e433794eb029e022c2ce802f03d228740664009817200245ee405f83c602e40048bdd0182000c1a187af0d1a56f42e4859f00be01ac1da837f071a032202fc00306861ebc215868d297602ac2e495bd0f7a18ec25e859f09aa6ae402f97610066031404b95d9028e1c4415c86f72b820d5c0f340c18006002405c81e317ba172431d959d018269fc0aa813b0f662e8c5e28b79176a2f445b084e90f0617b43b68131059a44cc8d78f331242148417440c1800618ec05c800917ba1724ace84bd0b3e134c26a86910f5e52ec3469ab902ae5d840608183106e0a8e1bf81e7971e2e8c5e28b6106aa2fba0f1c0b917f900cecaa803282d75404091c2a3053902ee0b580ba8173002409180b883b756a427996cd033a6ae205cc7e10171067608e94eb2a82548a0b5cbf1174a0f445e340b98b3e000c31d80b90baa01d427984bd2b3a2e945e38b631b4e253c45b816b176e1acc5f8416bad9a2fdc5f8868f014102e600480b9024717240ec40b98fc202e2062c3290306158a05cc0750006031405c83430f5e01ac1da837f071a0e4c0b440b9800603142cf812317a62f1c5c88ba516f66874375837f017220e2091c59f174a0dac09740b9865e0d2c05c8b62818b000c05f84d509a61a443d7868d014103063d783692ec2060c537835e812f1ebc1ff9705037a158c2a7405f86d60e341b186f7076a0304a5a40158cba09149fc4009800618ec2cf80c500be11a426784d909ae11c400a86130012146c17b8579032e2ff408981e12416492c91c9071012e1044074812311e9002617b8579032e076c183836117fa50ec0f0920b249648e48388123245a5e5c0b5803f082203a400494f927d64894110821b2426261490e41138bd62ed200ac00300be135c26c84cf018a18ec237846303c60054089819d17f9078e0f1838d06c20ed45fe819d071a0dac49b87af0fee0faa0f1c59f17fa1ed41b481e3178a2f445bc88eb09d61e040f342f7831a) (ReplayFast.packedGroup 6 0x666426f843b0de2084209ac07b004a04d403d807d00f201fc14c89bf133e268c2f48023004a065400482df0af61fb4b9c84cf0c21002616f899f02ca0164012802300aa1924bc886450b9618ec0ca816700110b7e03d807d00f201fc14c82c7917a26fa15cc7e900250a6615c829913450ae60b2807900b2014c03f8d2b0d6e138a14cc00d0fb615e44cf800d34361764d8189b102ca12f403c807f0bfe137c4c8988f086a13bc4db416592f2259c4de829902ca0abc4cf82a3360617fc2fc89b11322091c4d180cb04b6261a157c5fd0545059614c89bd12f201ec03c807d00fe0abc2fe8164855f26f401180250572065413189a312f20a6431f863b133e0a8c1578063031a261a15cc29912f217e4151429985461f6c006c00d004a008c0c9836d004a0034011819307220a8a006c3a7001905963f089be801b0ae403d8079004a008c14c813712fa261c1d182c7003a0de44db939b02ca15ec322800d12c50b1e1bf89bd04c61b7c1768977072e0a8a14cc37500f2008c9cd8167074a0ddc14c897105460acc1cb897685730e441b682a2804f01e4013807f0cae0f7c26f86f106e66b4a157c05900aa492491e85212379098e2e28996848f26044d8899f132225dc12389a28423172c10840218ca201e415682630f962ad40104063873a018a131c07b00fe18fc13142ad80f201fcce4988f156a137a151c07b00f201f403f89bf0fc226f2145c01d136d09ee303899084e3016402a85fd3175096e1cd825a80c7018c549827082c717fc0b1426f8bce13c4293426d91fa4cd2131d33f0ae5096e16c90e2849f0164029805523d2122c86e421d8ee64ce2107c05900a64d048928489269507e602c80532676123c88f41f185a26b020f4c26d224507963ab874f06760a0c18241e38eda674a064c63d0191078638c87368027127400980f503c9004e00987bd03ca07a44d38be70dbe078c5c381e117d20e6c301860514c62f2c5d682bd177a2d645f085c52b42253c488989b28622f8a0f1cbe711062f9c5de806f128e4ddc4a6886f0dbe004c0f48603179613a40f18be30e1e07c45ac82cf131e38e45f081dd07a22c945cd93ab167e5714d3b41f1802607a4301800f2b3a25b20f1c1e9002618145d68603001e2f2c037894f122225344b681e533aa255c167868d33962d62009c96d03c61eec0fc8671170e2f540f281e90bb200741a19391072a2f9c0f89a8b167e004c9c982450d622d620f1c1e317d107e60f281e906d62c941b48b5900220074c3d893703e2174c5de93812de21f8c5f041e5893a07e40f28be683f32dc410781f9170d083e36f836916b2083c48687fd09925682107c39128622f8c9c88b3f31da2f820fcd391167e2dc4a40942d12a601bc5de41e983ca2f9c0fc8b87041e2cfc122821d16e20e04a40888d10c224443f08be9051607a210ec1e517ce1f84d548be8841f07945f39391110507e60fc96d117d107e60f281e083d355b45f141e7b36e1eba0f2c01d12d9078e00e81e18fc22f9a0edc11d2af5071e20a967c83575fc40c3937c83532a24342410182021f1cc1741458a3e0512032c18700c9063e2158562818b065ccaa80c5300d060e3ae90e082f307040df809482970d1c0a5893a82af1e1c0ab4169932e28344d140038006195a0adc5fd025d055e38381f310bd05365f9890b178105262b085fd0ca1051e2b0800e825f001c3284119a9660a8208bc0070c9d045620484512dfa27ca088c055298104062c682ae81fb003cace40f99d320e542269a2505aa0cecbff81c681eb00741bb80113551038e32e87850eb2255a070c6ff1231033612181dd059e63ac35840c183ca2eea028c05101826aa4064c639000d030601d80c0818b5bdc25987113539014601d80070c720144b6880c18f8201d2028c00700761f8400782ac8077001c2b4856b007618e4d5485610a92167c3f080c1178e6a0c3b2806f129e253442b88cd0a2604a4098834300a22d245b183751366119459640c1800e00ec31c9aa90ad215ac2b087e10a9217245e39aa9018213a45e940c186860144d54859f0eca01bc4a7894d10ae2334289813116922e945b1986f06ea2cb205dc329047a2592028ca5b366100ee003856100a200ec3f080bb001e2f1c00785490f62167c3b29a8317a61e241b48b6302620b3428988d10d5d02ee3f080070ac2003c5bd4051800e158400780510fc22f1a028c0070c7200ec1b485690ad601442e48561001e1f8405d8de91982347c6d3894f10ae61bc1b58c6e8177003c27483690a92167c5d28b630eca685c6d34051871e296c54183b50f46038a01dc0070c7202ecab687c101820dfc064856b0ad2191452d80510e260ed40628a550f4a56ec07a803a8183001c2b08639017655b43f08bd3022e2f1a05dc0070ac2003c003856b0ad202ec52d80c101931f841cf40c1800e02ec2b58569058e167c06085c90fc22afc5968bc734022e42060c7c1000e18e43228561017615ac2b48a5b0baa00ccd4e8b750696030425980f93166100cd5c40c18f821f840b440bb800e158400780bb0b92001c2b086450c72167c06083750dea581c0cb856101922a6c3d283b50742093c23587e10e5a2afc7b740c980be1f840c78bde8183065c3e080c50742030421b9aed0e325f542589a9d00625eec56940c180be1b7c3f08bdf157e))) (q (ReplayFast.packedGroup 6 0x38e20d5cb63178e2ff45968ab30b56077437287c3129a21bc128838f06ce0b2c71c41a98b56642c40089512b41012e0258bfc82d323ec3b3956733ca3a2a025cbc716c6012c0c881690b56569c4a7946d13522f1c2d595a702f21a344a684eb0f6a2dec5fb87672b9a2f4a0b4c5ab02d21b6c3df826909d62acc3da8c352b4225343b395eb18de31ecad587ef18ed012e00187190f7e06441348b63178e2acc0d596030732210c35181a90d321fac63f81dd00966c7cbb0916c835331f475f9b4b035106ae275865b0f6a06ac63e8ebf1b1e07742d582cd291e05e4b6c868d3696573474441ab89d6196c3da86990356269447f87eb2ace31fa0d5cc351b2206a62d5817881c31ed421a80e0833f2f1c2d6818d16c60b3c2db8199165a251c51b837917f902568a292490a161e6491b809524510666473937732fe06620c8cbc7174a16a41e884eb16c615e40c88265157e6614465419183222e942758b6307a21b9c4c7837317f9066e27585ad04c9066627585ad33b10656c9b88910d6106465b18199178e064462985b71b3906465e38b63271a2f1c1e886e709d62d8c0ca81910d32007463e419996c60db45d286e7178e13ac1e8938d032b263c63f4191974a2d8c5e384eb07a216a4a57890711a209920c1c1f5109e14220bcdae32b4d05a621b829082cf1f945e1411d803a2e8208bc75f34dd0406b039769000d03fe2de85c30b6225b46958bba81f3158408b407b832201ea06cc26b046502a600e87ac81271e5c8a4408990b6371203fc719057d0196d3f865680a3014432b4063813203e201ec69907f1002e36786c901f608a2001d87b126e0d0c1c6836b0006002c1da822d00fe1ebcc51806304125c12005c10502e2063c1bd84290c960192001c003001607040d58343071a000c00581c1003a1ebcd9a9431110d002ec3d800302e224dc1a1801d0f160dac18383692f2e5bc4044960303fa0ec4c338e271c3e008c02a851b080a1ebc3d58733001614d4b5280090bf6547424184a70b46291c0548483007a1cb404940a9b20e4b8c2ac92fe81270dc430b8cf8807b168c01e88df0e5a03641b8934308864c3a044c36b126e61ec0018171071a0b64d05808901260804118837b030e387c2b795d506ce191c32086cf0dae095cc3980d5087e017c4964089b0f6000c0b8893706860e3416c808906ce668c367820d026a06a41bd408982e2389c70f80550f5e1eac00581352d4a4d8a001c003071a0d0c1bd8187011261ec1b49381126e0ed4116801d0152015407f81010c7200ecb6895d90a5e2ff2080d3812bb215ea054c38d0686000c1bd8187126e0ed4116987b06d64df416497d72c05000e044987b0f7e000c0c3823902a1000e1a1838d076a24dc1b5808930f608b400e87bf0006002c08085350592580c14a8203023a61940b384830dee02a41738025004e4ff20b3c5d3305e06f2080c343126e0e341da8089001661ec1b49381003a03fc0808003126a004a080c0032976576429f810101930adc0094089926e0d0c1c683b530f60dac048808902ea1ebc11682c904121a9a03fc17500fd002600480c8829700240a541178012045a097c009025d0596004817882b700240ad4033801200ca01dc0090075001e004800680a3002402841638012092a09ac0090511021e00480868223002455b40958012106203fc009144901f60048a7880f7002453a4079801229ca031c00914dd01860048a6080b3002452d40578012295a02ac00914a9014e0048a50806b002452740278012292a012c0090069008e004809480430024348400d8fde004a004c05300b2002401184b313220084d818027001a00940098d2b12ce267c4d889a301960db44c340258042003402a85e1001e009202ac00d133d008603d807900fa01fc01089be804f0a8c0068055004e267a02ac05300b2002401184b31321009e006800f3606098400980230012016402989bd1362098c36f83e703d2009c99c84c1131a17240b4402780120164029824f0a3e09b2012c023001201640298055098a08740c140238046009400e80dc804b25e4011c00d001201ec03c807d00fe00844b3899f137e6c0c2fc81631362268c4c880cb130e018c12d824706da26f2010c7e1004a26f2006c07b00f2016402a807d00fe003401089bf0046151415780258fca0a2a011c07b00fa01e403f8021137e00342b0806080430034004807b00f20164012802300a601f403f9b030bfa27a4138873502c626c40888195134626dc4c8869502ce265c2d681b7041e07e40f4883b0916121c323819f21e500360068167033201ec03c8057004a008c03e807f0026265c2dc8021032a268c27588bf3606018c12d89b112ee260432e878703e61e6cbb8837306de26f4246897c804327a445f400d80f601e403e807f058e009401189e903366c0c0cc8009002626c44d18987132e1bec2d3818d09d600342ec827b29e6131421a8763248625c41bc85d2801b12d4004c0210012003403c807f09c6606403d807d058d00860048165004e04d40108645022104d6004816500f2016402a807f0c7e17ec4328a76804f0024321864b022100260b2807b00f201f403f8299137e0b7c00480270c860ab4030402780120b7c0b28021004a008c09a82110326002416f81650c7e17dc013421180120b7c0b2807900fe) (q (ReplayFast.packedGroup 6 0x19440094005815a0e8c002816d007e03740058023049a032405e809104a900fe0b6800b000a0ad4009400b82da09341418022800b05b433d824d0046002c091816d015a0a5c40c822501de008cbcb816902be043c07d950101ae09f414f802d02060c3401f8275000a05ac29998890a3619cc0a199a703f5001602498cb000a66a201fc02301f61b1406b400b82da19ec011824d2f2e05a40af810f090a002c28d85fb02822094455803f093e15140b5819f13e605ca01fc5fb0506193a005c02302da19ec005979702d2057c36d8043007e12ac329403f82da002c36d867b00465e5c0b4815f00861bbc0c89999090a013436386c10c2602b4258816b0bb21024094852104ea067c07681a1216e00fc4bd83a5103103b633d9085007203b4354992d02a215720cfc17b084a0aea094c16d00465e5c0b4815f021e02b41bf840917a62f240a088251156605c1f783b9077655443764043804605b4bcb8191333212140b4810f0c2604a425e849f0946133c0b5872b0a4a2e5c5e98bc9028215f44128829115623944f98459116a23343f281d500862ee20c8c48502da05a40878613049a008c3e685ff02461cac24f816b0a4a225c0a0416ba52a068485d41238506195a005c0ad02da0934005816b0ca605b412680ad0322048cc714191801605b437780ad052e067a005c16d049a02b400586ef032212a4162819f8e5a20620c8c0ad02da09340c8800b894a0a74005825c832305b4329418b9cea68320b6c3a701590546110822502da261440c40f1882a209440f9415038e03c484240ad804602b485981a125065da4056802321660684941830302a2046c1d88375125e0426d338b1a8207042493240ad815a008c08194ad0cf505ce94681a1216d040e056802302064e040b4810f065e0c2c0af84f5104e22140c58173066e086c1128819130a04242ae4173815a008c0818172831702b40118103270205a408784f5104e22140af830b02da088419b81738f32581c13a4103815a008c172830305fa19ec0b6822102065e5c0b4416da4ba06848474169a0ae06848e44133830e1eaa085c42d0ac5040e087830b02be0ccc27a40ad804605dc0568151023605a455f810302664d14085416981ee36dc1718e7501ad046e07b8db73332532c08d410b8fca026a081c103021600740acc7e105ee2f720a8c0f702ee0da409b802905c257a406a41038f161f7cb818322815b5e5c011c57b01ee008c1d883af074e64fc0d3824902d2040c0b881c3015a0c1c184814f2bf60544014811f2d966bbc06a9a0d053617ec1b3842f0fa22afa056c57b004603dc1d8993f075e069c1d3824902d2040c0b881c3044a0564056879902da0cdc43e88930e5a2bdc321842f0b3205cc3e8996302f31f441c441598af6008c07b83b1327e0ebc0d383a7049205a4081817102b2070a0b9c2e32a226bbc4924169844a15ec087815f061613d44138885066e1e6405698a902b3192c0bc4151a13206948ba4103a262069482b402382a2451483781030af603dc1d883af074e64fc0d3824900460564928842d084e10ac056949f09062bdc2858451172905662bd83b10e5264fa011c02302b2484428c887d108e144490d872902e5056611b872924a105468a2906f020615ec0ac817102fa46f40d3804d021a05a40a1882503160ec40a8993e8317062c2bd817f015a024420a840b248628c424f81ce831706fc2bd41698af605fc0568171237a024428d851f0a42493c0c58a30820704a4057857b074e04a4057857b034a09240c881a702d20c2c8de8171020604a405781c30af506460578129075e15ea081c103020a23e20bcc72d15ed05a609481a502d105ce2b1925082d302bc2bd83b1075e0e9c0e081bf327e069c12483090e521cb490d9251031e490a059c1730ee21d2cbe0831f045e25d405981f1005e60aa0a8c22511c1033e27996cf02e6150a05fc17f0c82033a02bc055000e015a044c649000d012e0988b62803f007c0cf836b1721007e59680890096007400f8e0902f202245b18b2d178e13ac55980be803f05e45b18b2d03ba1ba4025819f178e0544ad3894f129a215c43794c5047e1af4120801f16660614a0d81b719390546044801d16c62cb40ee804b033e2f1c5598dcb19a2054475681691d7a5ebc0018d9082d3007432d86e90e0209040d48e3f032219cc00e84eb0f6a23ec46b81692ace3644346820730f6675cae6813d07ca3a2c2a5852883531ed444d419184822154a624179811200745e38579141105460448191311e2cb40258b63033e2f1c2bc8a090dd213ac559865b0f6a02fc6e58cd1000625041209a471b22215442880e1161e05a471f40bf826207740bc95a730da1a344a6832f119a079a044c0bf16c6067c5e381910af216b4098836d1b922afc0cb86990112173c8a2925132ea04ea025c04b06da15e455f819f0322012c37887b916c62f1c275865b0f6a15e41bc8c4303ba06a46d484370e3206040e4801d1b921a644c988ff134a35341c981510d46065c90a4151acae640c1de857132ea65f40e581508353067c5e38b6300960de462181a911da65020d4d46d132600746e4404b833e2e441b58bfd0dca012c5b18bc7035606140de81a918b106f60c285ab0dca0774ad38179003e253c4a6868d086a51b443789a91c76595c6b181b7859a) (ReplayFast.packedGroup 6 0x125a054c36d00f60ddc00e809b16be017409880b9171a26d45f6407b808e019e1b68041803a0ddc3789a9f2a0e17341bc874926e2004403398670081011e02387c106da00ba023c01d008e01ec07480dd01522f92074c01d06f200e462740dd803a172c1bc8c70815300745d080a90c2601ec3db801d007216f42e88379164e318c63e80f518660b4c06e966118da1e2416b40dd8f6e67bc9c88df30df21a9425f8c568153184c054407b823a00741bb8b5f17864e345f6406b86f202e2023c37700d6037400e8b5f059e01ec465819b06f2011c62740dd848601ac275801d06ee2d7c2db81951c01035e5eb818d17110356007812e814762fc05189f50a89033e2e88038810353741b68080819b0b6cd0c40c98c8662b205ec19730ea028c9b58125032502de10593db0e6d00ee323803a816b05345c540b186da6d7a057c15317f90106aae874906da1bc49b89ad330d6019c02083de815b001c32b409d924e1cba03bc68b31e21a1a020c6f10f72023426b939b005a01041334067832e655421d995280830ddc48e804080bb00e41bb8b952a3e1bc43e5874900ba6a7c21d93710022019cca9836d32a9019e02e8039172a1bc43e5874926e2019c1bc992480cf00e45ca86f10f961d2402e9371013a019c1bb951f353e00442fa804135a22af4bcc939b06e66552033c37700722e54a8f805d353e1bc43e5874926e202f4033837930cd01761bb8039172a547c1b68bbb06f22d4c5df8bc317022c8437480cc80730de401c40418cae25b400882b48073112c1bb803903720104c8298cf121e22b4c874041807206e4020844b06ee02bc2ba80b10e165b8402e8077015a0f8cc748043856e010a058c797017202c44c4806a816300745af40af88965ae4b5b805d00ee02b60568b2711422c5a056c0b7131242dc1e88b5a80ef2c845a996db177d01762e181ad035e2c845a98bbf03ba40f2020c44b007206e41bb87b900ee04ec45281b52c0e023c33d81ed04e61dbc02085c303461e645e14041851e1e645af8bc3165221a45f640398072007407f85c302ce2f1a01cc0ad007202c405b80af07620074002837700ba010408280bd2a3602d487692230e524944b5c99750d4648440c78673243607140fb40bd8c860042020c3b1003a2854cba83d50386010405a8d2b18c61f9463240b586da0422020c041244501761d88b2708960ddc1e89769293e5adc1f1805c816300e405680b7164e112c1bb991d16422c5c1e8813123325adc1f191b50e4e469a01cc36d017a0ddc00e80ad016e2c9c057844b32aa03cc0f5925d07c20f1c94684dd079e0f441e598d324e2087c05b80b1016a00e452c976113b2075c8ad812b025902f605680b7164e112c904810930d60f84d038b20815b112c1bb80c9003a57f405683b121821cb485340adabfa0ddc08280bd2b0635ec6db81ed215e4134056908e817b06fcafe83b1214e02f439490c8817b0ddcb5c8163211e02f485780ad209902f61bb813a815b02f4c56864b0159032684298cf321e1cb494d40bd82fa05fc85780ada18a1e641758b5e814f1d2c3d440a58f7a033a044c7b70e7501ee0c68198804f009c03d4081801260ba038c11712550136322808880931ecc18b403f803e2fc2017cb8d003a2e3a015c1350f5e14e43444023829e055427b811f050d002e3dc87bf0f761ef40118f74800b002c002823b0ffe1efc3dd87bd0047056455f400b800a3dd411d400580160e9c0028023001600ac90d802f244603dc0bb8db702365e5c8de9231061e0a0401f802d0052029409b9a25009257e415396890e2e013492186430c966224927854500bd0136396922280930204598403f800a00bc9118023001600ac90d92312f2e46f4187821920de03ac07b8db7341a00fc020c72d248500fe242864b093e00fc924402f8762002a015c3b101ee05dc6db9797237a41bc01c922301d600ac017924902162852017c0392f2e46f407b81771b6e488c075802b2486184c39185630a6a108491b923d0a420454242818a8057184c02686430c96063c927924924a2058428f8226801700140119797237a41bc904800b05ca0c0c17e921124560104015802f1032097c0389231053e273c183950124860884074815d009a00e47ba97c5082a029a017c293287100ae002802300160bf49158303242208847ba979700560124053402b800a02b4020802300160bf49159797237a0c1c1859231053e02f4015802f2b9e035205ec0050aa6555439140ad80820014011800b05fa48ac181921104425e5c8de80fb093e02b4183830b24620a7c06a802b0426639cd6740ada37a128c927849f247a149407d848520de4824074815d009258a4924840d02f6042c9284041800a008c00582fd24560c0c90882e51eea5e5c02080a785064922020d1bd24360c34110906f241203a40ae804d00720124056924301f6540413e8217108e21f43fd8335080a155406b9501005a029c0528040815b071411084150306275c13e943924450126837920901d246f40ae804d007212144d0923d093e12ac921924f01e20512005c02312de002a020c04d1eea073c3098041247a61141fe851b34be19f44068181082259ec91b403f934248f2005c0052412002cc209243007e492431980438cae004a01fd6070045002e01180052c0e493c90492490c3a)))) (q (q (ReplayFast.packedGroup 6 0x43b491581b12486488c072830b02be01d424582250002105c928401d803a4c3c39692e2803b1f44185801d104e22540bc838b32c6063413e956d08da2dba00dc07b35dd005600d8014815f006c05740cf8036531a063c01b1171031600d9aa68143006c050406d803601b2060c01b06ad02f600d88f28173006cd5f40b580363392058c01b17a102a600d8bb4813b006c5a3409b80362de204cc01b1789025e00d8bfc812b006c5c7409380362fd2045c01b06f9022600d8b60810f006c5d1408580362caa029c01b17dd009602999a3010e0d9c222844705c20092041c7bd09f2273203dc07b0bfa55b46f981bf07520e54a748011297a1ebca9f957a80f71584008407582fe042a005c8ef001501cea8095f90cad01c62d985c5177501ae1a19a81072661a2033c01b17b901963f08bb680c7006c22b405d82ea0a8202dd63105e9013e27487690111011e16799ea808b1bfc070809c808305ec032402b8d1e038a00acbdd02262ff2008c011002e00ac36f87f5002a01045a2804517b617e4d54956d16ee2fcccf881f317664fb448687fd008e56845af8369171a131c5e14047805600442e28bc2808b00440158017002a1b7c0228bb3086a179c0238bf30e1e50c4b6b837f143e2e32023c5e7086a1b7c3d880df11da6a12022c02b0fea53ec00b4041802e0e5ca18802b0fea54442fc90b10e2e005436f801117662f6c5f985b3018d005600b939100222d1400b8011002a2ecc6f98bce802b005c0088045072a2ddc01587f5002e01040228395008e0064b62837f0e021b7c3d88011171a2f6c00a8bf2808f00445e7404580561fd400b801135de2f3a020c02b0fea005c00889c5179d007e4e28391003e6aa201ec4cf2d8e1724ccc95730bee02f438680c50c9900bec4d97ad135100ae008802f17f1005e008802f00e900463f287eb00222ff43f280110fd6005c1a98085002e1edc4f587e500221facd549acd0132018ca7d85f917ea2f4423f8bb517ba19743bc9a710ec20b3c278964c802f27ac3f280110fd600f400b802b171e2de4d548943003f17e400f40178fd61f9400889eb007a1df45c78bd107220b8ca188bb517ea19741f39a71121a244c46d80170bf22f743da826f09e21e4c49982cd03fd005e3f280110fd627ac01e800f171e0e441718bb517a250c45fa9a7127de24a448a88030dfe005ca88812f06d60da45a383b1075e2cacd53847f03e61b8c120872f06624b94146403d938a2e3a01cc0190bf2035200fd431003d00ae1ca83911a95007e16c95d52ec64d4400f805a802b10d412280148033006401e96c700560064ad4864733fe025c01c8074807b17d4b13402b80560064ad485f52d8e04bc2af97fb007a01341ec936d04ee137c0458a2b0e521ab42ba403d8bea194c2e580192b5200f46f98074807b17d432985cb025e157c00c95a909e601d4ab6854707fa5b44019402b8bea4f2c2e58e91003256a403a40198082172c27985f5007a3a44b6380450b3a111cc10959b009a0ec400c957b023e01d40b885f509e61674d3a87bd04560b441e184211296070401540458082172c2fa803d1d22013407c8074808317d4b63936d2d96076c9f1851529d500f60ed93e3025d007eaec808f26c5007608784f4803700bc3f2801186f201ec00f80390b9600441b68b9117be2cb44028bc68023006c0088579003e112c067401b86ee006cd77801f0896007401c804106f202c4004810100e6544401e83b1154201142b98006807b50c4351804d0031006e00f844b00720024ab6810106da00442bc8197003a013435183a701cd004603d803d003e00e42cf804100221b9c32d836d005e007469580091a862eecab695110f6e22741e8801b2a5a091447f8907343e234402789fd1be635c201ec011007a007c01c844b06da00bc2e88bbb0012242cab69511166657bc5c5403d803e00e42e5807a80230ddc00f803900822dcc01e8047003a0044a88956d06da00bc6d88d0f1cc206cc65e404780820db4d56802e807b007c0178d2b007a2eec485803900126aa45b9403d9a560db46de401f86da007c01e8377173a2e24017801d008e0c1c485805d0b9e0044ab6951116a602d40d982a8808f0de4017801d00e22dcc59380f5072a0104121955d1a566b3402e819701ae1a8c5ad82cf02620d6c445886f05e20cbcc3497970125010607a8009355100f65d2801f007a0ddc01f403d86da010474b401f86da00f40238d9d00ce36fc0359a89003d01ae1b6802f0fe23712023c377005e0de49c88b33163618545a6403d86da00bc00e806b007a0ddc03d83790b9e34ac02e9391032e1a640239acd01321a8c0078083031a042459e83f916ad020e928924d0b5a153428384ff0f1a345c0418c66808f1a6448581970136011c2d692510d4665d41ea96c50e1e556409d8094808f30b402388a281370634060403d86ee2d3c03d8d2b005e0de401e85fd172e2e543bd82cf0f6e13a44d78705189500f6d54956d2a2200f203dc02f003a27aa01ec07b184e00f4648407b80f60e0459a407b86620b3ca138c4d284a3012035cba500ce01ac1bb801e80d700bc1bc8c7306ee34a4cb18047859e264c1219a28805f0de403d804706da00741bb87c1013602a42cf85cf17ca01ac017824317b62d7c167835b111e20bc400888b119a2f0c3b6813109d6) (q (ReplayFast.packedGroup 6 0xd3419780150126003c04b877f00461a3c4ad96b327b9005600780972b3a022401587a730c21ebc1bd8745065e0d3c04d809900a61e0c00a8095070601f404184e909d602c403395cd0032003400987090bca1f4c4ad886f138101f603e809a802b00ac3d3805301320dec04d87af069e0d343a5874530c25674044836b03da005404683f1015201f603e96d534b20fcc05986888153026c007809706fe0e1c04e871304a2081434383ad06ce547405b401586d60214ace808900560dec04d82cd001e025c3c1805301321ecc00a80b109d21c1200ac36b010a00ac1bd87af30c2003c04b95cd001a1c2405a854100f602a42f280150032004a03dc09b001e025c1bf838700f6094404e40b580561ebc010836b010a0dec04d834f0f4e1d2c00780970bb202a41bf8387013a1c4c128805905560d9c1d780fb0102010a054d59d011200ac3d3805303ba0dec04d82cd001e025c3c180990f5e0cbc3ad80830fa625744ad946d10de4d8428282f2810700ac029959d01120dec04d800f012e1e0c3d7834d0f6623144ad802280fb003c04b87830f660fc4006807d016205bcae4407d87e6150a022c32f06d6270c042402b8056000c04d959d01120b34029868d01320dac45780848057014cace8089001e025c04a802b06866a04022808510820dfccbe80c0808b00ac04c959d0112025402986dd0d1a003c04b95c1013a0304022808707a219aa022c02b2b82003c04a959d01120b3c34f86a1008a00740b284cf0159011604e8343015652ec00780970fd2004c0b2812f015a176403e84d9008a18440589aaf0f021152022d4bf1096052a017c0872d8e0ae2015d59d0112025416780530d3e1a8400780970f66026c3c183830046256c3ee809909d213ac058806700320ae2011c6fd0fd21f4c00985d902ca04ba007c02b0162003c049870f089a5b5c04d809500a6008c445804f0131008e9c8800f01261c3c22696d7012a026ca40809c801f008c3949391013a0044158802b001e19cc017809b292e243444480c529020dac04a402f872a0d0c06383b480574e4401187250022027401580930cba00bc0018095013209140c380b4805f00ac0498df3001a004406580132722008c394809d0136525c48688e9005e5b4404a8099289a16840c28e9100cd00be48988c3121a00ac049865d1be60034011872d0e4a4e4404e87010bb2180c03387b5086a09fc9ad402b9be6003400880cb00264e440118725013a1c0438796d733de02540338053048a196c0d480988047014c0158df3001a00440658013098a4e4404e8023010a090437187010cb600bc049868f0e5e0114494806727de180ca4b9aa9013500be0158df3001a0044065801327220274011808504821c3ca18844d2dae67bc1bf809b012a02a4033402b801e02c40118085002203f4044802b001a014c01780930e1e50c4b6b837f10820252015c0890046021400887150fb25b5c1bf80951082014a011d391013a008c3ad877106d6022404c8053012a196c36e8245010602d4058802b001a53ec3e299f10026026c0338789102500ae27482cf272202743db865b0056024c3879431089a0dfc04d8789092902d60089391013a1c040658df3002600340d4806701ca27c2041c0830021008e00880230f4e020e0a380d280471a3405a80d306d60044d4087ab069e008c197809b2b3a022434680b500264e4404e8095048a08d4049956d00a6196c36e876b010602c430389f1001a019c2628044810700443d5832f3502026c9c8809d012a08d4049956d0e1e0e04122959d01120b3400987010a361e2443d81ef010667c44098066810718240418076816b00449c8809d0e021eec00380e129f6051c065837f072a0254ace87ab0162026c05a8245065e0ea40ab878910f604bc04981ef0faa1a2c1e2807681cb180cd548e912ada0672054c8a706b9019636f9ac2801b02a403280e50026001c1ca800c81cb1fbc054400d96d200347508ba90f1202a400887d72d7603f42ec8bab04460fb45d3400d801a02a43ea87ef0022004c0a380da801b02a4003800c81c30e4400340df8ac2005a06ec0ab085a029a06dca3f025d00ce01998290375013e32d804e81771ef41a18771067a0b542c281190175035e1c988350115032e003856100c1007e1d2800785de001a004c0590769001ea189aef001e00443ed8009000e007c1d88657020e03541b59af2803f001cb69836b003d001e00887db00126bbc00780cb0cae50c403983431466001a039c0d50769001ed77800f0fb6002406586572da60b8c003943100e6018c12983ad01ab1ebc21594b481970044b6982e335de003c00387db001250c41d880c7146601cc0318252818f0d0c1bd9a8101560c9c061823101b501ce5998b3b16862cf44b980cb166d001e03995f9000d007e00f9aef001e0044ace808a803f6bbc007943105c61f6c00f80092ec6084c1b4807300c6094c59d8b15168602745988b3d165e1e14371881a80f7550cc8c954080c301ec0ad401d818e004a000c00103824df2002c4b3317a0184d4e4001affe00040c498a90c82637c142859700c500060c498a90c820ec4a3f800126061cb49a3400183120e9c1d8947f00024ba43969318800306241d8947f000247b439691d880030624c54864131be00141d382850b2e0ec4a3f83af003a) (ReplayFast.packedGroup 6 0x141d8864b074e00745788021004e00943cf809e804b10b40bf857280471904323817f0762192c0e08001074e001400e8af106c6038419c842d0ac600840b29921004e5ba402f801109661a84c144021838205fc216856302ca08dc0e8401d81c210bc01280af00e223e2002c3a706d61efc0e086410c8e192cc32981f047655d401299a3005a00a40029807001a018c0f44015801e025a004c033003a008c00480210726026c1c7809505a600542b080b106fe152404c876d012a13a400780970f021ecc0e6804700ce2564ae4800d007a021c05e850f00a5008600e802106ea02240018095013a00542b080b1013213a400780970f0200241bf84950cb6014a011c3750111008600e800f00120dac1d0401d801e002400e80210742008c19e808a80470054004837f001e025c04c85610162007404a99f900ce1ef401083a1050602143468053363a02ec04440218012003c04b801501321584058801d012a02141c9809b31b6008c445401d800600542b0801d06d2022200ec09b010a02c404c84e9001e025c3c087b3059a0082004c00f012e1ecc004800301361e0c00e80b106d20224166836b010a026427480218e0a014a00ec00f002a158400e4009806600ac04e80090696022400a87a5065e0254010809b001e025c2b080b1013213a43b6804901260b4c1c1878333d6049c43b80cf10660c4a015c009069602241a7834d065e0254010809b05a6003c04b83830f06005401985610ad20154058809900b213a43b699eb10ee256418995c903de67f40064009801e025c15c80950042026c00a8187005602740078097070615ac2b4800900b2192c05f864708ee02bc067803d017a1c6409f8087077e601401b402b8162520444580990047013c0294021802a003c04b8343030e02c43c080210e961d4416a82db05ba0374053805d01120cac1188023013a159c34081270cfe1764067801d006a01e42584023802a0d0c00780970fd2004c2b581650011008600a8343030e0c9cbff802101120dd44ea4021801e025c00a8343030e0c9cbeb991f0242008419281ef01621e041678127013a08240298093001e025c3c087b30cb61dac9fd890d2c120262010c5d9015e6ae40674015801e025c00a80930cba1dfc010837f0056567404480230f5e02ac3d5868d01321d6c0298043012a0b3c1c1809b064a07bc9fd890d12025b94a57802f00cd010e011805301321ebc346959d0112000c1b5809b010a0b34457402386860084007809701360e0c04a807b070e0274015837f002a010cb7980232ec5010e1288045075a0d9c1d782a53242028c068808d00860204cfa40458e961d5c3d38543084254f2015c02b0067004c00787e9012d00ae058802106fe00540158045011200cc1da80d501590116010800f012e56f41b4809b07060252019c7af0d1a02ac010837f001e025c00a80930efe19743d980330136000cd408325012a02643ad81ef059e19e2019c1c107621ebc34680ab00420dfc00a8093001e025c1c18387012a0274128836b06ce0214c9081ef128a24340298901135100ae010801501260d0c1a5834d069e02241d7809b0162003c04b87b3015a04bc08885d9001a216404c4021802a024c00780970f6600843d7837b0696026c04482cd075e00ac058807f0bb2178c0978012805700841bd809b0f5e0d2c04482cd065e61840078097002a024c381877f0cba00ac3d38099027a550c3ad831510ee21e4b72895b00ce1f4c00c85d900d900ae010805330c20054049800f012e1a3c9ee402181320084ace80888043014c03e809b0d1a003c04b801501261dfc3d982cd00420254022802b016213a43828032808b0b34022403386d60212010c07d01360b3401080530ed210ac210800f012e0054049877f0cba00cc015832f0f420294ca7806680670d4c166868d0126003c04b87b3016213a407187e9009207340068013013a019c2fb803280fb0084213868d0122003c04b801501261dfc32e87b300060d0cade9a81012a022404c87450eb60b3c12c813100fa463c8c980c30a0207bc3a04021801e025c00a80930efe008404d8003068656f41bd8095015602243538231068a01f61c9809d001e025c09385d9003a0e9c0974021801e025c00a809300421ebca5d80ab005601f437689591112020c04480b931b60dd40424083804200ac058800f012e1ecc166801501261ebca5d80ab00fa01fe04186ec80fb02c4346800f012e1dfc32e87b30bb2178c05780cf00264dac2209ab9025e013404c81650382637c2a884e9047a0f94044893934f22432015c7af0d1a0c1c0078097002a024c381877f0cba56743d5808901321d6c166807d0fa61764a4a83e512722434b72802a80fb003c04b877f0cba256c50b802b80ce008e00c801c8043003c04b801501261c0c3bf865d065e0d2c1a6834f00420224166802b0d1a1e84acc809d00fa008c4ae895b122219dc1f28099014a285c0334023869a003c04b801501261dfc011407d80b21a340078097002a024c3bf80b10046003c04b870312ba2564488888912ae2c2c00681ef01a201fc03e408392b6078c04c407d83c20214b55809480570d2c04482cd069a0cbc0078097002a024c381877f0f66014c3b5802b0162008c347895d12b6244443c95eb0cee148c18a402b80a661841a58089059a))) (q (ReplayFast.packedGroup 4 0x16ac0068b6306ea035ccb18b49106a0dfca81400d80121f840008bdf05ca00fa000c009001e1f840088bc70eca0d0c36f85c500de253c4a6946d119a2fc40068ba52d8e2f4c27480170d1a19b40e98001297615240f2804b0a250006004800f0fc200440068ba52d8e00045a48bc700062e44037894726ee1ef415e8012802f002400787e1002200345d296c700022d245e38003172201bc4a39377068620f4201801396c621d4d57400d8012003c3f08011178e2fc42e287650686112c05083d10d1a0194201837b001a00ec9b5400f80261fbc004c00f0012005a00dc1d900cd00560308006800b006c0a4400180060d0c3de80050726033400081c107620dec3d5806b2976035c4f38e1f3526188c50e400586860e4c1da800505820b0c104805700aa01ca005c39100161f343f780148017001c009400581860cac0998118800307040108055042a1e2c0028647003a002c000864b07620ebc50a80750f3e08dc034802325c646048ec92cd25620c3408682eb2c95008e39691ed25864b7c987837102be0c340e2884d0566077a010c6470762001400e817f0ae610b43258a14803b006c06f4005800a1904323864b00c6007405e94fd024a064c2d78aee803b5b9c05e4005800a15840708016800b190432583b1004624b432386410002) (q (ReplayFast.packedGroup 3 0x40038005002a00241d38050800b003c00081470021000e000800f000e00440a38395000604bc3ea8039009a001407e94fb072e007c00587bb032e003412c808f0082278c37a813901b200c460680772e0900362bd80d904f2016a001c00f0002051c0df80c901b50006004800f0fc20004001801b00322f4c5e384e916f61e240098b6306d22e44169800d10e5004e004800f0fc2000c00d800100322f1c2e28bd309d22dec3c486df13b6003632d8bf0800700243f0803f001e004400487e12b5a2f4c0008b7b178e000c1b48b9080071d943c482d310a601ba000c01100121f8436f8003178e2e443b2800117be) (ReplayFast.packedGroup 0 0x44000800f000a001c00a80fd0006002c0454007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39642 : (runProg 6 (evenMask 217) (s39642,get4 s39642 0) p39642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h94 h96 h106 h114 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z6622,(R u1 Z4 1)⟩,⟨Z952,Z4222,Z7298,Z952⟩,⟨Z1816,Z5058,Z1816,Z1816⟩,⟨Z2438,(R Z5695 u114 114),Z2438,Z2438⟩⟩,⟨⟨(R u68 Z164 68),Z3583,Z6787,(R u68 Z164 68)⟩,⟨Z1134,(R Z4474 u106 106),Z7456,Z1134⟩,⟨Z1975,Z5194,Z1975,Z1975⟩,⟨Z2649,(R Z5805 u114 114),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z373 68),Z3776,Z6965,(R u68 Z373 68)⟩,⟨Z1330,Z4700,Z7680,Z1330⟩,⟨Z2138,Z5362,Z2138,Z2138⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6090,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4064 u15 15) u79 79),Z7114,(R u68 Z592 68)⟩,⟨Z1564,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1564,Z1564⟩,⟨Z2318,Z5489,Z2318,Z2318⟩,⟨(R u57 Z3011 57),Z6304,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3424,Z6682,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4278,Z7337,(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5083,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2463,Z5724,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z208 65),Z3637,Z6821,(R u65 Z208 65)⟩,⟨Z1174,Z4550,Z7479,Z1174⟩,⟨Z2011,Z5224,Z2011,Z2011⟩,⟨Z2701,Z5837,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z428 65),Z3808,Z7028,(R u65 Z428 65)⟩,⟨Z1378,(R (R (R Z4911 u15 15) u79 79) u106 106),Z7789,Z1378⟩,⟨Z2198,Z5390,Z2198,Z2198⟩,⟨(R u56 Z2871 56),Z6133,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4090 u15 15) u79 79),Z7154,(R u14 Z654 14)⟩,⟨(R Z1605 u79 79),(R (R Z4999 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2349,Z5535,Z2349,Z2349⟩,⟨Z3093,Z6374,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3491,Z6736,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4330 u106 106),Z7383,(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),Z5108,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2487,(R Z5753 u106 106),Z2487,Z2487⟩⟩,⟨⟨Z277,Z3684,Z6870,Z277⟩,⟨(R u96 Z1213 96),Z4590,Z7544,(R u96 Z1213 96)⟩,⟨(R u56 Z2033 56),Z5284,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2737 117),Z5954,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3862,Z7062,(R Z515 u15 15)⟩,⟨(R u96 Z1426 96),(R (R (R Z4931 u15 15) u79 79) u114 114),Z7830,(R u96 Z1426 96)⟩,⟨(R Z2238 u123 123),Z5422,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2928 57),Z6182,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4120 u15 15) u79 79),Z7190,(R u96 Z804 96)⟩,⟨(R u65 Z1694 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2365,(R Z5566 u114 114),Z2365,Z2365⟩,⟨Z3158,Z6450,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3540,Z6766,(R u4 Z146 4)⟩,⟨(R Z1098 u30 30),(R Z4382 u106 106),Z7412,(R Z1098 u30 30)⟩,⟨Z1950,(R Z5152 u106 106),Z1950,Z1950⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5774 u106 106) u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3729,Z6914,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z4656,Z7637,(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),(R Z5321 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6018,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,Z7083,(R u4 Z555 4)⟩,⟨(R u94 Z1479 94),(R (R Z4950 u15 15) u79 79),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2274,Z5462,Z2274,Z2274⟩,⟨(R u57 Z2950 57),Z6248,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,Z4161,Z7245,Z887⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5036 u15 15) u79 79) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2406,(R Z5671 u106 106),Z2406,Z2406⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6514,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z6638,(R u1 Z8 1)⟩,⟨Z961,Z4234,Z7303,Z961⟩,⟨(R u4 Z1825 4),Z5064,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2449 u79 79),Z5706,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u68 Z168 68),Z3591,Z6791,(R u68 Z168 68)⟩,⟨Z1146,Z4482,Z7462,Z1146⟩,⟨Z1984,Z5201,Z1984,Z1984⟩,⟨(R Z2663 u123 123),Z5815,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z384,Z3783,Z6980,Z384⟩,⟨Z1346,Z4722,Z7699,Z1346⟩,⟨Z2149,(R Z5373 u106 106),Z2149,Z2149⟩,⟨(R u53 Z2820 53),Z6106,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4073 u15 15) u79 79),Z7123,(R u14 Z606 14)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z4973 u15 15) u79 79) u114 114),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2322,(R Z5498 u114 114),Z2322,Z2322⟩,⟨(R u57 Z3015 57),Z6322,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,Z6715,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4286,Z7348,(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5092 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2467,Z5729,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z218 65),Z3644,Z6826,(R u65 Z218 65)⟩,⟨Z1178,(R Z4557 u106 106),Z7486,Z1178⟩,⟨Z2018,(R Z5229 u114 114),Z2018,Z2018⟩,⟨(R Z2716 u114 114),Z5846,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z440,Z3828,Z7041,Z440⟩,⟨(R Z1391 u123 123),(R (R Z4918 u15 15) u79 79),Z7804,(R Z1391 u123 123)⟩,⟨Z2211,Z5396,Z2211,Z2211⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6145,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u14 Z661 14),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7160,(R u14 Z661 14)⟩,⟨(R u96 Z1638 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2353,Z5541,Z2353,Z2353⟩,⟨(R (R Z3100 u123 123) u128 128),Z6390,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z6742,Z88⟩,⟨(R u117 Z1053 117),Z4342,Z7388,(R u117 Z1053 117)⟩,⟨Z1919,Z5129,Z1919,Z1919⟩,⟨Z2495,(R Z5758 u106 106),Z2495,Z2495⟩⟩,⟨⟨Z291,Z3696,Z6879,Z291⟩,⟨(R Z1231 u120 120),Z4602,Z7567,(R Z1231 u120 120)⟩,⟨(R u56 Z2044 56),Z5297,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2741 117),Z5970,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z523,Z3874,Z7066,Z523⟩,⟨(R u96 Z1431 96),(R (R Z4936 u15 15) u79 79),Z7838,(R u96 Z1431 96)⟩,⟨Z2242,Z5428,Z2242,Z2242⟩,⟨(R u121 Z2933 121),Z6202,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4130,Z7198,(R u65 Z843 65)⟩,⟨Z1712,(R (R Z5021 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2376,Z5585,Z2376,Z2376⟩,⟨(R u94 Z3204 94),Z6469,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3548,Z6772,(R u4 Z150 4)⟩,⟨(R u94 Z1107 94),Z4393,Z7423,(R u94 Z1107 94)⟩,⟨Z1961,Z5158,Z1961,Z1961⟩,⟨Z2576,(R Z5780 u106 106),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z6923,(R u4 Z345 4)⟩,⟨Z1296,Z4672,Z7656,Z1296⟩,⟨(R u57 Z2086 57),Z5328,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),Z6042,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3899 u15 15) u79 79),Z7091,(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z4955 u15 15) u79 79),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2285,(R Z5466 u106 106),Z2285,Z2285⟩,⟨(R u57 Z2954 57),Z6266,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4167 u114 114),Z7272,(R Z914 u114 114)⟩,⟨Z1787,(R (R Z5041 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2413,Z5679,Z2413,Z2413⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6570,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z6658,(R u1 Z14 1)⟩,⟨Z968,Z4250,Z7316,Z968⟩,⟨(R u4 Z1833 4),Z5072,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2453 u79 79),(R Z5712 u106 106),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3596,Z6804,(R u68 Z172 68)⟩,⟨Z1160,(R Z4490 u114 114),Z7468,Z1160⟩,⟨Z1998,Z5210,Z1998,Z1998⟩,⟨Z2668,Z5822,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z401 1),Z3789,Z7010,(R u1 Z401 1)⟩,⟨Z1361,Z4730,Z7728,Z1361⟩,⟨Z2158,(R Z5379 u106 106),Z2158,Z2158⟩,⟨(R u117 Z2844 117),Z6118,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z645,(R (R Z4080 u15 15) u79 79),Z7139,Z645⟩,⟨(R u96 Z1583 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2334,Z5508,Z2334,Z2334⟩,⟨Z3062,Z6336,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z6722,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4301,Z7366,(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5097,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2471 64),Z5737,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u14 Z237 14),Z3651,Z6850,(R u14 Z237 14)⟩,⟨Z1182,(R (R Z4565 u106 106) u114 114),Z7508,Z1182⟩,⟨Z2024,Z5257,Z2024,Z2024⟩,⟨(R u53 Z2724 53),(R Z5856 u114 114),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3833,Z7049,(R u14 Z459 14)⟩,⟨Z1398,(R (R Z4922 u15 15) u79 79),Z7812,Z1398⟩,⟨Z2216,(R Z5405 u114 114),Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6154,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4104 u15 15) u79 79),Z7165,(R u14 Z670 14)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5007 u15 15) u79 79),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u14 Z2357 14),(R (R Z5545 u106 106) u114 114),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6414,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3527,Z6746,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4358,Z7393,(R u117 Z1064 117)⟩,⟨Z1937,Z5136,Z1937,Z1937⟩,⟨(R Z2503 u128 128),(R (R Z5762 u106 106) u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z317,Z3713,Z6889,Z317⟩,⟨(R u57 Z1244 57),(R Z4626 u114 114),Z7582,(R u57 Z1244 57)⟩,⟨Z2060,Z5312,Z2060,Z2060⟩,⟨(R u117 Z2747 117),Z5986,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3878,Z7073,(R Z541 u79 79)⟩,⟨Z1444,(R (R Z4941 u15 15) u79 79),Z1444,Z1444⟩,⟨Z2248,Z5446,Z2248,Z2248⟩,⟨(R u121 Z2941 121),Z6218,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z859,Z4142,Z7220,Z859⟩,⟨Z1729,(R (R Z5027 u15 15) u79 79),Z1729,Z1729⟩,⟨(R (R Z2396 u78 78) u106 106),Z5662,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3221 64),Z6474,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3568,Z6776,(R u4 Z154 4)⟩,⟨(R u94 Z1116 94),Z4409,Z7430,(R u94 Z1116 94)⟩,⟨Z1965,Z5169,Z1965,Z1965⟩,⟨Z2585,(R Z5788 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z6934,(R u4 Z352 4)⟩,⟨(R Z1311 u30 30),(R Z4682 u114 114),Z7663,(R Z1311 u30 30)⟩,⟨(R u57 Z2095 57),Z5332,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z6058,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4052 u15 15) u79 79),Z7098,(R u68 Z577 68)⟩,⟨(R u94 Z1533 94),(R (R Z4959 u15 15) u79 79),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2291 u106 106),Z5473,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2976 121),Z6274,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z922,Z4182,Z7281,Z922⟩,⟨Z1797,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1797,Z1797⟩,⟨(R Z2424 u15 15),Z5684,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6582,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z6668,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4265,Z7326,(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5078 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2459,Z5718,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z186 1),Z3620,Z6814,(R u1 Z186 1)⟩,⟨Z1165,Z4510,Z7474,Z1165⟩,⟨Z2007,(R Z5216 u114 114),Z2007,Z2007⟩,⟨(R u56 Z2677 56),Z5830,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7017,(R u65 Z421 65)⟩,⟨Z1370,(R (R Z4906 u15 15) u79 79),Z7783,Z1370⟩,⟨Z2162,Z5383,Z2162,Z2162⟩,⟨(R u117 Z2848 117),Z6123,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4085 u15 15) u79 79),Z7148,(R (R Z649 u78 78) u79 79)⟩,⟨Z1590,(R (R Z4994 u15 15) u79 79),Z1590,Z1590⟩,⟨Z2345,Z5525,Z2345,Z2345⟩,⟨(R u64 Z3071 64),Z6354,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3472,Z6732,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4309,Z7374,(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5104,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2481,Z5745,Z2481,Z2481⟩⟩,⟨⟨Z251,Z3677,Z6861,Z251⟩,⟨(R Z1203 u32 32),(R Z4578 u106 106),Z7533,(R Z1203 u32 32)⟩,⟨Z2028,(R Z5269 u106 106),Z2028,Z2028⟩,⟨(R u53 Z2731 53),Z5866,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3840,Z7055,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),(R (R (R Z4927 u15 15) u79 79) u106 106),Z7820,(R Z1420 u32 32)⟩,⟨Z2224,Z5417,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6164,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z758,(R (R Z4113 u15 15) u79 79),Z7173,Z758⟩,⟨(R u1 Z1672 1),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u14 Z2361 14),(R Z5553 u114 114),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6430,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3533,Z6761,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z4373,Z7405,Z1070⟩,⟨Z1945,Z5147,Z1945,Z1945⟩,⟨Z2507,(R Z5767 u106 106),Z2507,Z2507⟩⟩,⟨⟨Z330,Z3721,Z6897,Z330⟩,⟨(R u121 Z1274 121),Z4646,Z7606,(R u121 Z1274 121)⟩,⟨Z2071,(R Z5317 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2752 117),Z6006,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z546,Z3882,Z7077,Z546⟩,⟨(R Z1471 u30 30),(R (R Z4945 u15 15) u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2266,Z5453,Z2266,Z2266⟩,⟨(R (R u121 Z2945 121) u123 123),Z6234,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z875,(R Z4151 u106 106),Z7234,Z875⟩,⟨Z1738,(R (R Z5031 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2401,(R (R Z5666 u106 106) u114 114),Z2401,Z2401⟩,⟨(R (R Z3259 u123 123) u128 128),Z6498,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,Z6781,(R u68 Z160 68)⟩,⟨(R u94 Z1122 94),Z4418,Z7439,(R u94 Z1122 94)⟩,⟨Z1971,Z5184,Z1971,Z1971⟩,⟨Z2635,(R Z5796 u114 114),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z366 68),Z3756,Z6942,(R u68 Z366 68)⟩,⟨(R u94 Z1319 94),(R Z4689 u114 114),Z7674,(R u94 Z1319 94)⟩,⟨(R u121 Z2126 121),(R Z5353 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,Z6078,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4057 u15 15) u79 79),Z7109,(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z4964 u15 15) u79 79),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2295,Z5480,Z2295,Z2295⟩,⟨(R u57 Z3001 57),Z6286,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z941,Z4197,Z7293,Z941⟩,⟨Z1808,(R (R Z5054 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2430,Z5690,Z2430,Z2430⟩,⟨Z3323,Z6606,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z6623,(R u1 Z5 1)⟩,⟨Z954,Z4225,Z7300,Z954⟩,⟨Z1817,Z5059,Z1817,Z1817⟩,⟨Z2439,(R Z5697 u114 114),Z2439,Z2439⟩⟩,⟨⟨(R u68 Z165 68),Z3585,Z6788,(R u68 Z165 68)⟩,⟨Z1135,Z4478,Z7457,Z1135⟩,⟨Z1976,Z5196,Z1976,Z1976⟩,⟨Z2658,(R Z5806 u114 114),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z377 68),Z3778,Z6967,(R u68 Z377 68)⟩,⟨(R u94 Z1331 94),Z4702,Z7682,(R u94 Z1331 94)⟩,⟨Z2140,Z5366,Z2140,Z2140⟩,⟨(R u53 Z2817 53),Z6094,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z595,(R (R Z4065 u15 15) u79 79),Z7115,Z595⟩,⟨Z1566,(R (R Z4970 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2319,Z5493,Z2319,Z2319⟩,⟨(R u57 Z3012 57),Z6306,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3425,Z6690,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4281,Z7339,(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5087,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2464 64),Z5725,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3639,Z6822,(R u65 Z212 65)⟩,⟨Z1175,(R Z4553 u106 106),Z7480,Z1175⟩,⟨Z2012,Z5226,Z2012,Z2012⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z5838 u114 114),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,Z7031,(R u65 Z430 65)⟩,⟨Z1379,(R (R Z4913 u15 15) u79 79),Z7797,Z1379⟩,⟨Z2204,(R Z5391 u114 114),Z2204,Z2204⟩,⟨(R u64 (R u56 Z2873 56) 64),Z6134,(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4092 u15 15) u79 79),Z7156,(R u14 Z656 14)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5000 u15 15) u79 79),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2350,(R Z5536 u114 114),Z2350,Z2350⟩,⟨Z3094,Z6378,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3493,Z6737,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4334,Z7384,(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2489,(R Z5754 u106 106),Z2489,Z2489⟩⟩,⟨⟨(R Z279 u78 78),Z3686,Z6872,(R Z279 u78 78)⟩,⟨(R u96 Z1216 96),Z4593,Z7553,(R u96 Z1216 96)⟩,⟨(R u56 Z2036 56),Z5285,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2738 117),Z5958,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,Z3866,Z7063,Z517⟩,⟨(R u96 Z1427 96),(R (R Z4932 u15 15) u79 79),Z7833,(R u96 Z1427 96)⟩,⟨(R Z2239 u123 123),Z5423,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2929 57),Z6186,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4122,Z7191,(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u14 Z2366 14),Z5567,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3183 u30 30),Z6457,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3543,Z6767,(R u4 Z147 4)⟩,⟨(R Z1100 u30 30),Z4386,Z7417,(R Z1100 u30 30)⟩,⟨Z1952,(R Z5154 u106 106),Z1952,Z1952⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5776 u106 106) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3730,Z6917,(R u4 Z339 4)⟩,⟨Z1282,Z4668,Z7639,Z1282⟩,⟨(R Z2081 u120 120),Z5322,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6022,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u4 Z557 4),Z3889,Z7084,(R u4 Z557 4)⟩,⟨(R u94 Z1481 94),(R (R Z4951 u15 15) u79 79),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2275,Z5463,Z2275,Z2275⟩,⟨(R u57 Z2951 57),Z6250,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z888,Z4162,Z7259,Z888⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5037 u15 15) u79 79),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2407,Z5672,Z2407,Z2407⟩,⟨(R u64 Z3267 64),Z6518,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,Z6642,(R u1 Z10 1)⟩,⟨Z964,Z4235,Z7304,Z964⟩,⟨(R u4 Z1827 4),Z5066,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2450 u79 79),(R Z5708 u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z169 68),Z3593,Z6794,(R u68 Z169 68)⟩,⟨Z1151,Z4485,Z7463,Z1151⟩,⟨Z1986,(R Z5202 u114 114),Z1986,Z1986⟩,⟨(R Z2665 u123 123),Z5816,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z387,Z3784,Z6986,Z387⟩,⟨Z1347,Z4725,Z7706,Z1347⟩,⟨Z2151,(R Z5374 u106 106),Z2151,Z2151⟩,⟨(R u53 Z2821 53),Z6109,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4074 u15 15) u79 79),Z7124,(R u14 Z607 14)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z4974 u15 15) u79 79),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2323,Z5500,Z2323,Z2323⟩,⟨Z3052,Z6326,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z6716,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4289 u114 114),Z7349,(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5093,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2468 64),Z5730,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3645,Z6827,(R u65 Z219 65)⟩,⟨Z1179,(R Z4558 u106 106),Z7499,Z1179⟩,⟨Z2021,Z5234,Z2021,Z2021⟩,⟨(R Z2717 u120 120),Z5851,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z446 14),Z3829,Z7042,(R u14 Z446 14)⟩,⟨(R Z1392 u123 123),(R (R Z4919 u15 15) u79 79),Z7805,(R Z1392 u123 123)⟩,⟨Z2212,(R Z5397 u114 114),Z2212,Z2212⟩,⟨(R u56 Z2878 56),Z6146,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7161,(R u14 Z663 14)⟩,⟨(R u96 Z1640 96),(R (R Z5004 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2354,(R Z5542 u106 106),Z2354,Z2354⟩,⟨(R (R Z3101 u123 123) u128 128),Z6394,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3501,Z6743,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4346 u114 114),Z7389,(R u117 Z1056 117)⟩,⟨Z1924,Z5130,Z1924,Z1924⟩,⟨Z2498,(R Z5759 u106 106),Z2498,Z2498⟩⟩,⟨⟨(R Z302 u15 15),Z3707,Z6881,(R Z302 u15 15)⟩,⟨Z1235,Z4604,Z7572,Z1235⟩,⟨Z2052,(R Z5302 u114 114),Z2052,Z2052⟩,⟨(R u117 Z2742 117),Z5974,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z529,Z3875,Z7069,Z529⟩,⟨(R u96 Z1433 96),(R (R Z4937 u15 15) u79 79),Z7840,(R u96 Z1433 96)⟩,⟨Z2243,Z5429,Z2243,Z2243⟩,⟨(R u121 Z2934 121),Z6206,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4133,Z7199,(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5022 u15 15) u79 79),Z1718,Z1718⟩,⟨Z2377,Z5586,Z2377,Z2377⟩,⟨(R Z3205 u128 128),Z6470,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3550,Z6773,(R u4 Z151 4)⟩,⟨(R u94 Z1110 94),Z4394,Z7426,(R u94 Z1110 94)⟩,⟨Z1962,Z5160,Z1962,Z1962⟩,⟨Z2581,(R Z5782 u106 106),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3737,Z6926,(R u4 Z346 4)⟩,⟨Z1302,(R Z4674 u114 114),Z7657,Z1302⟩,⟨(R u57 Z2089 57),Z5329,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2761 53),Z6046,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4049 u15 15) u79 79),Z7092,(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2287,(R (R Z5467 u106 106) u114 114),Z2287,Z2287⟩,⟨(R u57 Z2955 57),Z6269,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z915 u114 114),Z4177,Z7275,(R Z915 u114 114)⟩,⟨Z1788,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1788,Z1788⟩,⟨Z2415,Z5680,Z2415,Z2415⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6574,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,Z6660,(R u1 Z15 1)⟩,⟨Z969,Z4254,Z7317,Z969⟩,⟨(R u4 Z1834 4),Z5073,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2454,(R Z5715 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R u68 Z173 68),Z3606,Z6806,(R u68 Z173 68)⟩,⟨Z1161,Z4494,Z7469,Z1161⟩,⟨Z2001,(R Z5212 u106 106),Z2001,Z2001⟩,⟨Z2670,(R Z5823 u114 114),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z402 1),Z3791,Z7013,(R u1 Z402 1)⟩,⟨Z1363,Z4732,Z7770,Z1363⟩,⟨Z2159,(R Z5380 u106 106),Z2159,Z2159⟩,⟨(R u117 Z2845 117),Z6119,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7140,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1584 96),(R (R Z4991 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2336,Z5521,Z2336,Z2336⟩,⟨(R u64 Z3064 64),Z6338,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,Z6725,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4302,Z7367,(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5099,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2472,(R Z5740 u114 114),Z2472,Z2472⟩⟩,⟨⟨(R u14 Z242 14),Z3671,Z6852,(R u14 Z242 14)⟩,⟨(R u56 Z1186 56),(R (R Z4566 u106 106) u114 114),Z7510,(R u56 Z1186 56)⟩,⟨Z2025,(R Z5258 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2725 53),(R Z5860 u114 114),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3835,Z7050,(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z4923 u15 15) u79 79),Z7813,(R Z1415 u32 32)⟩,⟨Z2219,(R Z5407 u114 114),Z2219,Z2219⟩,⟨(R u57 Z2916 57),Z6157,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4109 u15 15) u79 79),Z7167,(R (R u14 Z675 14) u30 30)⟩,⟨(R u96 Z1649 96),(R (R Z5009 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u14 Z2358 14),(R Z5548 u106 106),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6418,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3528,Z6749,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4361,Z7399,(R u117 Z1065 117)⟩,⟨Z1939,Z5137,Z1939,Z1939⟩,⟨(R Z2504 u128 128),(R Z5763 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z323,Z3715,Z6892,Z323⟩,⟨(R u57 Z1248 57),(R Z4628 u114 114),Z7586,(R u57 Z1248 57)⟩,⟨Z2061,Z5313,Z2061,Z2061⟩,⟨(R u117 Z2748 117),Z5994,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z543,Z3879,Z7074,Z543⟩,⟨Z1447,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2254,Z5447,Z2254,Z2254⟩,⟨(R u121 Z2942 121),Z6222,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z864,Z4144,Z7221,Z864⟩,⟨Z1734,(R (R Z5028 u15 15) u79 79),Z1734,Z1734⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5663 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3237,Z6478,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3569,Z6777,(R u4 Z156 4)⟩,⟨(R u94 Z1117 94),Z4410,Z7431,(R u94 Z1117 94)⟩,⟨Z1966,Z5171,Z1966,Z1966⟩,⟨Z2613,Z5789,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3750,Z6939,(R u4 Z353 4)⟩,⟨Z1312,(R Z4684 u114 114),Z7665,Z1312⟩,⟨(R u121 Z2121 121),Z5333,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4053 u15 15) u79 79),Z7101,(R u68 Z580 68)⟩,⟨(R u94 Z1535 94),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2292 u106 106),Z5474,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2979 121),Z6278,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z935,Z4186,Z7284,Z935⟩,⟨Z1799,(R (R Z5048 u15 15) u79 79),Z1799,Z1799⟩,⟨(R Z2426 u15 15),Z5685,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6586,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z6673,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4266,Z7328,(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5079,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2460 64),(R Z5719 u114 114),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3632,Z6816,(R u65 Z202 65)⟩,⟨Z1167,(R Z4514 u106 106),Z7475,Z1167⟩,⟨Z2008,Z5220,Z2008,Z2008⟩,⟨(R u56 Z2679 56),Z5831,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,Z7018,(R u65 Z422 65)⟩,⟨Z1372,(R (R Z4907 u15 15) u79 79),Z7784,Z1372⟩,⟨Z2189,(R Z5384 u114 114),Z2189,Z2189⟩,⟨(R Z2857 u120 120),Z6124,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4086 u15 15) u79 79),Z7149,(R Z650 u78 78)⟩,⟨Z1592,(R (R Z4995 u15 15) u79 79),Z1592,Z1592⟩,⟨Z2346,(R Z5526 u114 114),Z2346,Z2346⟩,⟨Z3072,Z6358,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3473,Z6733,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4310,Z7377,(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z5105 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2482,Z5746,Z2482,Z2482⟩⟩,⟨⟨Z264,Z3680,Z6865,Z264⟩,⟨Z1209,(R Z4582 u106 106),Z7535,Z1209⟩,⟨Z2029,(R Z5270 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2732 53),Z5867,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3841,Z7056,(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1421 96),(R (R Z4928 u15 15) u79 79),Z7821,(R u96 Z1421 96)⟩,⟨Z2228,Z5419,Z2228,Z2228⟩,⟨(R u57 Z2921 57),Z6170,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4114 u15 15) u79 79),Z7181,(R u14 Z773 14)⟩,⟨(R u1 Z1674 1),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2362,Z5558,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6434,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3534,Z6762,(R u4 Z143 4)⟩,⟨Z1076,Z4374,Z7406,Z1076⟩,⟨Z1946,(R Z5148 u106 106),Z1946,Z1946⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5768 u106 106) u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z332 u79 79),Z3722,Z6899,(R Z332 u79 79)⟩,⟨(R u121 Z1276 121),(R Z4649 u114 114),Z7610,(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),Z5318,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2753,Z6010,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z548 4),Z3883,Z7078,(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),(R (R (R Z4946 u15 15) u79 79) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2267,(R Z5454 u106 106),Z2267,Z2267⟩,⟨Z2946,Z6238,Z2946,Z2946⟩⟩,⟨⟨Z877,Z4154,Z7235,Z877⟩,⟨(R Z1760 u106 106),(R (R Z5033 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2402,(R Z5667 u106 106),Z2402,Z2402⟩,⟨(R (R Z3260 u123 123) u128 128),Z6502,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,Z6782,(R u68 Z161 68)⟩,⟨Z1125,Z4470,Z7440,Z1125⟩,⟨Z1972,Z5186,Z1972,Z1972⟩,⟨Z2639,Z5801,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z367 68),Z3757,Z6944,(R u68 Z367 68)⟩,⟨(R u94 Z1325 94),(R Z4690 u114 114),Z7675,(R u94 Z1325 94)⟩,⟨(R u121 Z2128 121),Z5354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6079,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4058 u15 15) u79 79),Z7110,(R u68 Z587 68)⟩,⟨(R u94 Z1544 94),(R (R Z4965 u15 15) u79 79),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2299,Z5481,Z2299,Z2299⟩,⟨(R u57 Z3002 57),Z6294,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z942,Z4198,Z7294,Z942⟩,⟨Z1813,(R (R Z5055 u15 15) u79 79),Z1813,Z1813⟩,⟨Z2432,Z5691,Z2432,Z2432⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,Z6630,(R u1 Z6 1)⟩,⟨Z956,Z4226,Z7301,Z956⟩,⟨Z1818,Z5061,Z1818,Z1818⟩,⟨Z2441,Z5699,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z166 68),Z3586,Z6789,(R u68 Z166 68)⟩,⟨Z1137,Z4480,Z7459,Z1137⟩,⟨Z1977,(R Z5198 u106 106),Z1977,Z1977⟩,⟨(R Z2660 u123 123),Z5808,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z378 68),Z3780,Z6976,(R u68 Z378 68)⟩,⟨Z1338,Z4704,Z7683,Z1338⟩,⟨Z2145,(R Z5367 u114 114),Z2145,Z2145⟩,⟨(R u53 Z2818 53),Z6101,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,(R (R Z4066 u15 15) u79 79),Z7116,Z599⟩,⟨Z1568,(R (R Z4971 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2320,(R Z5494 u114 114),Z2320,Z2320⟩,⟨(R u57 Z3013 57),Z6314,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,Z6694,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4282,Z7340,(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5088,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2465,(R Z5726 u114 114),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z213 65),Z3641,Z6823,(R u65 Z213 65)⟩,⟨Z1176,(R Z4554 u106 106),Z7483,Z1176⟩,⟨Z2013,Z5227,Z2013,Z2013⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z5842 u114 114),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,Z7034,(R u65 Z431 65)⟩,⟨(R Z1389 u123 123),(R (R Z4914 u15 15) u79 79),Z7800,(R Z1389 u123 123)⟩,⟨Z2207,Z5392,Z2207,Z2207⟩,⟨(R u64 (R u56 Z2874 56) 64),Z6138,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4094 u15 15) u79 79),Z7158,(R u14 Z657 14)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5001 u15 15) u79 79),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2351,Z5539,Z2351,Z2351⟩,⟨Z3098,Z6382,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3495,Z6739,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z4338,Z7385,(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z5127,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2491,(R (R Z5755 u106 106) u114 114),Z2491,Z2491⟩⟩,⟨⟨(R Z280 u78 78),Z3689,Z6874,(R Z280 u78 78)⟩,⟨(R u96 Z1219 96),Z4596,Z7555,(R u96 Z1219 96)⟩,⟨(R u56 Z2038 56),Z5289,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2739 117),Z5962,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3868,Z7064,(R Z518 u15 15)⟩,⟨Z1429,(R (R Z4934 u15 15) u79 79),Z7834,Z1429⟩,⟨(R Z2240 u123 123),Z5424,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2931 121),Z6190,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4125,Z7195,(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u14 Z2367 14),Z5571,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u94 Z3202 94),Z6462,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3546,Z6768,(R u4 Z148 4)⟩,⟨(R Z1101 u30 30),Z4389,Z7419,(R Z1101 u30 30)⟩,⟨Z1954,(R Z5156 u106 106),Z1954,Z1954⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5777 u106 106) u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3732,Z6919,(R u4 Z340 4)⟩,⟨Z1288,Z4669,Z7640,Z1288⟩,⟨(R Z2082 u120 120),Z5325,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2758 53),Z6030,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3891,Z7087,(R u4 Z560 4)⟩,⟨Z1485,(R (R Z4952 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2276,(R Z5464 u106 106),Z2276,Z2276⟩,⟨(R u57 Z2952 57),Z6258,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z911,(R Z4165 u114 114),Z7269,Z911⟩,⟨Z1765,(R (R Z5039 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2409,(R Z5674 u114 114),Z2409,Z2409⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6522,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z6646,(R u1 Z12 1)⟩,⟨Z966,Z4242,Z7305,Z966⟩,⟨(R u4 Z1828 4),Z5068,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2451 u79 79),(R Z5709 u106 106),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u68 Z170 68),Z3594,Z6800,(R u68 Z170 68)⟩,⟨Z1152,Z4486,Z7464,Z1152⟩,⟨Z1992,Z5207,Z1992,Z1992⟩,⟨Z2666,Z5820,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3786,Z7005,(R u1 Z389 1)⟩,⟨Z1349,Z4726,Z7718,Z1349⟩,⟨Z2154,(R Z5375 u106 106),Z2154,Z2154⟩,⟨(R u53 Z2822 53),Z6110,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4076 u15 15) u79 79),Z7126,(R u14 Z609 14)⟩,⟨(R u96 Z1580 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2325,Z5502,Z2325,Z2325⟩,⟨(R u64 Z3058 64),Z6330,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,Z6718,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4290 u114 114),Z7350,(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2469,Z5731,Z2469,Z2469⟩⟩,⟨⟨Z225,Z3647,Z6833,Z225⟩,⟨Z1180,(R Z4562 u106 106),Z7501,Z1180⟩,⟨Z2022,(R Z5248 u106 106),Z2022,Z2022⟩,⟨(R (R Z2718 u114 114) u120 120),Z5852,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u14 Z452 14),Z3830,Z7046,(R u14 Z452 14)⟩,⟨(R Z1393 u123 123),(R (R Z4920 u15 15) u79 79),Z7806,(R Z1393 u123 123)⟩,⟨Z2213,Z5398,Z2213,Z2213⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6150,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4101 u15 15) u79 79),Z7163,(R u14 Z665 14)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5005 u15 15) u79 79),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u14 Z2355 14),(R Z5543 u106 106),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3102 u123 123),Z6402,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3503,Z6744,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4347 u114 114),Z7390,(R u117 Z1059 117)⟩,⟨Z1928,Z5133,Z1928,Z1928⟩,⟨(R Z2501 u128 128),(R Z5760 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),Z3710,Z6886,(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),Z4613,Z7574,(R u57 Z1239 57)⟩,⟨Z2057,Z5306,Z2057,Z2057⟩,⟨(R u117 Z2744 117),Z5978,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z535,Z3876,Z7070,Z535⟩,⟨(R u96 Z1438 96),(R (R Z4938 u15 15) u79 79),Z7843,(R u96 Z1438 96)⟩,⟨Z2245,Z5430,Z2245,Z2245⟩,⟨(R u121 Z2939 121),Z6210,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4134,Z7200,(R u65 Z851 65)⟩,⟨Z1720,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1720,Z1720⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨Z3211,Z6471,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,Z6774,(R u4 Z152 4)⟩,⟨(R u94 Z1113 94),(R Z4397 u114 114),Z7427,(R u94 Z1113 94)⟩,⟨Z1963,Z5162,Z1963,Z1963⟩,⟨Z2582,(R Z5786 u106 106),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3738,Z6928,(R u4 Z347 4)⟩,⟨Z1308,(R Z4676 u114 114),Z7660,Z1308⟩,⟨(R u57 Z2091 57),(R Z5330 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2762 53),Z6050,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4050 u15 15) u79 79),Z7093,(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z4957 u15 15) u79 79),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2289 u106 106),(R Z5468 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2956 57),Z6270,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z916 u114 114),Z4178,Z7279,(R Z916 u114 114)⟩,⟨Z1789,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1789,Z1789⟩,⟨Z2418,(R Z5681 u114 114),Z2418,Z2418⟩,⟨(R u64 Z3276 64),Z6578,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,Z6662,(R u1 Z16 1)⟩,⟨Z970,Z4257,Z7318,Z970⟩,⟨(R u4 Z1836 4),Z5074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2456,(R Z5716 u106 106),Z2456,Z2456⟩⟩,⟨⟨(R u68 Z174 68),Z3611,Z6809,(R u68 Z174 68)⟩,⟨Z1162,Z4502,Z7470,Z1162⟩,⟨Z2003,Z5214,Z2003,Z2003⟩,⟨(R u56 Z2671 56),(R Z5825 u114 114),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3792,Z7014,(R u65 Z415 65)⟩,⟨Z1364,(R (R Z4904 u15 15) u79 79),Z7772,Z1364⟩,⟨Z2160,(R Z5381 u106 106),Z2160,Z2160⟩,⟨(R u117 Z2846 117),Z6121,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7141,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1586 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2342,(R Z5522 u106 106),Z2342,Z2342⟩,⟨(R u64 Z3069 64),Z6342,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,Z6727,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4305,Z7371,(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5101,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u64 Z2473 64),(R Z5742 u114 114),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u14 Z243 14),Z3674,Z6857,(R u14 Z243 14)⟩,⟨(R u56 Z1189 56),(R Z4570 u106 106),Z7518,(R u56 Z1189 56)⟩,⟨Z2026,Z5263,Z2026,Z2026⟩,⟨(R u53 Z2728 53),(R Z5861 u114 114),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3837,Z7051,(R (R Z488 u78 78) u106 106)⟩,⟨Z1418,(R (R Z4925 u15 15) u79 79),Z7818,Z1418⟩,⟨Z2220,Z5411,Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6158,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4110 u15 15) u79 79),Z7168,(R (R u14 Z677 14) u30 30)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5010 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2359,(R Z5550 u106 106),Z2359,Z2359⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6422,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3530,Z6752,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z4362,Z7400,(R u117 Z1067 117)⟩,⟨Z1942,Z5141,Z1942,Z1942⟩,⟨(R Z2505 u128 128),(R Z5765 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z3716,Z6894,(R Z328 u79 79)⟩,⟨(R u121 Z1265 121),Z4630,Z7599,(R u121 Z1265 121)⟩,⟨Z2065,Z5315,Z2065,Z2065⟩,⟨(R u117 Z2749 117),Z5998,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3880,Z7075,(R Z544 u79 79)⟩,⟨(R Z1469 u30 30),(R (R Z4943 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2256,(R Z5448 u114 114),Z2256,Z2256⟩,⟨(R u121 Z2943 121),Z6224,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z869,(R Z4149 u106 106),Z7224,Z869⟩,⟨Z1735,(R (R Z5029 u15 15) u79 79),Z1735,Z1735⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5664 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3257,Z6480,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,Z6779,(R u4 Z157 4)⟩,⟨(R u94 Z1119 94),Z4414,Z7432,(R u94 Z1119 94)⟩,⟨Z1968,Z5173,Z1968,Z1968⟩,⟨Z2623,Z5794,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z361 68),Z3753,Z6940,(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),(R Z4685 u114 114),Z7667,(R Z1313 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5334 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6074,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4054 u15 15) u79 79),Z7103,(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z4961 u15 15) u79 79),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2293,Z5476,Z2293,Z2293⟩,⟨(R (R Z2998 u106 106) u114 114),Z6280,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z938,Z4190,Z7288,Z938⟩,⟨Z1802,(R (R Z5049 u15 15) u79 79),Z1802,Z1802⟩,⟨Z2428,Z5686,Z2428,Z2428⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z6674,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4273 u106 106),Z7329,(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5080,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2461,Z5720,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z206 65),Z3633,Z6818,(R u65 Z206 65)⟩,⟨Z1169,Z4522,Z7476,Z1169⟩,⟨Z2009,Z5221,Z2009,Z2009⟩,⟨Z2690,Z5835,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z424 65),Z3805,Z7023,(R u65 Z424 65)⟩,⟨Z1373,(R (R Z4909 u15 15) u79 79),Z7785,Z1373⟩,⟨Z2194,Z5387,Z2194,Z2194⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6125,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4087 u15 15) u79 79),Z7150,(R Z651 u79 79)⟩,⟨Z1594,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1594,Z1594⟩,⟨Z2347,Z5531,Z2347,Z2347⟩,⟨Z3076,Z6366,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,Z6734,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4314,Z7379,(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z5106,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2484,Z5750,Z2484,Z2484⟩⟩,⟨⟨(R Z275 u78 78),Z3682,Z6867,(R Z275 u78 78)⟩,⟨(R u96 Z1210 96),(R Z4586 u106 106),Z7540,(R u96 Z1210 96)⟩,⟨Z2030,(R (R Z5271 u106 106) u114 114),Z2030,Z2030⟩,⟨(R u53 Z2735 53),Z5868,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z3854,Z7057,Z493⟩,⟨Z1424,(R (R Z4929 u15 15) u79 79),Z7824,Z1424⟩,⟨Z2233,Z5420,Z2233,Z2233⟩,⟨(R u57 Z2926 57),Z6174,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4116 u15 15) u79 79),Z7184,(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u14 Z2363 14),(R Z5560 u114 114),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6438,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3538,Z6764,(R u4 Z144 4)⟩,⟨Z1082,Z4378,Z7407,Z1082⟩,⟨Z1948,(R Z5149 u106 106),Z1948,Z1948⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5772 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z333 u79 79),Z3725,Z6910,(R Z333 u79 79)⟩,⟨(R u121 Z1277 121),(R Z4650 u114 114),Z7612,(R u121 Z1277 121)⟩,⟨Z2078,Z5319,Z2078,Z2078⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6014,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,Z7079,(R u4 Z551 4)⟩,⟨Z1473,(R (R Z4947 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2268,Z5456,Z2268,Z2268⟩,⟨(R u57 Z2948 57),Z6242,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z882,Z4157,Z7236,Z882⟩,⟨(R Z1761 u114 114),(R (R Z5034 u15 15) u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2403,(R Z5669 u106 106),Z2403,Z2403⟩,⟨(R Z3263 u123 123),Z6506,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3581,Z6784,(R u68 Z162 68)⟩,⟨Z1129,Z4472,Z7442,Z1129⟩,⟨Z1973,Z5191,Z1973,Z1973⟩,⟨Z2645,(R Z5802 u114 114),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z371 68),Z3763,Z6953,(R u68 Z371 68)⟩,⟨(R u94 Z1326 94),(R Z4692 u114 114),Z7676,(R u94 Z1326 94)⟩,⟨(R Z2131 u106 106),Z5355,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6082,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4060 u15 15) u79 79),Z7111,(R u68 Z589 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R Z4967 u15 15) u79 79),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2310,Z5483,Z2310,Z2310⟩,⟨(R u57 Z3003 57),Z6298,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z948,Z4206,Z7295,Z948⟩,⟨Z1814,(R (R Z5056 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2433,Z5692,Z2433,Z2433⟩,⟨Z3331,Z6614,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z6634,(R u1 Z7 1)⟩,⟨Z958,(R Z4230 u114 114),Z7302,Z958⟩,⟨(R u4 Z1822 4),(R Z5063 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2444,Z5705,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z167 68),Z3589,Z6790,(R u68 Z167 68)⟩,⟨Z1141,Z4481,Z7461,Z1141⟩,⟨Z1982,Z5200,Z1982,Z1982⟩,⟨(R Z2661 u123 123),Z5809,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z379 68),Z3782,Z6978,(R u68 Z379 68)⟩,⟨Z1341,Z4721,Z7685,Z1341⟩,⟨Z2147,Z5372,Z2147,Z2147⟩,⟨(R u53 Z2819 53),Z6102,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4068 u15 15) u79 79),Z7122,(R u14 Z605 14)⟩,⟨Z1571,(R (R Z4972 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2321,(R Z5496 u114 114),Z2321,Z2321⟩,⟨(R u57 Z3014 57),Z6318,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3428,Z6702,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4285,Z7341,(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5090,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u64 Z2466 64),Z5727,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3642,Z6825,(R u65 Z214 65)⟩,⟨Z1177,(R Z4556 u106 106),Z7484,Z1177⟩,⟨Z2016,Z5228,Z2016,Z2016⟩,⟨(R (R Z2715 u114 114) u120 120),Z5844,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z436,Z3826,Z7038,Z436⟩,⟨(R Z1390 u123 123),(R (R (R Z4915 u15 15) u79 79) u114 114),Z7801,(R Z1390 u123 123)⟩,⟨Z2210,Z5394,Z2210,Z2210⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6142,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4096 u15 15) u79 79),Z7159,(R u14 Z659 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u14 Z2352 14),Z5540,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R (R Z3099 u123 123) u128 128),Z6386,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,Z6740,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z4341,Z7386,(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),(R Z5128 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2493,(R Z5756 u106 106),Z2493,Z2493⟩⟩,⟨⟨Z281,Z3691,Z6878,Z281⟩,⟨(R u96 Z1222 96),(R Z4600 u114 114),Z7562,(R u96 Z1222 96)⟩,⟨(R u56 Z2040 56),Z5291,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2740 117),Z5966,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z522,Z3873,Z7065,Z522⟩,⟨Z1430,(R (R Z4935 u15 15) u79 79),Z7837,Z1430⟩,⟨(R Z2241 u123 123),(R Z5425 u114 114),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2932 121),Z6198,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4126,Z7197,(R u65 Z840 65)⟩,⟨Z1706,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1706,Z1706⟩,⟨(R u14 Z2368 14),(R Z5576 u114 114),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u94 Z3203 94),Z6466,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3547,Z6770,(R u4 Z149 4)⟩,⟨(R u94 Z1104 94),Z4390,Z7421,(R u94 Z1104 94)⟩,⟨Z1959,Z5157,Z1959,Z1959⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5778 u106 106) u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3733,Z6920,(R u4 Z341 4)⟩,⟨Z1290,Z4670,Z7641,Z1290⟩,⟨Z2083,Z5326,Z2083,Z2083⟩,⟨(R u53 Z2759 53),Z6034,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3898 u15 15) u79 79),Z7090,(R u4 Z561 4)⟩,⟨Z1499,(R (R Z4954 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2278,(R Z5465 u106 106),Z2278,Z2278⟩,⟨(R u57 Z2953 57),Z6262,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4166 u114 114),Z7270,(R Z913 u114 114)⟩,⟨Z1782,(R (R Z5040 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2412,Z5675,Z2412,Z2412⟩,⟨(R u64 Z3270 64),Z6526,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,Z6654,(R u1 Z13 1)⟩,⟨Z967,Z4246,Z7309,Z967⟩,⟨(R u4 Z1831 4),Z5070,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2452 u79 79),(R Z5710 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u68 Z171 68),Z3595,Z6802,(R u68 Z171 68)⟩,⟨Z1158,(R Z4489 u114 114),Z7466,Z1158⟩,⟨Z1995,Z5208,Z1995,Z1995⟩,⟨(R u56 Z2667 56),Z5821,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,Z7009,(R u1 Z398 1)⟩,⟨Z1358,Z4727,Z7719,Z1358⟩,⟨Z2157,(R (R Z5376 u106 106) u114 114),Z2157,Z2157⟩,⟨(R u117 Z2843 117),Z6114,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z644,(R (R Z4078 u15 15) u79 79),Z7137,Z644⟩,⟨(R u96 Z1581 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2328,Z5507,Z2328,Z2328⟩,⟨(R u64 Z3059 64),Z6334,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z6719,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4294,Z7364,(R u68 Z1004 68)⟩,⟨Z1871,Z5095,Z1871,Z1871⟩,⟨(R u64 Z2470 64),Z5735,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z228,Z3649,Z6835,Z228⟩,⟨Z1181,(R Z4564 u106 106),Z7506,Z1181⟩,⟨Z2023,(R Z5252 u114 114),Z2023,Z2023⟩,⟨(R u53 Z2722 53),(R Z5854 u114 114),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3832,Z7048,(R u14 Z453 14)⟩,⟨Z1394,(R (R Z4921 u15 15) u79 79),Z7810,Z1394⟩,⟨Z2215,Z5402,Z2215,Z2215⟩,⟨(R u56 Z2882 56),Z6153,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4102 u15 15) u79 79),Z7164,(R u14 Z667 14)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2356,(R Z5544 u106 106),Z2356,Z2356⟩,⟨(R (R Z3103 u123 123) u128 128),Z6406,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,Z6745,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4350,Z7392,(R u117 Z1062 117)⟩,⟨Z1935,Z5135,Z1935,Z1935⟩,⟨Z2502,(R Z5761 u106 106),Z2502,Z2502⟩⟩,⟨⟨Z304,Z3712,Z6888,Z304⟩,⟨(R u57 Z1242 57),(R Z4625 u114 114),Z7576,(R u57 Z1242 57)⟩,⟨Z2058,Z5311,Z2058,Z2058⟩,⟨(R u117 Z2745 117),Z5982,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3877,Z7071,(R Z540 u79 79)⟩,⟨(R u96 Z1439 96),(R (R Z4940 u15 15) u79 79),Z7844,(R u96 Z1439 96)⟩,⟨Z2246,(R Z5444 u106 106),Z2246,Z2246⟩,⟨(R u121 Z2940 121),Z6214,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4141,Z7212,(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5026 u15 15) u79 79),Z1724,Z1724⟩,⟨Z2388,Z5660,Z2388,Z2388⟩,⟨(R u64 Z3218 64),Z6472,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,Z6775,(R u4 Z153 4)⟩,⟨Z1114,(R Z4398 u114 114),Z7428,Z1114⟩,⟨Z1964,Z5164,Z1964,Z1964⟩,⟨Z2583,(R Z5787 u106 106),Z2583,Z2583⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z6930,(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),(R Z4681 u114 114),Z7661,(R Z1310 u30 30)⟩,⟨(R u57 Z2093 57),Z5331,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2763 53),Z6054,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4051 u15 15) u79 79),Z7095,(R u68 Z574 68)⟩,⟨(R u94 Z1531 94),(R (R Z4958 u15 15) u79 79),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2290 u106 106),(R Z5472 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2973 121),Z6272,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z917,Z4181,Z7280,Z917⟩,⟨Z1790,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1790,Z1790⟩,⟨(R Z2423 u15 15),Z5682,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6581,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z6666,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4258,Z7323,(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5076,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2457 64),Z5717,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3613,Z6812,(R u1 Z176 1)⟩,⟨Z1163,Z4506,Z7472,Z1163⟩,⟨Z2004,Z5215,Z2004,Z2004⟩,⟨(R u56 Z2673 56),(R Z5827 u114 114),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3799,Z7016,(R u65 Z418 65)⟩,⟨Z1367,(R (R Z4905 u15 15) u79 79),Z7782,Z1367⟩,⟨Z2161,Z5382,Z2161,Z2161⟩,⟨(R u117 Z2847 117),Z6122,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7146,(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1588 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2344,Z5524,Z2344,Z2344⟩,⟨(R u64 Z3070 64),Z6350,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z6729,Z35⟩,⟨(R u68 Z1012 68),Z4306,Z7373,(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z5103,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z2474 64),Z5744,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3675,Z6859,(R u14 Z248 14)⟩,⟨(R u56 Z1195 56),(R Z4577 u106 106),Z7520,(R u56 Z1195 56)⟩,⟨Z2027,(R Z5268 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2729 53),(R Z5862 u114 114),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3839,Z7053,(R Z490 u106 106)⟩,⟨(R Z1419 u32 32),(R (R Z4926 u15 15) u79 79),Z7819,(R Z1419 u32 32)⟩,⟨Z2222,Z5416,Z2222,Z2222⟩,⟨(R u57 Z2918 57),Z6162,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4112 u15 15) u79 79),Z7170,(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z5011 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2360,Z5552,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6426,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3531,Z6760,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z4366,Z7403,(R u117 Z1069 117)⟩,⟨Z1943,Z5145,Z1943,Z1943⟩,⟨(R Z2506 u128 128),(R Z5766 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3719,Z6895,(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),Z4638,Z7601,(R u121 Z1270 121)⟩,⟨Z2067,Z5316,Z2067,Z2067⟩,⟨(R u117 Z2751 117),Z6002,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3881,Z7076,(R Z545 u79 79)⟩,⟨(R Z1470 u30 30),(R (R Z4944 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2264,Z5449,Z2264,Z2264⟩,⟨(R u121 Z2944 121),Z6226,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z873,(R Z4150 u106 106),Z7232,Z873⟩,⟨Z1736,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1736,Z1736⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5665 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3258 u123 123) u128 128),Z6486,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3574,Z6780,(R u4 Z158 4)⟩,⟨(R u94 Z1120 94),Z4417,Z7438,(R u94 Z1120 94)⟩,⟨Z1970,Z5177,Z1970,Z1970⟩,⟨Z2634,Z5795,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z365 68),Z3754,Z6941,(R u68 Z365 68)⟩,⟨(R Z1314 u30 30),(R Z4686 u114 114),Z7671,(R Z1314 u30 30)⟩,⟨(R u121 Z2125 121),Z5339,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6077,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4056 u15 15) u79 79),Z7107,(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z4963 u15 15) u79 79),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2294 u106 106),Z5478,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),Z6282,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z940,Z4194,Z7290,Z940⟩,⟨Z1805,(R (R Z5050 u15 15) u79 79),Z1805,Z1805⟩,⟨Z2429,Z5688,Z2429,Z2429⟩,⟨Z3319,Z6602,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,Z6678,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4274 u106 106),Z7332,(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5081,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2462 64),Z5723,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3635,Z6820,(R u65 Z207 65)⟩,⟨Z1172,(R Z4529 u114 114),Z7477,Z1172⟩,⟨Z2010,Z5223,Z2010,Z2010⟩,⟨Z2700,Z5836,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z427 65),Z3806,Z7025,(R u65 Z427 65)⟩,⟨Z1375,(R (R Z4910 u15 15) u79 79),Z7787,Z1375⟩,⟨Z2196,Z5389,Z2196,Z2196⟩,⟨(R u56 Z2869 56),Z6126,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4088 u15 15) u79 79),Z7152,(R u14 Z653 14)⟩,⟨Z1597,(R (R Z4997 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2348,Z5534,Z2348,Z2348⟩,⟨Z3092,Z6370,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,Z6735,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4322,Z7381,Z1023⟩,⟨(R u117 Z1909 117),Z5107,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2485,Z5752,Z2485,Z2485⟩⟩,⟨⟨(R Z276 u78 78),Z3683,Z6869,(R Z276 u78 78)⟩,⟨Z1211,Z4589,Z7542,Z1211⟩,⟨Z2032,(R Z5276 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2736 53),Z5872,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3861,Z7059,(R Z514 u15 15)⟩,⟨(R u96 Z1425 96),(R (R Z4930 u15 15) u79 79),Z7827,(R u96 Z1425 96)⟩,⟨(R Z2236 u123 123),(R Z5421 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2927 57),Z6178,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4118 u15 15) u79 79),Z7185,(R u96 Z803 96)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u14 Z2364 14),Z5565,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6442,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3539,Z6765,(R u4 Z145 4)⟩,⟨Z1088,(R Z4381 u106 106),Z7411,Z1088⟩,⟨Z1949,(R Z5150 u106 106),Z1949,Z1949⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5773 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z334,Z3727,Z6911,Z334⟩,⟨(R u121 Z1279 121),(R Z4652 u114 114),Z7619,(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),Z5320,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6016,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,Z7080,(R u4 Z554 4)⟩,⟨(R u94 Z1476 94),(R (R Z4949 u15 15) u79 79),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2273,Z5457,Z2273,Z2273⟩,⟨(R u57 Z2949 57),Z6246,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,Z4158,Z7242,Z885⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5035 u15 15) u79 79),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2404,(R Z5670 u106 106),Z2404,Z2404⟩,⟨(R u64 Z3265 64),Z6510,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3582,Z6785,(R u68 Z163 68)⟩,⟨Z1132,(R Z4473 u106 106),Z7455,Z1132⟩,⟨Z1974,Z5192,Z1974,Z1974⟩,⟨Z2646,(R Z5804 u114 114),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z372 68),Z3775,Z6964,(R u68 Z372 68)⟩,⟨Z1328,Z4698,Z7678,Z1328⟩,⟨Z2137,(R Z5357 u114 114),Z2137,Z2137⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6086,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4063 u15 15) u79 79),Z7112,(R u68 Z590 68)⟩,⟨Z1553,(R (R Z4968 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2316,Z5487,Z2316,Z2316⟩,⟨(R u57 Z3010 57),Z6302,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z950,(R Z4214 u106 106),Z7296,Z950⟩,⟨Z1815,Z5057,Z1815,Z1815⟩,⟨Z2435,(R Z5693 u114 114),Z2435,Z2435⟩,⟨Z3333,Z6618,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39642 ok39642)
