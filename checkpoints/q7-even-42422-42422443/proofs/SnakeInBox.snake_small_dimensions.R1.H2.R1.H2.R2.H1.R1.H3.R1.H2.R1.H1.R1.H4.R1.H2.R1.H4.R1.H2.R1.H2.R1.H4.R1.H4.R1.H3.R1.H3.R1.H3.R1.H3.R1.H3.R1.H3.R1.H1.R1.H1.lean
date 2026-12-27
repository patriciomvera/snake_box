import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140204511772894) (lf 6494001588452941152268) (lf 90117)) (node (lf 11208532131) (lf 15033475168) (lf 8117459193125526880288) (lf 11208532131)) (node (lf 127008023044291) (lf 123156980039726) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321435) (lf 1144031961552699476) (lf 15101321435) (lf 15101321435))) (node (node (lf 1646745) (lf 3227943) (lf 792711603903922190) (lf 1646745)) (node (lf 3020251171) (lf 123151745449989) (lf 8560136023695180660784) (lf 3020251171)) (node (lf 130306960629901) (lf 12214632502) (lf 130306960629901) (lf 130306960629901)) (node (lf 107598678076771388835266596) (lf 1022420478901846028) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 7305757411287486660628) (lf 7674638256168252850316)) (node (lf 1071952929991475342) (lf 819228) (lf 990910671452045374) (lf 1071952929991475342)) (node (lf 51132995510293) (lf 138555109113976) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389500973) (lf 1022424878290599968) (lf 8389500973) (lf 8389500973))) (node (node (lf 50029725442067) (lf 3408255) (lf 7305703371390492999706) (lf 50029725442067)) (node (lf 1126003273486450858) (lf 1135043453861691420) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961290) (lf 9298167921729048674362) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023543) (lf 1044959921408114758) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1138823) (lf 3449251) (lf 7231970430594467725324) (lf 1138823)) (node (lf 92370051022980) (lf 17046741118) (lf 6789194542823244169252) (lf 92370051022980)) (node (lf 7047094345) (lf 918829987132964910) (lf 7047094345) (lf 7047094345)) (node (lf 9371954918371161194702) (lf 8265123247394833252438) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1155085) (lf 3424567) (lf 6493929535256949604372) (lf 1155085)) (node (lf 24741897609229) (lf 1117012562409111557) (lf 8191291214212866113584) (lf 24741897609229)) (node (lf 114912858300615) (lf 113263388508236) (lf 114912858300615) (lf 114912858300615)) (node (lf 7047274597) (lf 1022401787740766228) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013756563) (lf 3244383) (lf 7969930269934786052116) (lf 12013756563)) (node (lf 12282388643) (lf 963872580610506780) (lf 8560289158177139441734) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 9150512902146787754038) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114718439) (lf 1022413883576811558) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129237069845) (lf 119852807454725) (lf 8560181047596826542106) (lf 51129237069845)) (node (lf 69823216705591) (lf 119858310889516) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555817045) (lf 8265123241897275113548) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783959) (lf 6493893502061884063756) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1351813) (lf 3211535) (lf 8117459182130410602508) (lf 1351813)) (node (lf 100617059360931) (lf 927843786745823290) (lf 8117504231320823922724) (lf 100617059360931)) (node (lf 6107537483) (lf 1008901980485746734) (lf 6107537483) (lf 6107537483)) (node (lf 53332555735073) (lf 9372081014206750490710) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 6125039689778361270292) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 1135043454465704056) (lf 8560280143281303289912) (lf 130304812916909)) (node (lf 5436465229) (lf 139651802185806) (lf 5436465229) (lf 5436465229)) (node (lf 893027) (lf 1022439171136667668) (lf 893027) (lf 893027))) (node (node (lf 10256777044238889312262) (lf 3539303) (lf 8560009908611962896406) (lf 10256777044238889312262)) (node (lf 101717107957927) (lf 1035941170838618140) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1116992771199893558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 1044931878828441648) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736230924) (lf 1135001673023848492) (lf 8560036935707285307424) (lf 85837127663781805736230924)) (node (lf 97322144410151951708749891) (lf 9150422824656682041388) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 68725718556749) (lf 981897974504915022) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238745) (lf 7674512144379207122956) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598033) (lf 3244315) (lf 8117234003248553295886) (lf 598033)) (node (lf 7046766629) (lf 1135019264605519877) (lf 990883183661137958) (lf 7046766629)) (node (lf 51132727140365) (lf 1116988373153382446) (lf 51132727140365) (lf 51132727140365)) (node (lf 1013431976714764496) (lf 9372081019704308629600) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2214731789) (lf 3457357) (lf 8117315071340380995604) (lf 2214731789)) (node (lf 34637770711055) (lf 927837185984806940) (lf 8560226102284798001212) (lf 34637770711055)) (node (lf 1008921229322158224) (lf 14630551642) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1958091) (lf 1022405086678351898) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 3506547) (lf 7674737329858134196246) (lf 5972893717)) (node (lf 12416639129) (lf 1008926169741606940) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930391) (lf 8265069188806141919290) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023635) (lf 124809334456382) (lf 2023635) (lf 2023635))) (node (node (lf 122056126677134) (lf 12214255621) (lf 7969840204539308245024) (lf 122056126677134)) (node (lf 112163408068740) (lf 9371927868729675431980) (lf 112163408068740) (lf 112163408068740)) (node (lf 53332690034767) (lf 9371927887421373104206) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056411) (lf 8117261023746805940236) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 155655) (lf 1040509) (lf 6936768482219049484300) (lf 155655)) (node (lf 12013854883) (lf 1106020) (lf 8117504229121800667168) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321423) (lf 1135026961187029076) (lf 15101321423) (lf 15101321423))) (node (node (lf 1006739467) (lf 3440941) (lf 8117360104038119899150) (lf 1006739467)) (node (lf 3959775243) (lf 136347495596037) (lf 990888681219276848) (lf 3959775243)) (node (lf 8707854109071898132620) (lf 139650191573046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108203214782563847118798886) (lf 1022431474018287628) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3422724115) (lf 3211609) (lf 8191201126827155750932) (lf 3422724115)) (node (lf 3288703017) (lf 17046683676) (lf 8117504248913009967172) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 9150422830154240180278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906480301) (lf 1022438072430329888) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 3539327) (lf 8560081968405024210970) (lf 12550627475)) (node (lf 1126002723126591642) (lf 6715398563727063498796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825607806998102042) (lf 9372080998813587701818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 1022439175163199568) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8117414146134136815628) (lf 1335435)) (node (lf 30239724216359) (lf 100061195714565) (lf 8560081973902582349860) (lf 30239724216359)) (node (lf 14027399367) (lf 9150503890549486485550) (lf 14027399367) (lf 14027399367)) (node (lf 6510338141) (lf 1008923970986836054) (lf 6510338141) (lf 6510338141))) (node (node (lf 80999653353768227677749252) (lf 3277113) (lf 8117243013746342936596) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 1135030260460388448) (lf 8191345257408394657840) (lf 33538124849165)) (node (lf 114912858267791) (lf 123158993305676) (lf 114912858267791) (lf 114912858267791)) (node (lf 7047274537) (lf 792714904921833492) (lf 7047274537) (lf 7047274537))) (node (node (lf 46731190542357) (lf 3514795) (lf 8117540251321749930004) (lf 46731190542357)) (node (lf 837769598262853778) (lf 927853678659469340) (lf 8560280156475442823248) (lf 837769598262853778)) (node (lf 119311441748119) (lf 981884780365381686) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718383) (lf 1022424878693253158) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888187405) (lf 136347495137285) (lf 8560262112390119358490) (lf 18143888187405)) (node (lf 1432213954964701230) (lf 136350985551916) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 51133398294605) (lf 1008918473428697164) (lf 51133398294605) (lf 51133398294605)) (node (lf 16577650871) (lf 7969633027961332547596) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 319495) (lf 3326223) (lf 8191291194421656813580) (lf 319495)) (node (lf 6715398561535624495238) (lf 963872583764852794) (lf 6936768496512700645414) (lf 6715398561535624495238)) (node (lf 13758980291) (lf 8265105211006091182126) (lf 13758980291) (lf 13758980291)) (node (lf 6510288929) (lf 9371954915616207143002) (lf 6510288929) (lf 6510288929))) (node (node (lf 11745239183) (lf 3227973) (lf 720657308400746516) (lf 11745239183)) (node (lf 130304812884109) (lf 1144052852273938437) (lf 999902477678002236) (lf 130304812884109)) (node (lf 5436448841) (lf 819284) (lf 5436448841) (lf 5436448841)) (node (lf 909355) (lf 1022407285433204758) (lf 909355) (lf 909355))) (node (node (lf 118209782161559) (lf 3457387) (lf 7674593214670058078230) (lf 118209782161559)) (node (lf 828762948696850582) (lf 117653516222492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 9298194941127789690934) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 1044959920468590648) (lf 974899) (lf 974899))) (node (node (lf 10805764239) (lf 918829990421299246) (lf 7305703374689027883040) (lf 10805764239)) (node (lf 13624729795) (lf 8043699245025388494892) (lf 13624729795) (lf 13624729795)) (node (lf 123709890977997) (lf 1144027563506171982) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933528) (lf 8559955859918876213260) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187975) (lf 3490077) (lf 8559964868217642598414) (lf 1187975)) (node (lf 11342766245) (lf 113258623828046) (lf 8117504232420335550502) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 9298194936729743179822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1013430876934635680) (lf 1144050653250650212) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5436088337) (lf 3440975) (lf 7231916391796985692180) (lf 5436088337)) (node (lf 91277957943850287122137102) (lf 1008901980485435420) (lf 8560280145480326545468) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 139652607492186) (lf 6107603027) (lf 6107603027)) (node (lf 2056395) (lf 1022425977399590938) (lf 2056395) (lf 2056395))) (node (node (lf 10268893333) (lf 3449251) (lf 8560280124589605617686) (lf 10268893333)) (node (lf 16711622809) (lf 1135026961187029020) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 981886979388637242) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859795) (lf 1022425980218163268) (lf 1859795) (lf 1859795))) (node (node (lf 1297089471455658008) (lf 13690830853) (lf 882793492458749984) (lf 1297089471455658008)) (node (lf 47834057990211) (lf 9150620983040286703660) (lf 47834057990211) (lf 47834057990211)) (node (lf 69825498701903) (lf 1117005965339426894) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104664395965) (lf 6789122472035066576908) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286739) (lf 1040481) (lf 7674638245168773726220) (lf 286739)) (node (lf 55528357404707) (lf 16644087928) (lf 8191327234213792120864) (lf 55528357404707)) (node (lf 4899528773) (lf 9150404811357684154414) (lf 4899528773) (lf 4899528773)) (node (lf 14967070935) (lf 126450683117652) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403029131) (lf 3408175) (lf 990869989521604622) (lf 10403029131)) (node (lf 11611234443) (lf 139646903238740) (lf 7674728336952530599984) (lf 11611234443)) (node (lf 44535523139599) (lf 117660227125306) (lf 44535523139599) (lf 44535523139599)) (node (lf 128108608413863) (lf 1044959917515800588) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5570224147) (lf 3342681) (lf 990873288056487956) (lf 5570224147)) (node (lf 11879702673) (lf 963870381587218460) (lf 8191345268403510935620) (lf 11879702673)) (node (lf 1761367) (lf 8043699250522946633782) (lf 1761367) (lf 1761367)) (node (lf 909391) (lf 1022408385884373028) (lf 909391) (lf 909391))) (node (node (lf 14698373275) (lf 95666571690012) (lf 8117414153830718210074) (lf 14698373275)) (node (lf 68723570860061) (lf 9150368781461153497132) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733373595) (lf 981896874993287244) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 1022439175700070488) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3260681) (lf 936825693676224524) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 981884780365135877) (lf 7231970443788607258660) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8043708253324154880046) (lf 14564270277) (lf 14564270277)) (node (lf 53332690018337) (lf 1117010363385938006) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835723) (lf 3440955) (lf 6789095454835348815892) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 139646433263621) (lf 8117414170323392626744) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 139651667968076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835915977) (lf 1022420479438716948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83572884127876) (lf 3457381) (lf 8560289130689348747284) (lf 83572884127876)) (node (lf 31339772698647) (lf 1117004865827602460) (lf 8560289168072744091736) (lf 31339772698647)) (node (lf 119311441649815) (lf 9298122883533751631926) (lf 119311441649815) (lf 119311441649815)) (node (lf 7449747505) (lf 1022418282294476848) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521677) (lf 11543814188) (lf 6493992592248802672672) (lf 51129505521677)) (node (lf 12416589985) (lf 7527091331768779194412) (lf 12416589985) (lf 12416589985)) (node (lf 51133398229021) (lf 1035940071327170636) (lf 51133398229021) (lf 51133398229021)) (node (lf 8121032793) (lf 5903624713299868942348) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1368199) (lf 3277077) (lf 8191345237617185357836) (lf 1368199)) (node (lf 8486322024707295297670) (lf 927853682350473292) (lf 8117360117232259432486) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 8265123225404600696878) (lf 14698537163) (lf 14698537163)) (node (lf 123710025212065) (lf 9371981937213971415130) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13892706443) (lf 3227975) (lf 8191075026037589147668) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 819749693805658140) (lf 7969876248729490063420) (lf 8707709976289488486540)) (node (lf 114912858316945) (lf 17046683732) (lf 114912858316945) (lf 114912858316945)) (node (lf 109412288176133264657432618) (lf 1022424877619511318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429905047) (lf 3375473) (lf 8117360108436166410262) (lf 14429905047)) (node (lf 1107986675685179542) (lf 136347495596060) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426882133) (lf 9372080996614564446262) (lf 66526426882133) (lf 66526426882133)) (node (lf 111830139851395718072385586) (lf 1022431477239513148) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966546583) (lf 981880382318559237) (lf 8191147090228696973344) (lf 14966546583)) (node (lf 46734412161093) (lf 963864884029325356) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232520908) (lf 8486466157483194499150) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121531562716496056) (lf 8117243009348296425484) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1187973) (lf 3244321) (lf 7231844330904412749838) (lf 1187973)) (node (lf 11879653541) (lf 1117005965339246597) (lf 8117396151526836600880) (lf 11879653541)) (node (lf 114912724082829) (lf 9372080992216517935150) (lf 114912724082829) (lf 114912724082829)) (node (lf 811075) (lf 9372081023002843512934) (lf 811075) (lf 811075))) (node (node (lf 11879456911) (lf 3244369) (lf 8117360107336654782484) (lf 11879456911)) (node (lf 131403519221927) (lf 12214255644) (lf 990899676335603774) (lf 131403519221927)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 893029) (lf 1130524463084568602) (lf 893029) (lf 893029))) (node (node (lf 10805780629) (lf 3375485) (lf 720660606935629850) (lf 10805780629)) (node (lf 34638576115739) (lf 1135030259721961500) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454570648) (lf 8043744288718243676218) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007157) (lf 1022438074846249028) (lf 2007157) (lf 2007157))) (node (node (lf 1319065) (lf 1089620) (lf 999887084515213344) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69825364418639) (lf 9298276019115222040654) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054572732) (lf 7674566187574735667212) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 991329) (lf 8560081960708442816524) (lf 1138821)) (node (lf 10773348921001831055364) (lf 16912523388) (lf 8560289137286418513952) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 9150422825756193669166) (lf 5436416069) (lf 5436416069)) (node (lf 140202699579599) (lf 1144040757645852756) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476787339) (lf 3244337) (lf 8117504219226196017166) (lf 11476787339)) (node (lf 12550758563) (lf 1117010363385823237) (lf 8117459201921619902512) (lf 12550758563)) (node (lf 43435743043599) (lf 126456320278586) (lf 43435743043599) (lf 43435743043599)) (node (lf 9076870068535266394278) (lf 1022424877082640398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161191059) (lf 3473755) (lf 8560172037099036901396) (lf 14161191059)) (node (lf 1466419) (lf 1116992771199516700) (lf 8560226107782356140102) (lf 1466419)) (node (lf 48934106488855) (lf 9371864823832450269238) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927727) (lf 1022425978070679588) (lf 7449927727) (lf 7449927727))) (node (node (lf 33537319477275) (lf 1105948) (lf 8560172040397571784730) (lf 33537319477275)) (node (lf 139100906021037) (lf 112161729380396) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956933029609626) (lf 1144026463994544204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130791) (lf 1044959923018727518) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 303109) (lf 3244301) (lf 1044912086343729164) (lf 303109)) (node (lf 127004935774371) (lf 1116992772072472630) (lf 990882084149510180) (lf 127004935774371)) (node (lf 15638143177) (lf 9298086850338686091310) (lf 15638143177) (lf 15638143177)) (node (lf 53332555800657) (lf 9298194958719975735382) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 918828891447050372) (lf 3162431) (lf 7969687075554907602964) (lf 918828891447050372)) (node (lf 103915460059277) (lf 1135033558995271782) (lf 8117504242315940200504) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 13825245262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 128108541313192) (lf 1022431474555158548) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1237015) (lf 3408231) (lf 6789122477532624715798) (lf 1237015)) (node (lf 65424633159703) (lf 963883575726948380) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 9371927874227233570870) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047094321) (lf 1022425978875985968) (lf 7047094321) (lf 7047094321))) (node (node (lf 51131384569877) (lf 963864887183458348) (lf 6936723457217891975200) (lf 51131384569877)) (node (lf 12617908384) (lf 9371765739143089799212) (lf 12617908384) (lf 12617908384)) (node (lf 53332555767837) (lf 9371981929517390020684) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643491687329514818043960) (lf 6936642381429482881036) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335877) (lf 3227927) (lf 6124985643284297842702) (lf 335877)) (node (lf 3825541159) (lf 981896877879017548) (lf 8560118003799113007142) (lf 3825541159)) (node (lf 1679437) (lf 1008901980754280494) (lf 1679437) (lf 1679437)) (node (lf 123709890961617) (lf 1035951066443448416) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1140973581) (lf 3375433) (lf 8117306064141126238228) (lf 1140973581)) (node (lf 34637904994343) (lf 1116987273641295900) (lf 8191246184813662093372) (lf 34637904994343)) (node (lf 123709085556881) (lf 136353804124246) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941707) (lf 1022438071759241238) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 3359091) (lf 846759197478977558) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 1008923970718318620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 9371864826031473524794) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007251) (lf 114355853721662) (lf 2007251) (lf 2007251))) (node (node (lf 999887088542466190) (lf 1135002771930857477) (lf 8560118000500578123808) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 1144008871808499756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138553297944780) (lf 8265123242996786741326) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007707) (lf 6789095450437302304780) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253521) (lf 3260709) (lf 8560009904213916385294) (lf 1253521)) (node (lf 15637815465) (lf 117653516222469) (lf 7674692308155511570480) (lf 15637815465)) (node (lf 130306960662733) (lf 12214501430) (lf 130306960662733) (lf 130306960662733)) (node (lf 57731139018789) (lf 1022405085738827788) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3473749) (lf 8117396136133673811988) (lf 14026940557)) (node (lf 1071953480082866342) (lf 688156) (lf 1044943972181000254) (lf 1071953480082866342)) (node (lf 51132995625029) (lf 17046683748) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389501029) (lf 1130500274231050272) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3506557) (lf 8191075029336124031002) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 139646433263644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 9371909862027747311674) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 1022431477910601798) (lf 8389566549) (lf 8389566549))) (node (node (lf 1843361) (lf 14630469637) (lf 8117450185926272122912) (lf 1843361)) (node (lf 127007486189767) (lf 113261375242286) (lf 127007486189767) (lf 127007486189767)) (node (lf 12913288357932668993614) (lf 117654455763028) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 8523604031) (lf 8560009903114404757516) (lf 8523604031) (lf 8523604031)))))) (node (node (node (node (node (lf 155653) (lf 140204511707358) (lf 6936723446222775697420) (lf 155653)) (node (lf 11476967587) (lf 15033491552) (lf 8191246169420499304480) (lf 11476967587)) (node (lf 127008023109831) (lf 11677761582) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202833862871) (lf 1008926169741606996) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1646761) (lf 3260711) (lf 7231916388498450808846) (lf 1646761)) (node (lf 3959791659) (lf 123154228576340) (lf 882802288551772208) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 126456051843126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892455) (lf 1130506869958737932) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3473751) (lf 7674692292762348781588) (lf 1204243)) (node (lf 1450033) (lf 15435874332) (lf 1044953867785797694) (lf 1450033)) (node (lf 64327135043605) (lf 139654620758136) (lf 64327135043605) (lf 64327135043605)) (node (lf 7315497005) (lf 1022425977802244128) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738724379) (lf 3441023) (lf 7674638252865355120666) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 1144050653250650140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961242) (lf 9371954898024021098554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523817079) (lf 1022435876628267088) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204359) (lf 3482023) (lf 7305757406889440149516) (lf 1204359)) (node (lf 94569074278532) (lf 17046757502) (lf 6936768495413189017636) (lf 94569074278532)) (node (lf 7047159881) (lf 8043699246124900122670) (lf 7047159881) (lf 7047159881)) (node (lf 1843297) (lf 9150566962934502342742) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3522871) (lf 6789077440436839301140) (lf 24740957921293)) (node (lf 33538393350181) (lf 1117012563281772634) (lf 8560226095687728234544) (lf 33538393350181)) (node (lf 114912858300559) (lf 13690896460) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500755045) (lf 720657310883774484) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 3277151) (lf 8117504222524730900500) (lf 14161240211)) (node (lf 12282388627) (lf 981886979388424220) (lf 8117540284307098763344) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 9298086854736732602422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040911055) (lf 1022418281623388198) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537051025421) (lf 123154362794012) (lf 8117504225823265783834) (lf 33537051025421)) (node (lf 69823216705583) (lf 123156845821996) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555817037) (lf 9150566957436944203852) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783927) (lf 6936615359831718608908) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1613957) (lf 3244303) (lf 8191246158425383026700) (lf 1613957)) (node (lf 127005338427555) (lf 102260219002885) (lf 8560280132286187012132) (lf 127005338427555)) (node (lf 6107553867) (lf 1116988373153251374) (lf 6107553867) (lf 6107553867)) (node (lf 6510321697) (lf 1008926170010091610) (lf 6510321697) (lf 6510321697))) (node (node (lf 9961593089371192508422) (lf 3359043) (lf 6493974571253223391252) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 1144050653250650117) (lf 8560289150480558047288) (lf 130304007577741)) (node (lf 5436465225) (lf 14362001492) (lf 5436465225) (lf 5436465225)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003))) (node (node (lf 118207768879251) (lf 3359083) (lf 6936714444521079078934) (lf 118207768879251)) (node (lf 101717107859607) (lf 1117005965339246620) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1135007169977810998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958515) (lf 1022424879901212728) (lf 958515) (lf 958515))) (node (node (lf 10805797015) (lf 1144008872278605868) (lf 6936768493214165762080) (lf 10805797015)) (node (lf 13356277955) (lf 9371783753541599313964) (lf 13356277955) (lf 13356277955)) (node (lf 51132995575837) (lf 1035941170838667342) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905641238713) (lf 7969660049559096819724) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598041) (lf 3277083) (lf 8559955861018387841038) (lf 598041)) (node (lf 3825606697) (lf 1135019265344110668) (lf 999890383050096678) (lf 3825606697)) (node (lf 51132458639373) (lf 1135002771931299886) (lf 51132458639373) (lf 51132458639373)) (node (lf 1013431976714764448) (lf 1135033558256894052) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 3288473613) (lf 3490125) (lf 6789194534027151147028) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 95663149137948) (lf 8117540273311982485564) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 126458467762266) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958059) (lf 1022407285701640218) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3539315) (lf 7969885235038023893014) (lf 3825475609)) (node (lf 16711622839) (lf 119853479051292) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509721) (lf 9150512904345811009594) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023603) (lf 122052435230782) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 12214902838) (lf 8117414157129253093408) (lf 1318945)) (node (lf 112163609419908) (lf 8486511174787770613804) (lf 112163609419908) (lf 112163609419908)) (node (lf 69825498701915) (lf 1008919572940324942) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056379) (lf 8191048000041778364428) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 155659) (lf 8523849825) (lf 792710504392294412) (lf 155659)) (node (lf 12013887651) (lf 15435874309) (lf 8191291205416773091360) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 139649654702126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114603743) (lf 1144034160575987796) (lf 17114603743) (lf 17114603743))) (node (node (lf 1812045835) (lf 3457325) (lf 8560081961807954444302) (lf 1812045835)) (node (lf 11745468587) (lf 136348368306260) (lf 999895880608235568) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 112162668904506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108202919607636519910162470) (lf 1022435872064864268) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 5570207763) (lf 3227993) (lf 8560136008302017871892) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 918834384642424860) (lf 8191291225207982391364) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 9297996782744185028662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1957999) (lf 1130524463487221792) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 3244417) (lf 8117396139432208695322) (lf 14698111123)) (node (lf 1548349) (lf 6862972516317008347180) (lf 1548349) (lf 1548349)) (node (lf 122610379350227) (lf 8265069198701746569292) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800679) (lf 1044959922079203408) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8191201122429109239820) (lf 1597579)) (node (lf 56628540153895) (lf 100064484294710) (lf 8117396144929766834212) (lf 56628540153895)) (node (lf 14564270279) (lf 9298077843139431333934) (lf 14564270279) (lf 14564270279)) (node (lf 53332690051105) (lf 8486511197877514797142) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 81000833945388945089052676) (lf 3309881) (lf 8559964871516177481748) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 1144037459715145824) (lf 8560280138883256778800) (lf 59926403915789)) (node (lf 131405666967695) (lf 13691027532) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121032805) (lf 1022413882368851988) (lf 8121032805) (lf 8121032805))) (node (node (lf 10182728842672787832836) (lf 3375461) (lf 8560262109091584475156) (lf 10182728842672787832836)) (node (lf 1499191) (lf 112155823800348) (lf 8560289163674697580624) (lf 1499191)) (node (lf 122610110881991) (lf 1135007169977679926) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040714415) (lf 1022425978204897318) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537319477269) (lf 136348368306204) (lf 8191345245313766752282) (lf 33537319477269)) (node (lf 12685090993) (lf 138550008840236) (lf 12685090993) (lf 12685090993)) (node (lf 68725718605909) (lf 8486511192379956658252) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 8117206980551277395980) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3178773) (lf 8560226075896518934540) (lf 581639)) (node (lf 8486285992611741450374) (lf 102263507681338) (lf 792724798043455526) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 9150548926545760272430) (lf 14698520779) (lf 14698520779)) (node (lf 6510223393) (lf 1144034160576069722) (lf 6510223393) (lf 6510223393))) (node (node (lf 13892722831) (lf 3342661) (lf 7674566191972782178324) (lf 13892722831)) (node (lf 6936768500368374268044) (lf 1144052852743716988) (lf 1044938474622795836) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 15435874388) (lf 6510223437) (lf 6510223437)) (node (lf 811083) (lf 1022408384944848918) (lf 811083) (lf 811083))) (node (node (lf 12282159251) (lf 3506539) (lf 6936768487716607623190) (lf 12282159251)) (node (lf 1107986675685277862) (lf 119852807913500) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 9371981917422762115126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 124807186726972) (lf 811091) (lf 811091))) (node (node (lf 14966595735) (lf 927837185984806917) (lf 7674638256163890004000) (lf 14966595735)) (node (lf 14161600707) (lf 8265060173910305767468) (lf 14161600707) (lf 14161600707)) (node (lf 139103322218715) (lf 8043744299713359953998) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 6493929530858903093260) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253511) (lf 3522845) (lf 8117261024846317568014) (lf 1253511)) (node (lf 11879653543) (lf 963883575726948357) (lf 8560262118987189125158) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 9371981913024715604014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859683) (lf 1144052852273938532) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3457359) (lf 7305703368091958116372) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 1035923578652311580) (lf 8560289152679581302844) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 15033204832) (lf 6107619411) (lf 6107619411)) (node (lf 1663147) (lf 1022431474957811738) (lf 1663147) (lf 1663147))) (node (node (lf 10805780631) (lf 3473785) (lf 6493974574551758274586) (lf 10805780631)) (node (lf 1116994424628641944) (lf 1144034160575987740) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930329) (lf 1008908577555513402) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 1022431477776384068) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455658000) (lf 13691297868) (lf 936836688792502304) (lf 1297089471455658000)) (node (lf 56630687948871) (lf 9371981911925203976236) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 9150621001731984375886) (lf 52232909938767) (lf 52232909938767)) (node (lf 139104127525053) (lf 6936696424625011425292) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548883) (lf 1024121) (lf 7969786150348663422988) (lf 548883)) (node (lf 55528357437477) (lf 16643981319) (lf 8560262115688654241824) (lf 55528357437477)) (node (lf 5436416071) (lf 9297978763947629002798) (lf 5436416071) (lf 5436416071)) (node (lf 140202699612367) (lf 136347495727188) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11476770955) (lf 3440943) (lf 8560172033800502018062) (lf 11476770955)) (node (lf 11745452195) (lf 981902372551442437) (lf 8117450194722365145136) (lf 11745452195)) (node (lf 52232238784583) (lf 119859250413626) (lf 52232238784583) (lf 52232238784583)) (node (lf 135805726941351) (lf 1022398488803180558) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 3359067) (lf 999880487445446676) (lf 10134659219)) (node (lf 11879686313) (lf 981884780365135900) (lf 8560280149878373056580) (lf 11879686313)) (node (lf 48934106587207) (lf 8265060179407863906358) (lf 48934106587207) (lf 48934106587207)) (node (lf 909359) (lf 1022413883442593828) (lf 909359) (lf 909359))) (node (node (lf 981886983751221386) (lf 229381) (lf 990876586591371290) (lf 981886983751221386)) (node (lf 68723570745373) (lf 9371729710346070769708) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245066907) (lf 1008918473160163404) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798647) (lf 1044959922616074328) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 972854491232059404) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 100064484425782) (lf 7674692301558441803812) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 8265069182209072152622) (lf 15638012101) (lf 15638012101)) (node (lf 6510338129) (lf 1135024762163855446) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552868493) (lf 3473723) (lf 6936669407425293664276) (lf 112711552868493)) (node (lf 103915728511147) (lf 139646903238756) (lf 891813885987242040) (lf 103915728511147)) (node (lf 8191291231262545068174) (lf 13825114190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835915945) (lf 1130506870495608852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83572884127876) (lf 3506533) (lf 6493947550754970746902) (lf 83572884127876)) (node (lf 34638307680295) (lf 1135019264605519900) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 9371909859828724056118) (lf 135804250415255) (lf 135804250415255)) (node (lf 7315726417) (lf 1022420481317765168) (lf 7315726417) (lf 7315726417))) (node (node (lf 51131384602653) (lf 11543830572) (lf 8117306070738196004896) (lf 51131384602653)) (node (lf 103366442483872) (lf 819749695819005996) (lf 103366442483872) (lf 103366442483872)) (node (lf 68725718605853) (lf 1117004865827799116) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121032761) (lf 6051198665889813790732) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1630343) (lf 3293461) (lf 8560280119092047478796) (lf 1630343)) (node (lf 1384489) (lf 112155823800325) (lf 8560081975002093977638) (lf 1384489)) (node (lf 13893197963) (lf 9150566940944269787182) (lf 13893197963) (lf 13893197963)) (node (lf 123710025179345) (lf 9298276025712291807322) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13892968591) (lf 3260743) (lf 8560009907512451268628) (lf 13892968591)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8191237177614407335996) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 119861129461846) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958125) (lf 1022425977131155478) (lf 1958125) (lf 1958125))) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 8560081966206000955414) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 138546787287068) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 7600977394952135344186) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023669) (lf 1022435875286089788) (lf 2023669) (lf 2023669))) (node (node (lf 14966546575) (lf 981880385204600878) (lf 8560081971703559094304) (lf 14966546575)) (node (lf 55531042054213) (lf 1035922479140995116) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160135155916) (lf 9150548944137946316878) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121530463204868280) (lf 8559964867118130970636) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253509) (lf 3277089) (lf 7674566188674247294990) (lf 1253509)) (node (lf 12416524453) (lf 1117005966212005966) (lf 8560118009296671146032) (lf 12416524453)) (node (lf 121509793849485) (lf 102266795671606) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892579) (lf 9372081032898448162936) (lf 1892579) (lf 1892579))) (node (node (lf 14026940559) (lf 3342673) (lf 8191147083631627206676) (lf 14026940559)) (node (lf 131403519221903) (lf 12482723868) (lf 1044942872669356094) (lf 131403519221903)) (node (lf 14698569923) (lf 139653010145376) (lf 14698569923) (lf 14698569923)) (node (lf 1024109) (lf 1022439171539320858) (lf 1024109) (lf 1024109))) (node (node (lf 12416393365) (lf 3416479) (lf 7674566195271317061658) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1144037459110920220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 8265105217603160948794) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131109) (lf 1022439174357893188) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100813465) (lf 1106004) (lf 1044923081460006944) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 100067235512366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12913153249393756520526) (lf 9372062995410194464846) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1139548160517701820) (lf 7969714092754625363980) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 1729451534465302624) (lf 6936804511016068513804) (lf 1204357)) (node (lf 10773348923201055662084) (lf 16912449543) (lf 6936723459416915230756) (lf 10773348923201055662084)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 14967038159) (lf 1135043453861691476) (lf 14967038159) (lf 14967038159))) (node (node (lf 11476885643) (lf 3260721) (lf 8560226076996030562318) (lf 11476885643)) (node (lf 12550758539) (lf 1117010364258517078) (lf 8191246178216592326704) (lf 12550758539)) (node (lf 52232104501263) (lf 136351925076026) (lf 52232104501263) (lf 52232104501263)) (node (lf 9076843046387410583718) (lf 1022431474152505358) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3490139) (lf 8117459186528457113620) (lf 10403111059)) (node (lf 3959873587) (lf 918836583665713180) (lf 8117540278809540624454) (lf 3959873587)) (node (lf 52232641372183) (lf 927841584434233398) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735119) (lf 1022431475628900388) (lf 8523735119) (lf 8523735119))) (node (node (lf 51129505521691) (lf 100064618266652) (lf 7674737332057157451802) (lf 51129505521691)) (node (lf 16980091053) (lf 113261241024556) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 8265105227498765598796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130775) (lf 5903597691702104670220) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 565253) (lf 3260685) (lf 7674728317161321299980) (lf 565253)) (node (lf 100617059377319) (lf 1135007169977434117) (lf 999889283538468900) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 9371873826633658515502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6510321753) (lf 9371981935014948159574) (lf 6510321753) (lf 6510321753))) (node (node (lf 918828891648401540) (lf 3244351) (lf 8117261028144852451348) (lf 918828891648401540)) (node (lf 103915728511141) (lf 1144040758115811430) (lf 8560226100085774745656) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 126457662455886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117020816129196200) (lf 1022435872601735188) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10256632912558071889926) (lf 3424615) (lf 6936696430122569564182) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 981897974504865820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 8486511180285328752694) (lf 135804653068487) (lf 135804653068487)) (node (lf 663601) (lf 1022431476434206768) (lf 663601) (lf 663601))) (node (node (lf 51131384569869) (lf 981879285692973100) (lf 7231871362397781671968) (lf 51131384569869)) (node (lf 12349472928) (lf 7527109346167288709164) (lf 12349472928) (lf 12349472928)) (node (lf 68725987057741) (lf 9298276018015710412876) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456473) (lf 666609714825691148) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598021) (lf 3277079) (lf 6493920524759159963662) (lf 598021)) (node (lf 7046766631) (lf 1008918473160097797) (lf 846767993571999782) (lf 7046766631)) (node (lf 44535388921869) (lf 8486511175887282241582) (lf 44535388921869) (lf 44535388921869)) (node (lf 123709890961569) (lf 1144037459110953056) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2214731791) (lf 3375437) (lf 6494001592850987663380) (lf 2214731791)) (node (lf 26941189316623) (lf 1144008871808172060) (lf 7969930291925018607676) (lf 26941189316623)) (node (lf 1008921229322191048) (lf 138552827412566) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941675) (lf 1022439171270885398) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 3391859) (lf 7674692293861860409366) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 1035945568885194780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 927843783457488954) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007219) (lf 114357464334398) (lf 2007219) (lf 2007219))) (node (node (lf 122056529363094) (lf 1135002772669693998) (lf 846764695037116448) (lf 122056529363094)) (node (lf 112713432342723) (lf 8265105209906579554348) (lf 112713432342723) (lf 112713432342723)) (node (lf 138553499295948) (lf 8486484171881704013902) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007675) (lf 6936669403027247153164) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384593) (lf 3309861) (lf 6936714440123032567822) (lf 1384593)) (node (lf 15637881001) (lf 117656670355540) (lf 7969840213335401267248) (lf 15637881001)) (node (lf 121510062301325) (lf 117659958689846) (lf 121510062301325) (lf 121510062301325)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879587985) (lf 3490133) (lf 8560117993903508357140) (lf 11879587985)) (node (lf 8781442908838841073806) (lf 14362001436) (lf 972891874627551294) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 136354877866086) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 3539325) (lf 8560009910810986151962) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 1117019159478976540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 9150566947541339553850) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852564565) (lf 1022435875957178438) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813457) (lf 14630821978) (lf 8560172043696106668064) (lf 15100813457)) (node (lf 127008023060679) (lf 11677630510) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025195735) (lf 1035945568885194836) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 6493992581253686394892) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 548869) (lf 1148555360443678942) (lf 747674508118507532) (lf 548869)) (node (lf 12013838499) (lf 819205) (lf 8560181050895361425440) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 126455514972206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321431) (lf 1035947767908483156) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454317793767374980) (lf 3375405) (lf 7305703364793423233038) (lf 7379454317793767374980)) (node (lf 3020251147) (lf 123154362794068) (lf 891809487940730928) (lf 3020251147)) (node (lf 8117504253868195217548) (lf 136351656640566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731273252903) (lf 1022424876948422668) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3490135) (lf 7969840197942238478356) (lf 1543675923)) (node (lf 3288719405) (lf 16643981340) (lf 1044956066809086014) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 139654889193596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980484301) (lf 1022431475360464928) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404368996933625331722) (lf 3473791) (lf 8117360110635189665818) (lf 10404368996933625331722)) (node (lf 1126003273486385306) (lf 1144052852273938460) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357895706) (lf 9298276008120105762874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147495) (lf 990906273875329104) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7674692288364302270476) (lf 1335431)) (node (lf 94569275629700) (lf 927841584031383557) (lf 7674638258362913259556) (lf 94569275629700)) (node (lf 99135754527527676485877828) (lf 8265060175009817395246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 53332690051161) (lf 9298140915524447191126) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 42333143965709) (lf 3178809) (lf 6936651393026784149524) (lf 42333143965709)) (node (lf 26941055082509) (lf 1135026961187028997) (lf 8117540266714912718896) (lf 26941055082509)) (node (lf 122609573945543) (lf 117661435084876) (lf 122609573945543) (lf 122609573945543)) (node (lf 57731273498665) (lf 1022405086275698708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 8191291198819703324692) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1116994970222805020) (lf 8191327260602071187536) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 9371873831031705026614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16040911023) (lf 1022420480646676518) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129237069837) (lf 6711115783) (lf 8191291202118238208026) (lf 51129237069837)) (node (lf 69823216672815) (lf 11543543852) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725987057755) (lf 9298140910026889052236) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781975) (lf 639588117061419020) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3260687) (lf 8560181039900245147660) (lf 122887)) (node (lf 127005875298467) (lf 102263507550266) (lf 8560289139485441769508) (lf 127005875298467)) (node (lf 6107521091) (lf 1135002771931168814) (lf 6107521091) (lf 6107521091)) (node (lf 6510288977) (lf 8486511200076538052698) (lf 6510288977) (lf 6510288977))) (node (node (lf 81605370723237347941498886) (lf 3178821) (lf 6789122476433113088020) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 1144050653720461432) (lf 882808885621538876) (lf 103915460010125)) (node (lf 6510223439) (lf 14630469716) (lf 6510223439) (lf 6510223439)) (node (lf 892971) (lf 1130531059751780372) (lf 892971) (lf 892971))) (node (node (lf 12282175639) (lf 3391851) (lf 8560027923010472411158) (lf 12282175639)) (node (lf 135802102669463) (lf 1135020364117164060) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1144014369366769718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 1022431476971077688) (lf 974947) (lf 974947))) (node (node (lf 10805797007) (lf 11677319173) (lf 792721499508572192) (lf 10805797007)) (node (lf 13624713411) (lf 7600977387255553949740) (lf 13624713411) (lf 13624713411)) (node (lf 68725718556701) (lf 1117005965339295822) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641107641) (lf 8117234002149041668108) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598057) (lf 3375389) (lf 6493929531958414721038) (lf 598057)) (node (lf 7046832169) (lf 1144026464464650316) (lf 8560172046994641551398) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 1144009971320258606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1013431976714698912) (lf 1144040757645852772) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957261) (lf 3539277) (lf 6936768486617095995412) (lf 5435957261)) (node (lf 91277957880799342247591950) (lf 963865983540641820) (lf 8560262131081817030716) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 1022413882771505178) (lf 1859787) (lf 1859787))) (node (node (lf 5972959257) (lf 3252619) (lf 8117504223624242528278) (lf 5972959257)) (node (lf 136901614297241) (lf 1035947767908483100) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043081) (lf 9298086856935755857978) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056419) (lf 127550328954942) (lf 2056419) (lf 2056419))) (node (node (lf 1297054836503805968) (lf 12482723845) (lf 8191201133424225517600) (lf 1297054836503805968)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 53332690001999) (lf 9298167932724164952142) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072701) (lf 8559982881516640485388) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286731) (lf 1040505) (lf 7231916387398939181068) (lf 286731)) (node (lf 8338730055520019054755) (lf 15436128358) (lf 8560226086891635212320) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 819750795330633774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099727) (lf 1135030259721961556) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1812062219) (lf 3506477) (lf 8117396132835138928654) (lf 1812062219)) (node (lf 11611234467) (lf 138547525812308) (lf 1044931877553029168) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 113262180548666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108203214782563297027211302) (lf 999876089734742028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3277145) (lf 882786895388983316) (lf 1812127763)) (node (lf 11879702701) (lf 927841584031383580) (lf 8560226106682844512324) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 7600977392753112088630) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 909415) (lf 1022439171941974048) (lf 909415) (lf 909415))) (node (node (lf 12550627467) (lf 95666571689989) (lf 846761396502233114) (lf 12550627467)) (node (lf 33539064438813) (lf 7527055302971760164908) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610379350171) (lf 927853680135880780) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 1130531063778312272) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335443) (lf 3211529) (lf 8560136003903971360780) (lf 1335443)) (node (lf 56628540203047) (lf 963870381587218437) (lf 8560118002699601379364) (lf 56628540203047)) (node (lf 15638012103) (lf 9371864819434403758126) (lf 15638012103) (lf 15638012103)) (node (lf 53332690018385) (lf 9298167937122211463254) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 5903651739295679725588) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 136348368306276) (lf 8560289146082511536176) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 136353133035596) (lf 122609439662223) (lf 122609439662223)) (node (lf 7047258153) (lf 792714906532446228) (lf 7047258153) (lf 7047258153))) (node (node (lf 83418980732527781374738436) (lf 3391845) (lf 8191345242015231868948) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 981896874993221660) (lf 8191345279398627213400) (lf 34638441930791)) (node (lf 135804653084887) (lf 8265105215404137693238) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144045712428351662) (lf 1022431475763118118) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129505521685) (lf 139646903238684) (lf 8560280126788628873242) (lf 51129505521685)) (node (lf 12685090977) (lf 139649520484396) (lf 12685090977) (lf 12685090977)) (node (lf 51133398294557) (lf 9298167931624653324364) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121131113) (lf 8559928838321111941132) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1171591) (lf 3195157) (lf 8117540246923703418892) (lf 1171591)) (node (lf 8486322021408760414342) (lf 1035930177802911802) (lf 7674638259462424887334) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 123710025212121) (lf 9150621008329054142554) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 113811198713999) (lf 3162439) (lf 7969714097152671875092) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 1144052852877934716) (lf 7305793462074738245692) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 16643981396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811051) (lf 1022413882503069718) (lf 811051) (lf 811051))) (node (node (lf 14429642899) (lf 3539307) (lf 792716001950433302) (lf 14429642899)) (node (lf 1107986675685277846) (lf 123151745450012) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 1022424880169648188) (lf 811059) (lf 811059))) (node (node (lf 14966595727) (lf 95663149137925) (lf 7969786161343779700768) (lf 14966595727)) (node (lf 8338874188302428700867) (lf 8486421102795223040044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139103053766861) (lf 8265105228598277226574) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521802424) (lf 6936651388628737638412) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384583) (lf 3178785) (lf 6125039686479826386958) (lf 1384583)) (node (lf 12416524455) (lf 963883579015348302) (lf 828759092620623920) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 9298276001523035996206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 827491) (lf 9298276032309361573990) (lf 827491) (lf 827491))) (node (node (lf 9731956877) (lf 3490127) (lf 7674638249566820237332) (lf 9731956877)) (node (lf 97318524510351) (lf 1116988373152940060) (lf 936856480001851454) (lf 97318524510351)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 9224444023323630321834) (lf 1022435873004388378) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416393367) (lf 3187075) (lf 6789122479731647971354) (lf 12416393367)) (node (lf 1531963) (lf 123152013983772) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 1116994970223018042) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1728691) (lf 936856482887630916) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 13691314252) (lf 972865486348337184) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 9298276000423524368428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69825364451415) (lf 9298194954321929224270) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054703836) (lf 720652910354235404) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548899) (lf 8389599329) (lf 8117360102938608271372) (lf 548899)) (node (lf 10773096719422698307588) (lf 16644104312) (lf 8191345248612301635616) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 9371765740242601426990) (lf 5973286983) (lf 5973286983)) (node (lf 14967070927) (lf 139646433263700) (lf 14967070927) (lf 14967070927))) (node (node (lf 13624254603) (lf 3457327) (lf 8117459183229922230286) (lf 13624254603)) (node (lf 12550791339) (lf 981902375571374166) (lf 8560172052492199690288) (lf 12550791339)) (node (lf 44535523106831) (lf 123157785346106) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407143297191) (lf 1022407284896333838) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3391835) (lf 1044916484390240276) (lf 10403094675)) (node (lf 11879686289) (lf 1008906378532012060) (lf 8560289157077627813956) (lf 11879686289)) (node (lf 52232775721031) (lf 9150503894947532996662) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143888236565) (lf 1089564) (lf 999883785980330010) (lf 18143888236565)) (node (lf 12685107373) (lf 100067101294636) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 1117004865827668044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986667575) (lf 1022439175968505948) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 106501) (lf 3326217) (lf 990868890009976844) (lf 106501)) (node (lf 96218610196643) (lf 1035927978779656246) (lf 8191201135623248773156) (lf 96218610196643)) (node (lf 14564335817) (lf 8486430111093989425198) (lf 14564335817) (lf 14564335817)) (node (lf 53332689952801) (lf 1144031961552814166) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 774698310208405636) (lf 3506491) (lf 693635710636474388) (lf 774698310208405636)) (node (lf 97318390292621) (lf 139647037456484) (lf 936849882932035640) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 119860592590926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136355080093896) (lf 1022424877485293588) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10000416900) (lf 3539301) (lf 8559982887014198624278) (lf 10000416900)) (node (lf 34638307680279) (lf 1144026463994478620) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631495) (lf 9150566945342316298294) (lf 122609976631495) (lf 122609976631495)) (node (lf 860241) (lf 96763667529776) (lf 860241) (lf 860241))) (node (node (lf 33537050976269) (lf 918828887084204037) (lf 8560027928508030550048) (lf 33537050976269)) (node (lf 12617973936) (lf 9150404810258172526636) (lf 12617973936) (lf 12617973936)) (node (lf 53332555767885) (lf 9150621000632472748108) (lf 53332555767885) (lf 53332555767885)) (node (lf 8120901689) (lf 6493920523659648335884) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 139269) (lf 3162391) (lf 8560289126291302236172) (lf 139269)) (node (lf 2751782949) (lf 112159112200268) (lf 6936804525309719674918) (lf 2751782949)) (node (lf 14698504387) (lf 9298140893534214635566) (lf 14698504387) (lf 14698504387)) (node (lf 123710025179297) (lf 9372063002007264231514) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 6493992585651732906004) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 94563637493788) (lf 7674737350748855124028) (lf 8707709976289488437388)) (node (lf 123709085573265) (lf 123159664394326) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941731) (lf 1022431474689376278) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 3457393) (lf 6936804516513626652694) (lf 1677910037)) (node (lf 1515577) (lf 139646433132572) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 918836584202731578) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056437) (lf 1044959920737026108) (lf 2056437) (lf 2056437))) (node (node (lf 14966513807) (lf 1008901983103090734) (lf 6936804522011184791584) (lf 14966513807)) (node (lf 55531042086981) (lf 1116987273641623596) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553499295962) (lf 9298122896727891165262) (lf 138553499295962) (lf 138553499295962)) (node (lf 1024123) (lf 5903651734897633214476) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384581) (lf 3326241) (lf 7969714093854136991758) (lf 1384581)) (node (lf 15637749925) (lf 1135020364117164037) (lf 7231970450385677025328) (lf 15637749925)) (node (lf 121510062301381) (lf 112162400469046) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859779) (lf 124807724097604) (lf 1859779) (lf 1859779))) (node (node (lf 10805715085) (lf 3375445) (lf 8560081965106489327636) (lf 10805715085)) (node (lf 131403384938639) (lf 13690830876) (lf 972886377069330494) (lf 131403384938639)) (node (lf 14698569875) (lf 16643981412) (lf 14698569875) (lf 14698569875)) (node (lf 893005) (lf 1044959918455324698) (lf 893005) (lf 893005))) (node (node (lf 14563877013) (lf 3441021) (lf 7969714100451206758426) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 126450683117596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 9150548933142830039098) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131093) (lf 1044959921273897028) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319057) (lf 14362001413) (lf 7305793446681575456800) (lf 1319057)) (node (lf 118210990497987) (lf 102266258800686) (lf 118210990497987) (lf 118210990497987)) (node (lf 12913288357932669026390) (lf 9372081009808703979598) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2089087) (lf 8117288045344570212364) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 8117396131735627300876) (lf 1335429)) (node (lf 95119098552483) (lf 16912539772) (lf 7969741127546529169444) (lf 95119098552483)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 17114587351) (lf 1144050653250650196) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624369291) (lf 3309873) (lf 8560280120191559106574) (lf 13624369291)) (node (lf 1417261) (lf 1135024762163740677) (lf 8560181059691454447664) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 138550948364346) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9076870067985174806694) (lf 1044959917650018318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3539291) (lf 8191246162823429537812) (lf 12013723795)) (node (lf 3691405331) (lf 927843783054671900) (lf 8191327255104513048646) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 8043708257722201391158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735087) (lf 1022435873675477028) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944730714125) (lf 113258757996572) (lf 8117459189826991996954) (lf 15944730714125)) (node (lf 138551150198956) (lf 11543412780) (lf 138551150198956) (lf 138551150198956)) (node (lf 9224371956382669815962) (lf 9150548943038434689100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130743) (lf 6051171644292049518604) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1155205) (lf 3326221) (lf 8117450174931155845132) (lf 1155205)) (node (lf 127005338443943) (lf 1135007170716205110) (lf 1044925280483262500) (lf 127005338443943)) (node (lf 1663051) (lf 963865983540953134) (lf 1663051) (lf 1663051)) (node (lf 53332555800609) (lf 9298276023513268551766) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1171471) (lf 3309887) (lf 8191048004439824875540) (lf 1171471)) (node (lf 97318390243469) (lf 1144040758250029158) (lf 8191327247407931654200) (lf 97318390243469)) (node (lf 1712209) (lf 136353267253326) (lf 1712209) (lf 1712209)) (node (lf 1117020816129196200) (lf 1022438071625023508) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10256777027746147745798) (lf 3457383) (lf 7969714098252183502870) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 1008919572671741980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 9298167919530025418806) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577299093589848621104) (lf 1022435874480783408) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 85837127663781805736280076) (lf 1008900883457245228) (lf 7969741125347505913888) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 837764094328520748) (lf 1597507) (lf 1597507)) (node (lf 53332555702301) (lf 9372062994310682837068) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775456441) (lf 7231790286609372577804) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 204817) (lf 3293463) (lf 666610814337318926) (lf 204817)) (node (lf 3288670245) (lf 1035940073407561804) (lf 8117414160427787976742) (lf 3288670245)) (node (lf 51132727140421) (lf 9298167915131978907694) (lf 51132727140421) (lf 51132727140421)) (node (lf 123709890896033) (lf 9298194964217533874272) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473615) (lf 3391821) (lf 747678906165018644) (lf 3288473615)) (node (lf 34637904994319) (lf 11677319196) (lf 8117504244514963456060) (lf 34637904994319)) (node (lf 941365585509941392) (lf 139652339056726) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1958115) (lf 1044959918186889238) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 3424627) (lf 8117414151631694954518) (lf 2214797333)) (node (lf 1405189058262794264) (lf 1117010363385823260) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048137830297449857048) (lf 7896134307331279798330) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056439) (lf 118753900298302) (lf 2056439) (lf 2056439))) (node (node (lf 122056529363086) (lf 1144009971790233646) (lf 7231970441589584003104) (lf 122056529363086)) (node (lf 918844288368394372) (lf 9150548925446248644652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1826911) (lf 9150566958536455831630) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 693631312589963276) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646737) (lf 3162407) (lf 8117315068041846112270) (lf 1646737)) (node (lf 1400875) (lf 119852807913477) (lf 8117414165925346115632) (lf 1400875)) (node (lf 130306155323533) (lf 119858981978166) (lf 130306155323533) (lf 130306155323533)) (node (lf 107598678076773038304280612) (lf 1022418279878557708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14027071633) (lf 3359063) (lf 846758097967349780) (lf 14027071633)) (node (lf 1071953480082866318) (lf 14630469660) (lf 990906273405468734) (lf 1071953480082866318)) (node (lf 51133264076821) (lf 138553901154406) (lf 51133264076821) (lf 51133264076821)) (node (lf 7315693613) (lf 1022420480244023328) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 8117315074638915878938) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 1135033558256893980) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278171) (lf 9298140900131284402234) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980582645) (lf 1022438074980466758) (lf 16980582645) (lf 16980582645))) (node (node (lf 1335331) (lf 14630838362) (lf 7674737335355692335136) (lf 1335331)) (node (lf 118211393151171) (lf 117659421818926) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025195727) (lf 1117010363385823316) (lf 123710025195727) (lf 123710025195727)) (node (lf 1148555360443678942) (lf 6936714439023520940044) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 8523849849) (lf 8117315066942334484492) (lf 90119)) (node (lf 11476983971) (lf 1089636) (lf 7969930276531855818784) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 136351119769646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202833862863) (lf 1117012562409111636) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1138699) (lf 3391789) (lf 7674638246268285353998) (lf 1138699)) (node (lf 3959808043) (lf 126452763508820) (lf 936845484885524528) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 138550679928886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108203214782563847118798918) (lf 1022425976460066828) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3178841) (lf 8117414150532183326740) (lf 1812111379)) (node (lf 3288719401) (lf 16912449564) (lf 7674737355146901635140) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 8264979114614571089974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980484269) (lf 1022435873407041568) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426299748362) (lf 3506559) (lf 8191147086930162090010) (lf 10404369013426299748362)) (node (lf 9224218816401005428890) (lf 95669054717996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 9372062984415078187066) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147479) (lf 1022438075651555408) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204363) (lf 3547567) (lf 7969840193544191967244) (lf 1204363)) (node (lf 1368103) (lf 927841587722567734) (lf 8117360116132747804708) (lf 1368103)) (node (lf 13490512069) (lf 918829988206706734) (lf 13490512069) (lf 13490512069)) (node (lf 53332690051153) (lf 9371927891819419615318) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 42334217805837) (lf 3227961) (lf 7969669061156398088212) (lf 42334217805837)) (node (lf 33538393350157) (lf 1135030259721961477) (lf 8560262124484747264048) (lf 33538393350157)) (node (lf 131405666967751) (lf 119860458373196) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121032807) (lf 1022407285298987028) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3342687) (lf 8560226080294565445652) (lf 1220629)) (node (lf 12550824083) (lf 1144016568389681180) (lf 8191345275000580702288) (lf 12550824083)) (node (lf 122610110882003) (lf 963870381587464246) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718415) (lf 124805710331942) (lf 17114718415) (lf 17114718415))) (node (node (lf 51131384569883) (lf 126452897726492) (lf 8560226083593100328986) (lf 51131384569883)) (node (lf 1432213954964701238) (lf 126455380754476) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332555816989) (lf 9371927886321861476428) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577781943) (lf 7674485122781442850828) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 188423) (lf 3293455) (lf 8117504218126684389388) (lf 188423)) (node (lf 127005875364007) (lf 102263641767994) (lf 6789194543922755797030) (lf 127005875364007)) (node (lf 13893214411) (lf 1144009971320127534) (lf 13893214411) (lf 13893214411)) (node (lf 53332287299617) (lf 9298167939321234718810) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9961593105863934074886) (lf 3195205) (lf 6936696429023057936404) (lf 9961593105863934074886)) (node (lf 130304812884133) (lf 1144050653250650119) (lf 990895278289043516) (lf 130304812884133)) (node (lf 5436465169) (lf 15033172052) (lf 5436465169) (lf 5436465169)) (node (lf 909387) (lf 1022401787874983958) (lf 909387) (lf 909387))) (node (node (lf 14429659287) (lf 3441003) (lf 6936723451720333836310) (lf 14429659287)) (node (lf 100617327796375) (lf 1144027563506122780) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 9150620988537844842550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 1022435875017654328) (lf 974931) (lf 974931))) (node (node (lf 14966595739) (lf 11678031918) (lf 7231916398394055458848) (lf 14966595739)) (node (lf 14161584323) (lf 7896125292435443646508) (lf 14161584323) (lf 14161584323)) (node (lf 68725718491165) (lf 1135020364117213262) (lf 68725718491165) (lf 68725718491165)) (node (lf 136904835801273) (lf 8191020978444014092300) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869320014184452) (lf 3440925) (lf 8117243010447808053262) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 113255335444485) (lf 7969885243834116915238) (lf 7046897705)) (node (lf 100344237589254090412032012) (lf 9150620984139798331438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1013431976446263456) (lf 1135043453861691492) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288604689) (lf 3408207) (lf 792714902438805524) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 981880382318559260) (lf 8191345264005464424508) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 138553095848026) (lf 5839167571) (lf 5839167571)) (node (lf 1859755) (lf 1022424877887946778) (lf 1859755) (lf 1859755))) (node (node (lf 5973155865) (lf 3408249) (lf 8560226081394077073430) (lf 5973155865)) (node (lf 16711622825) (lf 1117012562409111580) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 963872580610719802) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056403) (lf 127558583386174) (lf 2056403) (lf 2056403))) (node (node (lf 10625756950164750401552) (lf 12483338298) (lf 8560136014899087638560) (lf 10625756950164750401552)) (node (lf 56629748359235) (lf 1144008871808630828) (lf 56629748359235) (lf 56629748359235)) (node (lf 69825498701911) (lf 9371954909019137376334) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 6493974566855176880140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548875) (lf 8523817057) (lf 7305703363693911605260) (lf 548875)) (node (lf 1351717) (lf 16643981317) (lf 8117540257918819696672) (lf 1351717)) (node (lf 1646665) (lf 8264961095818015064110) (lf 1646665) (lf 1646665)) (node (lf 140202699612375) (lf 1144037459110920276) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9597722763) (lf 3522861) (lf 8117414147233648443406) (lf 9597722763)) (node (lf 12550774955) (lf 139646433132549) (lf 7305793455477668479024) (lf 12550774955)) (node (lf 1695823) (lf 12482936890) (lf 1695823) (lf 1695823)) (node (lf 131407277777063) (lf 1022439170599796748) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3422740499) (lf 3293529) (lf 936830091722735636) (lf 3422740499)) (node (lf 11879702697) (lf 100061195714588) (lf 8560262135479863541828) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 918834385179476022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040495) (lf 1044959918857977888) (lf 1040495) (lf 1040495))) (node (node (lf 14698111115) (lf 100064618266629) (lf 7674692296060883664922) (lf 14698111115)) (node (lf 68723570860077) (lf 783720898799976492) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439131) (lf 8486430127586663841868) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800631) (lf 1022438076188426328) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597587) (lf 3227913) (lf 882782497342472204) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 963870384741597238) (lf 846766894060372004) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 927837186387722286) (lf 14027399365) (lf 14027399365)) (node (lf 6510338137) (lf 9371954913417183887446) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 6493947549655459119124) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 138546787418117) (lf 846777889176649784) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 138552156323916) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500738633) (lf 1130500273425743892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981046451145187332) (lf 3424613) (lf 8560280123490093989908) (lf 10182981046451145187332)) (node (lf 34638441930775) (lf 1008918473160097820) (lf 8560280160873489334360) (lf 34638441930775)) (node (lf 122610110881943) (lf 9150548930943806783542) (lf 122610110881943) (lf 122610110881943)) (node (lf 7449944145) (lf 1044959919260631078) (lf 7449944145) (lf 7449944145))) (node (node (lf 33537319477261) (lf 11543085061) (lf 6125057710773940551712) (lf 33537319477261)) (node (lf 12685025441) (lf 6863008545114027376684) (lf 12685025441) (lf 12685025441)) (node (lf 68725718605901) (lf 9371954907919625748556) (lf 68725718605901) (lf 68725718605901)) (node (lf 8121131097) (lf 5682263784414951669772) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1237127) (lf 3227925) (lf 8560262104693537964044) (lf 1237127)) (node (lf 8486322024707362447494) (lf 1116994971095728186) (lf 7969786164642314584102) (lf 8486322024707362447494)) (node (lf 13893198019) (lf 9371909855430677545006) (lf 13893198019) (lf 13893198019)) (node (lf 123710025212113) (lf 9298194960918998990938) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11745222795) (lf 3211591) (lf 8117288049742616723476) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 11543085084) (lf 7674728343549600366652) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 16912449620) (lf 123709085573325) (lf 123709085573325)) (node (lf 614443) (lf 1022418280549646358) (lf 614443) (lf 614443))) (node (node (lf 118209782145171) (lf 3285391) (lf 7674638250666331865110) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 126450682986524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9372062982216054931510) (lf 53332287348821) (lf 53332287348821)) (node (lf 679987) (lf 1022425979681292348) (lf 679987) (lf 679987))) (node (node (lf 10403111055) (lf 963865983540641797) (lf 8117360113933724549152) (lf 10403111055)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 139103322218701) (lf 963883576666538062) (lf 139103322218701) (lf 139103322218701)) (node (lf 9187586568371679461560) (lf 675616914080448524) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646727) (lf 3211553) (lf 6493974567954688507918) (lf 1646727)) (node (lf 15637749927) (lf 981897977390645326) (lf 7674674293757002055728) (lf 15637749927)) (node (lf 121510062301387) (lf 9372062977818008420398) (lf 121510062301387) (lf 121510062301387)) (node (lf 843875) (lf 9372063008604333998182) (lf 843875) (lf 843875))) (node (node (lf 10805715087) (lf 3178833) (lf 7969786154746709934100) (lf 10805715087)) (node (lf 97318524477583) (lf 1144009971319816220) (lf 972885277557686334) (lf 97318524477583)) (node (lf 14430134467) (lf 136354475212896) (lf 14430134467) (lf 14430134467)) (node (lf 1941613) (lf 1022438072027676698) (lf 1941613) (lf 1941613))) (node (node (lf 14563877015) (lf 3219847) (lf 6936696432321592819738) (lf 14563877015)) (node (lf 34638710399003) (lf 1035951066443415580) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1144016568389894202) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 1022435875822960708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164750401552) (lf 688133) (lf 990879885126254624) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825364451407) (lf 9371981930616901648462) (lf 69825364451407) (lf 69825364451407)) (node (lf 1139548161054703804) (lf 7231844329804901122060) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024097) (lf 8191147079233580695564) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 16912449541) (lf 8560280130087163756576) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 8264979110216524578862) (lf 7047028807) (lf 7047028807)) (node (lf 17114587355) (lf 1117019159478976596) (lf 17114587355) (lf 17114587355))) (node (node (lf 10403045515) (lf 3522863) (lf 8560181040999756775438) (lf 10403045515)) (node (lf 11745452171) (lf 1008923970718318597) (lf 7674737344151785357360) (lf 11745452171)) (node (lf 52232238784527) (lf 12483067962) (lf 52232238784527) (lf 52232238784527)) (node (lf 9076870068535266394310) (lf 1022408384407977998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013707411) (lf 3440987) (lf 8117450179329202356244) (lf 12013707411)) (node (lf 797232803100295312) (lf 1035927976698888220) (lf 8117504250012521594950) (lf 797232803100295312)) (node (lf 52232775720983) (lf 9298077847537477845046) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449927759) (lf 1022424878559035428) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143888236557) (lf 229383) (lf 8117450182627737239578) (lf 18143888236557)) (node (lf 16980091067) (lf 102266124582956) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 1135019264605585484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114800375) (lf 1044959922884509788) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 172037) (lf 3195149) (lf 999876089398935564) (lf 172037)) (node (lf 100616656707747) (lf 1116992771199516677) (lf 936838887815757860) (lf 100616656707747)) (node (lf 15638077641) (lf 9150512897748741242926) (lf 15638077641) (lf 15638077641)) (node (lf 6510338081) (lf 9150621006130030886998) (lf 6510338081) (lf 6510338081))) (node (node (lf 918813498284261508) (lf 3522875) (lf 7674539170375017906196) (lf 918813498284261508)) (node (lf 103915460059301) (lf 1117019160351539302) (lf 990893079265787960) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136355080093864) (lf 1022425976996937748) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10201768068) (lf 3359079) (lf 6493974572352735019030) (lf 10201768068)) (node (lf 34638307581975) (lf 113255335444508) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 9298140897932261146678) (lf 122609976631447) (lf 122609976631447)) (node (lf 860209) (lf 1022424879364341808) (lf 860209) (lf 860209))) (node (node (lf 51129237020685) (lf 94563637493765) (lf 6494001599448057430048) (lf 51129237020685)) (node (lf 12617973920) (lf 9297978762848117375020) (lf 12617973920) (lf 12617973920)) (node (lf 68725987057749) (lf 9298194953222417596492) (lf 68725987057749) (lf 68725987057749)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204805) (lf 3211543) (lf 5903624714399380570126) (lf 204805)) (node (lf 3288670247) (lf 963882479369502796) (lf 7674674288259443916838) (lf 3288670247)) (node (lf 14698504331) (lf 9371927869829187059758) (lf 14698504331) (lf 14698504331)) (node (lf 123710025113761) (lf 9372081016405773746266) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3342663) (lf 7231862348601457147924) (lf 1187857)) (node (lf 1433647) (lf 981879282806915100) (lf 8117459208518689669180) (lf 1433647)) (node (lf 123709085556937) (lf 14362116182) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 1022435872735952918) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 3482023) (lf 7674674279463350894614) (lf 2214797335)) (node (lf 1405154423445192728) (lf 981902372551442460) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103971162662587912732344344) (lf 8265060181606887161914) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007267) (lf 124807723647038) (lf 2007267) (lf 2007267))) (node (node (lf 87971266216078) (lf 1116988373152940037) (lf 8117396142730743578656) (lf 87971266216078)) (node (lf 97926090784102505085681668) (lf 1135001672419541036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135030266232520908) (lf 9371909873022863589454) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1040507) (lf 6493947545257412608012) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646725) (lf 3195173) (lf 8117288046444081840142) (lf 1646725)) (node (lf 12416589993) (lf 1135020364855738446) (lf 7305757426680649449520) (lf 12416589993)) (node (lf 114912724033677) (lf 113261912113206) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859747) (lf 1022398488668962828) (lf 1859747) (lf 1859747))) (node (node (lf 11879456909) (lf 3424597) (lf 6936804515414115024916) (lf 11879456909)) (node (lf 792729753094504590) (lf 13825064988) (lf 990900775847247934) (lf 792729753094504590)) (node (lf 48933972369429) (lf 16912449636) (lf 48933972369429) (lf 48933972369429)) (node (lf 892973) (lf 1022413883174158368) (lf 892973) (lf 892973))) (node (node (lf 12416458905) (lf 3473789) (lf 8117288053041151606810) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 136347495727132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454455960) (lf 9298122885732774887482) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566565) (lf 1044942873944719428) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813457) (lf 14362386518) (lf 7674728328156437577760) (lf 15100813457)) (node (lf 118211393167559) (lf 112161863598126) (lf 118211393167559) (lf 118211393167559)) (node (lf 12913288357932669026382) (lf 1008923970718318676) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 8523800639) (lf 8191075021639542636556) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 846753699920838668) (lf 1597573)) (node (lf 774711505958748292) (lf 17046683653) (lf 8560036937906308562980) (lf 774711505958748292)) (node (lf 5973352521) (lf 7600977388355065577518) (lf 5973352521) (lf 5973352521)) (node (lf 17114587343) (lf 1144052852273938516) (lf 17114587343) (lf 17114587343))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 5903633724897170210836) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 1035947769988956250) (lf 8117504237917893689392) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 139650460008506) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1908841) (lf 1022399588717477908) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3162463) (lf 8560181044298291658772) (lf 14161207443)) (node (lf 12550856883) (lf 102260219002908) (lf 8191345269503022563398) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 8265069186607118663734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537051025429) (lf 5637373957) (lf 8191246166121964421146) (lf 33537051025429)) (node (lf 34638576148527) (lf 117659287601196) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 9371909871923351961676) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 6124958620587021942796) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1220741) (lf 3162383) (lf 8560172032700990390284) (lf 1220741)) (node (lf 127005875314855) (lf 1144014369970962486) (lf 7674728330355460833316) (lf 127005875314855)) (node (lf 5302231115) (lf 981880382318870574) (lf 5302231115) (lf 5302231115)) (node (lf 6510321745) (lf 9372062999808240975958) (lf 6510321745) (lf 6510321745))) (node (node (lf 43433863553039) (lf 3350935) (lf 8559982885914686996500) (lf 43433863553039)) (node (lf 103915728511117) (lf 1135043453861691397) (lf 8560262128882793775160) (lf 103915728511117)) (node (lf 53331750412365) (lf 138552290541646) (lf 53331750412365) (lf 53331750412365)) (node (lf 136355079848104) (lf 1130524462681915412) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 84023517546404981246148614) (lf 3506535) (lf 8117288050842128351254) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 113256409186332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 9371954895824997842998) (lf 135804116066455) (lf 135804116066455)) (node (lf 958563) (lf 1044959919931719728) (lf 958563) (lf 958563))) (node (node (lf 85837127663780156267462668) (lf 1135001672419213317) (lf 8117315077937450762272) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 8264979109117012951084) (lf 4765294659) (lf 4765294659)) (node (lf 68725987057693) (lf 9372081008709192351820) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335889) (lf 3326231) (lf 7969660050658608447502) (lf 335889)) (node (lf 3825541157) (lf 1117004866700378188) (lf 936839987327385638) (lf 3825541157)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 123709622460577) (lf 9371981940512506298464) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5435957263) (lf 3440973) (lf 7969741118750436147220) (lf 5435957263)) (node (lf 25841409253391) (lf 918829986595848220) (lf 8191291220809935880252) (lf 25841409253391)) (node (lf 1008921229322190992) (lf 123159932829786) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056431) (lf 1130531059885998102) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 3473779) (lf 936831191234363414) (lf 3825410069)) (node (lf 12416639145) (lf 1144031961552699420) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509769) (lf 8043708259921224646714) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023651) (lf 120952923586622) (lf 2023651) (lf 2023651))) (node (node (lf 122056529330318) (lf 1144009971924451374) (lf 7674692299359418548256) (lf 122056529330318)) (node (lf 109964384813188) (lf 9371909854331165917228) (lf 109964384813188) (lf 109964384813188)) (node (lf 53332690034775) (lf 9298140911126400680014) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 7969687071156861091852) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384601) (lf 3211559) (lf 6936768483318561112078) (lf 1384601)) (node (lf 3154485291) (lf 119855693643860) (lf 8191201142220318539824) (lf 3154485291)) (node (lf 121509793800333) (lf 123157516910646) (lf 121509793800333) (lf 121509793800333)) (node (lf 107598382910851810972958756) (lf 846753702403866636) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 14027202705) (lf 3408215) (lf 7231970434992514236436) (lf 14027202705)) (node (lf 1071953480082833550) (lf 15033171996) (lf 1044949469739221054) (lf 1071953480082833550)) (node (lf 48933972254741) (lf 139653412798566) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389501005) (lf 1130506871300915232) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3383707) (lf 6936768489915630878746) (lf 1269787)) (node (lf 103916399583387) (lf 1144040757645852700) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 9371927876426256826426) (lf 52232909840411) (lf 52232909840411)) (node (lf 16913465589) (lf 1022439174492110918) (lf 16913465589) (lf 16913465589))) (node (node (lf 2617548835) (lf 15033171973) (lf 7969885240535582031904) (lf 2617548835)) (node (lf 127007486173379) (lf 119858445107246) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202833862875) (lf 1135024762163740756) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204511772910) (lf 7674584201973245181964) (lf 140204511772910) (lf 140204511772910)))))))
set_option maxRecDepth 524288 in
private def p33505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c18d837a829305243c0878b0f22340c66c860f09f71b7c40041498292340434186df142a20246818729049e1e8c40b8cef0bfe200227cc2cd17510f3e4048d02829319bc05f870b044e0524959434789da1ea430881510a950bc637186df05e1052649b882902923332178c3a3193606441c4416799de33642e584ed0b2905260a48cf5125619bc36f86d30ef61a84378867b07aa32b42e687ec829324ac33780290dc21b7c3698a110ee233d435086f10cf60f3c1ea8cad0b9a122c24180f90fe60e6c05a40bf8e161b7c36e8227142a28449e280bf0e4a1ca467d8d030cde1e2c9a08cd927860bc41a3814927963394276876f0ee2202468086b519ea33349e086a10de24f54344881f02ce24b433d83d509f613e465685cd225d4d0605f872519f61ca4681878b0cde1cac65e870b044e0fac34688091022340467793df19ca13ac0b3c0bf0e5632f43948d0302ce1f5c4048d01102233bc9ef8ce5088624e440f89150dbe1b4c9a085810736167c3f953df8dc21b7c36985cb0fda1d64300859485e302fc3948d0305e24f2c67285fb27b7204467753cba7964f662748ccca797089c05f872519f61ca468181670e5632f422187d727aa207c48a858127962c129a0c0bf0e5632f422181670e52340c3eb872519f619bc38586e30dbe089c50a8ba90dee4f5440f8915128a1624368817f0506326c9a08388a7ab1e2c337870b12724aca9e5c5ad19994be62c084691427244c34ac97f11b5148e404839b1a010bc60b380bf0e4a33ec3948d030f1619bc3958cbd05e21c2c113852319ca110c34a84e50eb2333450992b38d123d963508cf494271f5c36f86d31272207c48a8581267e167c3f68d008d2b1e2c337854b0a8a0f94215868d0d7a24ec41088e9093a1a3e39d87352559148e37086df09da165440488111a02172c6774167817e1ca4681872b197a0bd450a93c50dc21b7c2ee85ef0bd217c46728cef19b213b42ca93c302a2151432d81de817f28549e2824b0d2a1e9c3918721197a340c05f81670bba17bc2f88ce519b213b42a541678e42340c3d38695180e059c66c8a1514222044677860503f2152c0ef81db09e213bc04b803286831b8c36f828704fe326c5d4831f072a0e020b3c7211a061e343eb86950d1e1c2c113816706320d0418f8c9b050e0e8c3fd8981130a207c41188af112a0dcc171838b06060ed20b3c7211a061e343eb8723197a1c2c9e987fb1302261440f8823122a251444a93d919360a1c9e582e327ba059c36887371ec9059e24c873725f102fe3908d030fae1c8c65e86950d1e301c195870b044e284c507813906860d1c0a88cd90f1a17c49ea80bf27a61fec4c08983130a207c4108823115e24544a28901112a4f6464d828705c60c0c18393db27ba1b4424c92f92566148c2118167277d4f763788cf4a7b71d347b1837303960e2c1d953d98e4632f43908d030be21f5c37186df071206440bf8ce509d6110c2c453d38dc61b7c1d193d2a7af244c4bf8970a7ab1c2c37186df27964f4e64d8381072e4f464048d00a79f255c44a53cd860a0e545d453cb8fae0a1c1d182eb0ff64f2644a895713094f1e07780f107754f16124872504994f0e02887a90d2609329e0c11302654e5602882490e4a4e529dfc35b00ce22a4418c94f10614ef61e18406a7770104134820104414ee601e82bf01694ede0ae8107025607a49dac84d276725bc43753b189da165a9d7c0e103c9045e08c81170edd04de01f8136a66f1e9c99b53ad8ec61db42a051ff8a4e14b43b751fda3fa47fc2099206a3fb105420f91fca75709ac13482cca3eb47d4902841123f547d620b841d23e94ea63f1828f0dd94e9e39184470dd946be12b825d235d4e9612b826523814e8e028826d01094e861318356826304540b981308a7714ec29a876ea73f014c2168084a41b1cdc39d920ca73b0b149cb539b822a04c29ccd397016e1c241665397807a02d243bc96f10ed001e0288006a72b09a402882010499001e126801d0109000600780070002019c1f6882b119b25b446653938fbe1e5c9c7539189ae02129c7c7290ffd4e361bc874f0b0d4e2e14782d3059a0e1c04880f7016d4e261b3836901094e1e1b183b6a70b10dc04246c18d821f9c4b88829115a25641b986cd0ea11b0636086c527071d441b9938192ba25a4458537f822604d29a8c7e10bfa4d429bec5c307aa1dec053866d0d0224bc410937b9112237c15886cf08d54de603c856ea6ef238c368882512954dd6273854f0a394dce39584baa6e3062c0c78032a6df25fc456536d83e205140ef536b83ea040226fc81f1301136e26d807d09bd4da63b6859ca6cf0a6414d9339a67216729b2c3fd00654d8e3f1828f072a0e12158c70305614d369a68376a6c31f8c1cb87ef0db60e029afc91309d20f5441488f50a094d7633683d50ef611ac34080a1041e0b4a9adc85912ca210a9acc7a90edd4d5e38287f2a6ab10c43e453538fc213b4306935188a216529a7c7e109da1834228859ca69b26049a5c973115d0ac605382b0a69320fc4b688eea68f25cc4a253458fbe200a9a1c31b06f14d0618f832504994cfe3ec84e90b56160299ec3c3084e0f7a99dc97f12f94ce627984f500654cde3398725048e1a7299ac3c908194cce3d188048d6f179421f83eb09391ad635a80830d6d) (ReplayFast.packedGroup 6 0xe943fd8983130a208441188a1112a0a5460393d31a064fac64283a50f1e1c74147827d279a1f8c1c183192592465450893ed03ea02d458281a3206d4fb60ed81dd027202f419e82e706aa0c0c1d953eb8fc60c7c1c153e9a7a6340c2b88ceea7a71b8c9e94571872e202c680456d8ada02042b853e78fc620129f2c3970ba94d9e3f18a15142206442ce876d26ce4f8e3f18388a79b4f349eac4fb1a054f369e686e327a94f369e684fb1a064f562ee93d38fc6200a9e6d3cd19b213ec68185dd0fc61b843938cbd0bd633940c89369a6d20e229e6c4fb1a0617743f193c98f4220029dbc7e310014eae3f18191112115263d4815106a5150e2a487610a854ea60ca93b6a6af114c22780328d1b19bc346534d8f421ff2975d037036a4b22959c6730cee092a942c82912861b427b2c6050ccd3d063ad8380904b209448d495192e62452470c455006522be22684490065137e26f8914912f1a8434448938cea19dc019489189da18442ce482792ae238234ac5cf26ad1a2e37b84c1087e029c23444fb8e1e1f5c3f18809102234046778cf5072e1bc427d8381070a1d6c0bf87f10fde167c2e585cf0e0e33946568b05199a2ea4053844109d20f542c38a1308d513ee33687e304fa1b6c14787f31752167c2e585cf19ca32b45828ccd014e11041ea86d108d61a544a144f98e124ea224cc4e90b521602248c209063e094211ac29505f9059e3d48151069902fe05f8d0302ce4f4205fc1671a0202fc134826d04d6020c03d870b0dc61b7c3698227142a1c9c3948721197a301c67d86f30cde08d46428251005200c410480d5080e0d042488c9b0de61c8467d8729180e1c9c65e87d50e161b8c36f849889231e4c3ea828706360bac1b9838b071e13e2175c66f115e22cc40f8823112224e44a482eb09221a3224cc381072a4f345d49081250a09fc24c849b269a4a2a1a0c7d5073e326c1c0838907160e540bf819117522c14672827f088616cc3688943129220a4411897112321f9c3a08586846b1ca460383410de61c8467d8727197a1f54385868b1eca19bc11a84fa8d171e8c3908cfb0cde1bcc3938cbd0faa1c2c36f873709f624e440f89450da2110c6728617100113ee3d1866f0d121a2c3c883e519b2054430e834d0eda152a248c4990da108de413889682cf02fc37186d3275602fc0b382371a061e2c3c78cfb047e321211bc1670f021c8467d879119b21b7c30e880082cf02fc1378cf50dfa19b4135870b044e059c68187270e521c8465e8c0719f609fc1828f651e821a2411ac937127224ec414881f104225444a288930e7a1b4424882e482cf08d467a866d0e16089c50a823702ce32f4391872b19f609446038f6509f61a2464d893b12d20e8c44993d482cf177437086df0bde17c42f4816719c908de3eb80bf0e16089c11b8c850476301c13f84fb19360e8c18293c889f70c7c27d4237817e09a4137826d04d61b8c36f8237074a0e846038c9b047a0e5c1c28cfb07663d940e392eb255a0a8c92242378fae02fc67a866d0e16089c3fd8983130a2084411893b112a4f54603823d256633ea11ac209017e08d46038237190a4f4c11c8cfb0f2633d4336870b044e3d949ea93e18d124f7e44993dd92d224ea9e9c39f27a54f5605f870b0dc61b4c113814927572ea41cd93aa85e30a1c171414984fe0c1417140bf8e16089c05f8209029233943ec82f1180e090c3958729048233ec65e8d03190a19bc3c585ef101234047b28689127620844c187fb07424f4e64d84fb8dc61b7c1cb838085e305246728227142a0b5c1788d030e42093c9e984faa69b19bc9a69347a68e1b429e9c72119f619bc3938cbd08861f643858341269a207c4a293dd0da14d3633789390c3a33643c8869387d61a3227dc2f11a060b5c50a8721049e1e8c27d44af927a255c48142f185ae052467280bf0412285450882f10bba17bc2f685e3197a33646778723049e05443d481f903be0d3425780cb06c215242af808485e302fc9ea82d7029233943ec820904021c2c1138a1505e232f4391824f27be0e2c9a686cf27a64f249e68692a7a702fc10493d2a7bf4f7c38583412786326c1d193c8a7bf1b8c3698303060a13e29eac78b0f1e33ec1228c84a69b0e2c0a48ce50e164d34349c69319354d360a48ce50fb202fc3858227269a2ea413f93d519f6091464293cd074a4f229eac70b029233949a68ba9017e0824337827f27a94f263fd93c905c54f563ec870b0dc61b7c1cb83891a022c140bf85b30e0216149e5c6d11232255c4a446938d262c129e1c6e30dbe0e029a6cb0507161a4c1ca8c9a8d271f6414383a30306148e9a687fa85e3123c3fa82d7029233943ec80bf0412080438586e30da6089c3968245190a0e943c787fb130a208c44a82f105c60c0c1828ba90a460b32178c27f17520a1c64d86e30dbe202468083990701052605f8209044e052467d86930e4a1c8c3908245180e32f468182f1278318049ed8d0292fb0c6c1b942f18dc21b7c36e82f10be217a466c8cef09da1dbc2ca85cb0efd0bc6642878f0fae0bc438586e30dc21b7c3fd897d13022614414881f104625c4457895b112a4f042728ccd19ea1dec33686f10ea20c6c64d81910b320e1c2cf838b279a1f9c1718d0104fe0e645d453c1990a1b8436f859d02fe4d040c88c9aa683)) (q (ReplayFast.packedGroup 6 0x40e40d491f2a87350dc7f5819d22dd50de0ca81a91fb5505e27f9416a86b0ca43b754338fb60a1c1cf8372a7c34f3c4595381a7021d42174c7190f2608b49f082e8a8630954797542f86c60d2aa16c363077550ae3cd85610f9150a61b1879d0f9524ee49d896911d124c64ab8930a84f182433347158e2a1a1a417c965105e019aa12c87303d92ad60338ab50429508e0b68084a84314ac29881dea83f0594324841b27f307b49fc855aa83b241c42ac96d10a9506e2b5808492b725cc4ad8750a833079c9fbd3f710b1505e2ae812d12132424426c96f1099242e4858965282b21c40f6455d88361572a09c87103dd503e2d2940ea823227449288469b43380c2e08da0a81f16bc2d58d9293ab277c40589d4a81b041409e540ba816177c2f085e31bad502ea058de70bd638baa05c5ed0bde3732a04cdd90be23882a03c5e70bd2372aa02d405280e36b42d48e0ca80f16842d18d96a80b391c6d285b51c114ece0f28837a76620daa01c78b0f263542a00c31b190d4ffe4b488a092bb25a44ae8750a7fb259448553fb90da20fe4b6883ea7f3242c9fbc96510e123b69fb88ed1c494fde2f685f11bbd4fd649e88b2a7e70e7c6a844af8f2214742578686a7e325bc41b40fb82f203ec04253ef87420e8c60953d5886a1f229e6c0fd01094e3e41b896f10ad321647a8508956b21dc4164ab3a696227a4a4c04d0601250e5598ab50109246e0798084922705ec04249018f1a17b42758583123624a445a898706ee1b243fd48ed8bde375245bc7df271d22ae45b88c112391ff63ef879f0e421ffa05ac7fd193602d467293ef1a024f3467793d51609225e48987fe89f725a448040b58ffa326c27d8d030c2e02d2401c71109821b44401849c905324a447647fda7de34043838ba9050633d43368705195a1f6c37786d90dae1b4c41488ab1a061ff49a687810f3e1e8c66c8cfb190a1c34350894319ca1104368894712d224ec44b93690d0e08b465e83e5180e034c25d4943a7de340467a88ab1a061b5c36988290ffa1e7c67d86a10d6a4d3466c87610e0e2ea436c8595199a1fac2e58b0519de15b41c6854f25c922ae41493ef1a021c1c5d482830e0a32b467a87db0db21b5c508881119de250c2208ce5122a172c455838b0b2a16644bf8ccd160a13cc0bf88ad07aa170c1f083770ff24c424a1d3ef1a021c3c3838ba9050633d43368705195a1f6c37786d1128625244bf8957116624644558ce527e20e3458253f1a71a2c129e0c0ff01094e363ed81830b624e32455c88512564fbc680881119de20a43838ba9050633d43368705195a1bbc36c86d7122a0e2c58280a7199a0abc3bd83d50e6e19ea414c82919ca4f04414861719c920a69f78d010e0a32b44558828a7a7230445b4829a7de34043828cad088217743838ba9050633d433687db0dde4f4c681870f10221b44677894912ae24642c084eb10514f4e9f78d010e0a32b422085dd0e0e2ea41418cf50cda1f6c37793f10da225244ab891927a616029f8c6d70e1a1c4c67d8c070f3e4e3a49ec95712794fbe4048d030da6205c67793ed8c164d129f5c39d077125f63ed83a112f94fa6336892b11b61a04154846ca7b313ac2ef8580a79b13ec68180b50c0633642758607197a110c3ec93cd0dde1c143838cad1752130458285b1014e4be29aec7e326b94f562d387d909f6340c05a93cd0dde1c143838cad1752110426580a725f24f4e275861d19b11a4e3378692a7931b943b4859aa6d30fac343536783a60c029aec3810eb61fba999c0a707aa11aa1c4c7e3063e0e22931d111035647ba4a2c4330109238643988319062019a453c965114d22ae2d88b049053181466c4803928a25cc47343cf924a22aa1a0c4eb0a3d02fe4148884816b1f8c05f8c85016a340c3d18800816b02d49e840bf817e02d46809333072a2ea438087e30682301c4708729079d0d0638983a51a064d1440086e30e421c9c3b18cfb197a19bc1a040bf816a34049e687e31012340c4018801017e1ca439087a324c6301c67d822d19094cce05a8d010fc62024681880310021b8c489c7630701238640183ce903f1f8c0bf8384816b238467280b5279a46542cf85cf103e2c146568ccd1226110441488db12560e5c67a86fb07aa11ac0538ba9051e1c1c9ae5195872e28527a0c9490da128563f187f30fe21b6c7a048e18322238248ac5cb0fe21d642ca48e18fc6238414d845726d123865088a15112a1f8c1c487e30dd60a6499c48958fc61db4192832711c21672411c31f02cd207e3ec85cf195a333422084988baf1f8c14a83848ae3034c25b427d92fe244a05ac0b50dd61b8467787e31006340c2b88cef016a1b843f188031a061b6450a8a11032206244058d01072e1fcc37586d90fc60e043ad83250fde22bc2eb40b599de02d414d818d103d02d667780b504fa207e40f8d030fc615c62b8838490430e941169262903f1f8c1c48763100109f6677936719ca1f8c0bf8b0527b6340c40185a70fb24f343f1870b0e4e1c8465e8cfb088613142c28915103e239c24e83eb2792336205accef26ce33943718295016a05fc58285a704fa32143f1933327a909f660387e304fa200c681427d8fb24f3438e878f074a1fec4c0881f122a4f642c140b5852a301c9b38ce50fb24f349e98d030e3a4fa49f58c850f1e) (ReplayFast.packedGroup 6 0x52be104824891970f5c4658066a95b10ac21687c8a9570a5418054a9904a252a9f4c3d527d1529e3be943d294b10e43e654a389aa199a0fdc1fb2711528613d86b8a93f0bf417f82930499527628e84fb122d20ce44e8832a93705cc0995499852a0e02a37c6a327171bec9c552c38f6a1ec496152bda8de4af29f4c5a927d21262a4bc4cf0b9e1992a4ac98112a212629ebd3d70fcd524e38087e6a92304fc42a882aa91f1ae43e8548d8e0a1fb2a45c6d90fd9522626784470961521e3cb88048e2b1e444c2871513055216188830f01091c5649e84fb0e2a147434f854d0fa125362d184411299520e3949344a9031ca4402547f8cf651f628288fb126551ee38285cd0fd91ade25f86b6a8f31e8445b547788a2172c2ca547591d62462a39c7050fdd51c6393934ca8df1ecc998546d8e0a1fcaa35c5c90b29515639386071009510e1388224a87b1df43e5543789d250be2218580a81b0c541898084a7d3141447b8916a7b317ec9ccc4ed0b294e3613c86b8a7170f5433d537d8df21f9a9b4c28706f54d0e13c86bca6831e5c99cc727100923a647484fb0a394be613f892e89671b842594f418786102224cc44109310bae38f82ea92ff1bf49f44803887e200a4b9c7d925f125be3f1938a8d831f5436044af8cde12ba4b6c441271924063ed890092d31f8499c4965807a4e62174c66f05d124563c89368912f1f8448a47df8fbe225a4b1c70326f91ade38b86b692c31d84a21495f835a51524acc1ab286d255e023940c8e2b19bc38a4955863e50ba4a7c7d7287925363ec93d882931c4c0a44937873e4d0224cc7d909310dde3ed83768cf719b433d412b806e04aa343c66f0d0d085e01c8216843300e410c4215807208521ecc03b07b10f5e01d83d6815b00d405640a9806a02a2055c035015502be01a80ae827f011c09f413d808e04f20a0c047028104ee023813a8183011406040c5808a0312061c0450185031e02280c684630124118422f809208ba097c037025d086e01c821a84670124119412d806e04b2496c7db26850fbe02583ee87e3012c1f843ed80960fb21f9c04b07e51a263378688910f25cc44348dd92e62372494c973125923664bf88d8878325fc1e048fd92fe24da469c97f11f9220e4a7888290f3253c43c483b929e20ea44dc94f113521164a7884491a3253c46948c992ca2322440c965110121664b28858909f259442748c192ca2342451c8c11145223e460888e90d7230443549059252241247dc92911f5238e49488e290d324a4434492f92ae3d02493c95712a923de4b488f6924b25a449748bf917e249a465c8bf1195244645f891091e722fc47948d7917e235a45ec92511792276492889c90f7249443d48c792de231a00bc96d002d247e4b6891e917325b445c487d92da21f23a8c9630ea1252e4b08750928f257c3a848d992b21d42368c94d0da1230e4a586d0906b251c368442591b210921e0c8c30781019e41a8066906720cc033482d905a019a415c82b00cd148e1d1871d0fae060c143852286e71f6c1b9437b8fb60dea1bac7db06e90de63ed83788fcf1f543f347fb8fae1fea2c2c7d90b0916263ec85888b031f642c045838fb2160a2c3c7d90b0d19f6336867c8cff19b433f46818cda1a02250c0530941506e33a941aa69b1f7c9a6449180a212429cac26927294f1602893c4a77303dc9dc53bd80a64ef234ac7dd0d2922463f08890a7631f849d84131807e04c29cdc03f2735517e048939c84930144124424b80a2092a126c0510499094602882508813014c204440d80a61032203c053080d101602984048817014c205533580a64cd2400c7df10011ffe3ef87fe900b1f7c402424f80a2093a2ccc7e10b31165e3f085968b3b1f842ce45958fc216522cdc7e10b351fc63ee87f0817300f405c40b7807a02da106c67704190f3633a83cc826b00fc09a40d5809a035234ec6730d394dfe01f937e82a7013c0a940bb807a02ea099c03f02651a6e339869a8d3319cc34c46978ce61a5a10fc041043d089602082248443010411042238082088a1eec04307b90f8602183e087bf010c1ef43e380860f8a1c0c7e307010e0e3f18382870b1f8c1c243878fc60e1a3f9c7dd0fe51fbe3ee87ee8fdb1f743f653c98faa517a99ec7e127914ace02892b2903b010c99e4017903a005a1e5c4090cea0f2c3b754698ede0494a3154678dce0a6c14c876f28cb13bc2788032a8c71b9ca31541782c200eca0b54638dca027c44944a189420f2420354618eae1d7c3e442fb809a014417d545f8fb21f6c6be545d863e1522a2dc6770dce088416754598f3615143ac87cca8af47e433c91b28fa717a42f18dde8fa31f443a987d2a89340d488881a923dd114e22980d1013d506e2158431079936962b4941a9b2f51245998d970b5a3692a2ac19503523f82a29c56b0ccd5146a2881ad03623f1aa28d12d03524142a27cfed219206dc8f7544d8ad219a42c68666a897013c0288352a89351242e185b11c1151265a985a916d10d963ce8365028a0d32456c66f0e321e4c45654478f3a50baa22c1f9077522b61168688817f02fc45654438eb214a43e648a1a7be0b8a19ec8b112d2228419e488b92ae222a99fc443267d51060ce8ee0a87f45ac861819d1fcd0ace15986eca87b13ac2f6858291d7255c475543ba22a))) (q (q (ReplayFast.packedGroup 6 0x1a9c3558e58acc312a4203565f82ae04f2b2ec04b008e3b4ab2dc6491e1d59663398dfb0d4637e2b2bc75f0ed219cc33a85470a8a12942035655acaa1ec43d98f46acab3d243da8f92aca7032c25b5645ac8a191c3208f8eac8b3e1c31e8f82ac835904b22565186f2593e3678586ac9b19dc13a8220a8ff1bec1ea947eac973c04b24c64b1ed5591e33a83deac8b3c143228f06ac8719cc33a852b08115906324864b1f0558fe4ca8999010958f623a842f07b9589601f9624ac7719ccb1ccb770d422deab1bc173026d58d621780f908ee138ab19c67300de01b435c56318d422dbab13cf970336589aacec0f92b3950564179414906720cc185562f9f161cec79f53d58ebe1d5c21b93d4a95b1d7c3ab94acac5b10ac3e4562b831e062c449562984e60882a04c7f52816502276dcf7f1f22146476d56279dea3e5c0d681b11d863a44b12c1152c47024444956218ce6020403f86b8ac3f1d5c3f6561d88861612b0dc4372c3303fc27056178da61b6c17e4559882a0efc27f83f10ab22344486561584120ca2b09c16f0a62054ab08c42b0ae5583e22884b6ac1b09b4126560b8402087a801c0f7272d3f3680183371f9958261928299070152c634e94b10d2d48be9d58152a437132c2628c1ea28748bc90d83372285581e0ba939aab871dccae156058f2e1ffab01c0fd01fe0ee291ad02b246a0a9493f54e181fa5382b00c04f009a0782afec191112a57f2affc44b0b921662afec1912bf64f8a44ac76d112957ee3758299053625a2afcc44b0b2957de1398224aa371df4a8d55f58632257248ac66f122957ce30594f6abe31cd424e55ef8e4e187c9f355ed8f42200244ac59d08ae2252af5c4ed0a810d3e122834ea82720bca0955e9a756064437593e2abcf02441c253a78ce64e9aaf2c44b1121578e2fd946aabc31e9434b55df8f621412aeec92f128d54263ce95088c0f181c9a054a383ee528aa66d4cd07ba0f0c2a055db83f2199aaecc9311231575e33d84652bab238c499535587c610cc9aa55d38bfe2012ae8c2750449573e21983e2ab9b526c3e655cb87d612baae4c7a70edd571e1008248ab8b1d8c1c355c38d5619eaae0c6a10cf552be35994af0d391eee3e087bb0edd050e016802702865512adfc2e1045d047e0a9811d823e04743b755bd8026002c24a80c32b770fb446b8848ab73090cadbc72505f156d636986e1090d53d635c94f50d7d123624686d90909120624084730dd956ce1928299070d56c60b88132ab5f1a1411855ad82da09b41a1836aab5700d4072882aab531b6c3758488ab4f00b401481930b9a0e72ad2c1a9015d568e21b84e2ab43041c0ca812caaeb10e4aba44b989fe0efc1eb44b3896612e2acfc0ff09c5567623d84e2ab3703e42705599827600441175597885a102aacac6d30dc21222ac9c6a11c6d5646041807b09c1563e35083d8ab1b105c417558b8f462002ac4c7a70e4a091c34c435188e211f4376434986a21d8c1a4558784f610e43e386beab0b05840828519027d560e25480d4ab030484048837d032555fe49e8946aafb213c421557b82421dbaabcc105025955de095800b015155d63e386bcaae71a4435c55718a2215ba491c845124555be252853d080955b604880b6822f045c09a556b9bfa203470055698112030c05593f11081559e03c84dcaa5f04aca97813c818b022406255658f8e0eeaab1c10d030a04f442c8860aac30f0c1ef555f8ed61d7c1a75365a8ca55142a0814d26c955761388220aab709cc10f55598f3a0d2a4a2c0431289555e2768544aaab13ac2738e08aaa7095c12a9224aaa3037406d91caaa9f0234061554d81d2037c837554b806e00ec01c90d6aa93107c7c5554789d6139c7055545a8ca1512aa1c76d0a8955060928032aa7f0a1c1734f41884e3d02a9ec28d0dd954ee0ff8214857b0af410f53598fc60c7c9ac553982ea04daa9bc3972a2a0a3c3ad8386aa6b0a541c4553389ce1422a98c0f5017554be4268856aa5b03b405d552b8e3a1feaa94c2611061549e14a88b70ec64f8aa49c3930ef2524aa92c383070a1d8c37187fea9ff1beca7f55238cda1dec4ae5521888211aaa8fc77d0f915476a338380aa371c1c1cc87ee86a7091c1a955198f461ffaa8bc6e327c553062a694c0aa2b1c1ca89c39b0fdd544639187a508061a5aa87c6cf06f554363a487faa9ab0e54a6a47df872e53743ef87eeaa171e8c45b550986c61df43e655078642092aa82c28b05f9540e14586ecaa0313a42c154ff87aa1a02a7ec37d0edd53eea338386a78720049a28763278553e63658580a9ef1e5c40054f58f321a72a79c183120153c6a4282fca9df0c341dc54ed851e0edc1dc838106d250343ad94b28a3f154428f54eb8aa2141297cc71f25f153a646c897091c323840f254e7905e210aa72c08300fe15daa54c6cd2951538e18d8374a9c303d424354df84da093a3efc6d30db61f7aa6ec7530eb64f0c3ff54db80fa0f72a6cc07909c50b1e16386eca9af0a0c1bb54d5851e0e02a69c093272d51ae225946aa9a3133ca67c5c90cc953361e383dca9971e7ca64c7211009531e46088f0a98b24c433d54c387ca1472a60c69f0f9152fe0148328a97b1c9434b54bb8ee613ac2a893e8a973173ca4654b78e421e7c21594b588721a5aa59c5690d621f22a58c26f0491) (ReplayFast.packedGroup 6 0x5322bb2c16f2ec95d662169758ae0f10dc9a156d982f25b6204fc44d013d5afe32996bead2709ecb8342f388a20bcaa9dc2552a75570e37895c2ab8f065cb4949158e2e2452ab7c4292add031606c80c4a9271714a4942bd84e20af2aa8c0df2aa15536075954ca8ef17f4a3b495782aa255a4aac79d12a924de3ed8936a81f023ca07426984d2571abbbc17127355ab607896acacff03b4b3f53bd8862591a250c42909414e561009394884f109c9de57758e56034c180577385060e841b950f7835243da096c16102595dc64558378aedf137c3fd576d8f4e1a72a64c61d29915dae21c8576922709dc489576984e2087abb3c2790d7d5d962998152aec7256c44f833aaec303e405d575f886a15ca1a2c34506d61e6c0a9575d81060204124802d02a55d6e023815b105d5d663488406aeaf125c06357558c5a125c266575381ee5c72ba8d34909995d3e37186eb09755d3607c847b2ad95d2e36986e305995d2644d8872ae8f2d4c5b08b4b0b6e2da2ba2c79b0a955d0e07980d4a70b09e49c2409b813a026c37656df81fe09e418b53cd81fa138a559c0f92dbd05ae0b593cc867f0c6c19f8ab306e55d0636786c911d624f424e87350d0d5cfe21f8464ae7b1df4a5c573b8eb21d843e649618a861e6c4b08540ae7319d433987690ebe1504b85c429080d0bfeaa7810d2e150bde17f86e305ed0b9e38982e6ae6f19bc3869284816b1fc43f9877d01694cf63f0847d01224cf4b60572bae56120aab0c31f29a91216ab0848485230c7c1485735863e5262b99c6f12b815cc633a808107bd04660b88133273604642cd572981ea5c7604893968b7707e42dd8b53ae3a16842d385a516a516ee0fc85bb2e525cbe5b08e032e5b1714723572983f2167cb948d9308965c9c3b0972f0b8a5c7cb96572f88965c9c3b081f910125c7c707429186c60d3204fc0b10522027ab96c1f910122dca6c9cd93169a17045974d938b8e17146c9572983f233c22ddd7290b755cae384939709195ca62dc85bf199d5c8e3b087590f912cce1f586a1095d16ee2cf85bb0b6e16d45b48b3308965c8c3b097278b36071c2ca572587d61a8c25757238b6e5c7cb90c81117094e663089398ae3f185c40045bb8b3e2d2c5a985bb1656112cb9086172e3d5c862ca876110025c7e4058b54ae3b5c745b885ab16995c762d985ad1c1955e60aa9578ae3720c4486855aae33020c03f856eae2f1a8c1ae557b8af62d5a091c1232af5085e04480d90155005600a8216addf0efcb77571588560212b89c08d2d2d20de41b80aaad1b03e4b465711832a079ab87c3cf06b95c3632d81790aed0b5619587ab06b10b2e16586db05a95c2e9ad813aae1316342ea55c9805a092412583232b915c1e0bd87c706d55c169fb81ecae070674b78570188660f7ab7fc42d08115bf623f80b6adf705ec3e384390ae55be607a80b6adef03d49cb56f58786109c1ee56f3886215bab78c08b01555bbe20983eca833055ca0c813caddb09ec04256eb82b2099cb74c13b06b65b9e1e7885cadcb0224b71c0d901855b8604780ed016d5b7e23b80b6adbb09d49cf56db8e4e4d12b6cc4350cbe15d2ac6c04b2b195b5e00d802301095b561028328ada700640108084ada3104c24984ccaaef4fc4abb56cf80f201f42bb56cd92b624e434656cb801602aab64c04b077e232ab63c27b0d755b1626a8da4ad871c8c34c55a182ba5682b60c093012a1bb2b5fc43502de14bc2b756bd892e030ab5dc2e10181582e134960aad2f12540615471806e5a5aa07c0ed272d501601e80f50109128e25184ab0dd90f5e20883bf07da0f5c46388ce8c331864a384da1878e0f826c8d40f280a36842db85bb1b21503ea0794049b2f365cb5d96bd0b8a170459656bdad762d2c2e38d90ad7716cc2d585af16550bce30a859485db0bb417986ecad73146409e56b7820e04aab5ac03107fe092ab59c07f01021a4435e4909820e06840b084fd025b04b44848556ad6305d409944ad895a10129bcc07d26f100164688831000a0fb2a0ac0e728295abe23c84dcad5b026417680d4a70b03fc9c256ab811a03024acc9591f5e06647dc55138e0e1d5ca8956a98a323b72b53c67d125324a449c56a5869a0932ad2c0e12b495a8e04b8892ac6358c45b656a19dda191c775569f9eaa066477a5623ad06588aaafc04f00a2557ab4ec6471e8d5a6e06d8e9a9c231a9c708568982aa041409d4db58d4236d2a18d6891eea10647c54f119e2250c478f569982ca057475d5697906221440965695a6fe3b0a169c041007a0b4ab49c0e12d23022c054555d8cee5572b47c1750aed564e21883de9c6319ccac98e30ad1b11ec05b4f1184c2096c788568b807600e478b5689884210747b54ab583fe2ad2b43c0e101d23a22abbc84d2aed5a1623f83e0ad07008403480b6ad033e2c3238f929d2f01240228e96acff023c06a56438856590ab3ed67b1e0e3c343168f04acf759ec7c186311f1159ee32386351f2159e675d86471d7159de0bd9675885615dab39c85b027959c67618eb90e723aaab37cf01032a3b9a74fceb70a323a7aa0bc195020e505ab1dc6732c7559b60ab815d1dae4dfc75d566b82e204da70bc8691169384e70986a11c2d59a608a8134ac7758ecb33c6a70d562dd2b32d39b00d6589241bc83703cd58a633b9628acc7)) (q (ReplayFast.packedGroup 6 0x4e2ac52c37926de24aa722ce451bb238841f586a709ce154425758a381ce5c12c50c80d1cc1627e9e597e8b13b204c67852858e3e10fc94253839eba4e0ac18c4433061626e06981deaf071154bc18594b1335cd4b04824ab12f1514b3b854ab12b1bc4497589384d60c5ac48c6891c89623ec478ca8b0171ea427681510c221512190c32130150f161e28da10b39623e2608cb6b11b0644c42588b8c2e520ac44c3d52079621e22886150b31621630893b0b10710bc25858818b862dc2c3fc4030f4a1c8ca5854bb8bda52eac3ec0d305ed51b62e6946cb0871f6c9a598429203060c2d6890089bf137ca17587b901a3922c3cc1df03b6025c06a587781120364056572d96a65cb4ba35875886215dac39c42d0a8561c63ac854ab02319bc2219810b0df1e84307c60f10014ce63099338b0db1e8cb8f586b8c3a2002c34c7570fdd4d36307934caf9f185c0c897ceb0cf0dfc3765843b086256ac32c42f07c5615e2a89856b0c706d47ea5861aed610e4bff585b8b42616ac2fc7210d2d540e38395132a055cfe21883e2a6ef4ddcb9f585d8eea0f54a3e95c2b0b71784a1b52c389d24b0ac2cc0690065615e1f5851cb0ab0804167585391ee1412c28c66f0e2e110c497414f829e13c4092584f8f4e0d2ac26c75f063e0e240c6944b0312224ac25c2a524556126372876e8d830c6c3bc86c0afcb5f941bc57bd8c125ef2c23c7230d2d61163bc87d509ce5fc2c21c6cd0e9a0dca360c4e70d81555e2b0879b2aad61062f5933eb07f19e41ec57a38b565e8ac1ec19d1fe960ee1ea973eb07306441c2583788365c6abdec4cf2f7960d63cc8696b06717aca1b58318e3e24ba360c7950d8160be0c197e88d3b0144029869cb05b08bc441885aafd313a4bf4582b888211a20a4c22d02911a2638686a70f0a1a22c14c0c327f6079a41bc08b01c2065c41b5827806e00ec2864875917e21d2bf8c66f2fe15e261909788a86b00bc0189434b04b1304b9f472f88a215c2232c3d50ef619b422085a90dea24c4413892f27161cbc232582381920402c10c6fd0cf5607eaea980eb03b1414c0dc8fb129560660c19807302f22ac1bb581589da1dbac09c5fb2bd5604638b9284b01f16a4a90580d8c0a05440ed580b864600caa75c4e729d55fbe3ba97eeab870f54ae158098122064ac03c1832f9560168ee81a921fd594613e936f2ca1600e0749418b003048c0c957ff80fe1afabfec60108a95fee30095ff08aa4dc2bfcc8bd10b95fde9589637220d5fd6bb897caafe722c4bd2c5870d962572bd0c28b2f4a5e849ca82ccafe31e444ae57ef8cde1e14bca57ed89d21c4c14387db0dea5f2cbee87450e9a5fae3ed8917123a25749e986cd06f55f2e2d497caafd3110c2c357dd8b521104bee55fb888e57eabf3c041007a0b2a28fc7870a3d5f963a6892eaf7f16a4bdf44f789ee2362bf1d40f03b95f860538703055d5f7e21f846aafbb4f2cbe557dba20e40a40d491e2afb31c0c49757d78e3239c2beac1b5036e478abe9c4430b1157ee26784b6912b57ec44a8386afa31aac73657cfa7c61b8c37588050ec21672be6d0f1230b46140ce9014af7f1dec1ea97bf2f9713a4be357c9835606bc7e457c78882161abe2d6c1016d5f0e0d581af1f6d5ed62d497b4af83236449557bfabb21a02bdec4470ae15eee07b80baaf6f1b4c3708482878b0f141f057b58ef61bc435584e907aa110433d95d90b0d513ebda97b7035a513abdcc7990d31513ebdb81a122d55126a24944f035a06c47dd57b7a15e066c86157b5a39e43c40ca9184af67014c2008032af630c7c0b3945d04da092aa5ac5732c2252d2bd7c6e10b394cbe2d68551265d5eb607c971caf57422c24d929c86a71e9c1a957a98d4e3992bd3c5c30b5a369abd2c2d12dc20bdabd1c4e90b0d5e8616896e12a095e7e027804d03bd5e7672a8df30bd638fabcdce511c7617ac6f757998ae605bc0bd8348af2f1bdc15757958fb213a44ad56cd8f2a19bc1f596cd12960cdc4828524af27182406981dcaf2324f4346578f8f061e346fe45718e5615c2bc6c29527c51b4622086d1125e4f4c48c896caf17024405c578985260904106578796a236540538bd4af0b04e40ec44f58b2e166427a978388ae00ca22ac4f308aa1652bc0c70909154e4626c9390914308b4450977aaeff1a8c456577da66e56242168404abc713b4af155e78fe61fc436987530ffd225e3f986d9112d1d3e3eb871d050e0e8c49788b312320dec3a78586812702e404995e6a6bb1c1c147935cad4f1bc435096a72ef71a84456577383f20ee2baac355076938463558e10ad9b19bcb6653658c364d92a7dc7e329f554763f1951cad931044b64400580960012a57c763295d519e3f194668797014c1e548038dea200a4b9c44112e55c4620f9754a8330434a0c55c9a5665722adec1572e2115660b08558aaeb037cade414380e6050a9f4c27b2ae94b0e3bd93e8a57b4b0c95e545b8daa516a9d4c03727515c4e18d9772868b05b41a2412f82be04ba0b5c04f02d55ade0af96b6a67b11ec99e56bd81be5c4ab4bc0df2d2d5ae606f96bcad5f056cb5c566d82ca59b2b11c4372d5d56be01e9622aad30364ab444b9882a12e2a77c25b2b5d528e30494a2a9671e64a5954d18bfa5342338c39529dd0f0633883c0aef310c42b954c98f3e) (ReplayFast.packedGroup 6 0x1b341bc58bb903207aac57c92d116262bc45a42eb845a0baac19c4e70eea1e2418d87db0ea225744a388a3122e24f4c198ded18720e7cc5d58c1b18216a42e18afcb183329c2d68af4b17f2c242e18cb0b16f1e2418d87db1c72617462655678102559ac59c72927d9617e18197e0a9871e7ca65985f0bba530ac48c5df0306540222bd78b0172115c448588b81a64dca9bbc43f26ed61ae1cf8c0ab0bb1a9c9815843897a199ac17c91f0be950ce18d943297cf2f9c7218bceaa5f0414a9755e18f4a5782a87d34b12a2543a263c4c70939543ea878588b03b11442fe859cafe71f6c38e8287125d366e0c18d9a9b1b13142658d8cafdf132c6505495871a2c026cdc7db0eea13a46cd4599a92a1fea26fc5990bde137abf5c601112f172c44b57c781a60c343959504af2707e4bc957a5a7a6262445a882509d617b43fd86c70b115e863538914aeff172c663577383065d7e2d897c6a98b251c3d894c4ae5b610c4c055e783065e92af0c4030a95522e2d6982e8b331c6c2f787fa8b2f165c2cc87592915577e2e5860103f2396e331866528de10d403c84dd1cb651eaabfc71b0be21fea9d8c71d2761540e03d807906d551be331975f0cc94ec638d8c38a7070c34bb953038cde55fc45652e58bb2198a8d4c54d0ccd398633683d53039396e3ac946a82d305a40a94e5984fe0c14bf04e438eea19b49c14e2d850e0e34053830506e602fcbcb4dab814e40826cdc5ad2fd65fccc5b4d818e4a5782642ce610fd93126273895c92535dfc494946e96db1dd4aef4967828e0daa0f5c1eb31661f7cc4e495b80f20c5a3fac3fd07991e1621b96c68a3f013c02681d6887b15dc2a341eb83d61e1463f41eb8fea0c6c3c4880d0eea1eac4ad8b6d0ada07ac72d8e290ffa154435a8e590d4e5fbc981893912ce312434441eb96da256c27487f506361e2440687db0a3e1dd4336979512ba236449c8967122e24ac21e87fd190a1c140f5838b07361aac7168cd50aa21ee4196868919d907aeaf387ef0b3e1d4c40087ff0bba1c9c2c1942f03d532163d586b50ada1e243ba86ab2b86366c6d585510d123124981443d89d20c6c3ba87db0f1219b44ae8917116210f25b6c80d16da53e472d4b6d92b613a43fa831b0f1220343ed851f0eea19b44ae88b1122e53e421ec4e90fba2dcc2d68183305e24dc2c38de718be1b3c21e872b125a540c1c68be492b71fd418d8789101a1f6c3ba87ab276215b45b68e491c86360471087fd0cda1aac4ad85510d6a24e44b393033122312619687b896db4ec43fa880d0a3e5cb42cf85cd16da0e2c1cd8cf319d638b41cf8c4909ce1544c2e988b18493126c458c4896db147cb9685cd0b3e1eac9d8856d0fea0c6c3c4880d0fb65e8472d8e2916da1ff42a886b51cb219bc3538c8525ca06ac0da819f2426413cb7c91a8af43147cb9685cd0b3e4ec440697a12d9b5c7c3a996cd0fdd5e867178daf2f23139c2a8985cae5b147c4068cf32e3e1d4c3f696cd8da6185c9a24e2d86361e2471653b1901a4ec472494f98f4261aa722c7071c894ec6c3798b2a7075f04ae14e618eb21652723c38d2e25391618697a09c5b1eac2b687db0eea33545d184e70aa20a0c9c14e2b845a22c49ff833a9b0313a42738e20913f01e407e836b07751fd628f889f0fea391244fc80d1b05184e30d80d31c55147e3c2889f0c2636047168e610636204c28f8e469ebb25d44b8895d04fa53e20f5c183167907a60f4805d03d539863c2889f1c5a0e7c409988b18b9397638b96cc9c5b1e147ae83a110263982481d791120538ae395951108064dccba784b3088e0bf421b959e91ff13b42ce972d2761184e3c288ff1b0262f4309889f902634f2309d86f0ffa38ac3ed87750f120c6c4098e2d1cba139c4ad889f127262ec62e94830d4e184c48a8de49ebb3d7469e58bd90266282c5dc789045a22b43d9833ab1731a9c49b93f511595cb622585daac9f17141c886c0a50b05b40a94f5f850e4a127aec8071a7d23fe9e498b91b025cb42ea8f5f0f0a1dd44098d3d1c8e2dc43c484e903062574bf588b12c9d147e27487890eea1ff472e97ef11fe24e44b386a70d1222b462e88b729061e842ee8e2d0aa2147c19887b89c571eac2b6866f1eba154471558b98f0a31fc18d8d8190263602c5bc1832c9f593c1bd58b5acd204d41938382afb31f6c14197d8b163112c2e69398afb310fcbec546f8eea51bac55c22d0d11615e393861f2689572ea3297b30a8e5dac34b4785901a1e12155c2a1055624ba3c2c785313a391664a87df19e51e16c598e452b9616b40c198b109d21e8c40087fd0bba187c2c1891709f633b43c28cd530ae32daae5d8b116b2154472284e931562d643d188010ffa1ffc2ee861f16de1c2c59e86a72b9562c6c5898b3901a33cac58c7a930d562be4ae88250d96161a04dc09b032562ae4068b72afcb0e3414186f72fc9391640698af3156391466a8cf309ce15443d1933910021ff43ff8cb70bba33b43859724b15f2034722860f19e562aec558e448c1f1ea430758478f4e611ab7cc0912df162aec3698aab15b0c0c1aa83bab157203472d587bac6e59ac1db4e459c8a61eac54d4650a8d39163d187ff0ffa200438587270bba61ac7224e179c2e06fa642c77509ce154446c8c84b14f0e8cbf647f38e0e1fcaaefc3d52bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x5f3c3b1876d2f5d60a60d480893051640630d81daae2b014cb8a55a981ee03fcad443b3aa060ecac7fd2c7206a06d488855e189da1144af045838bbe160aa6bc38d29ad4f8638c93e08e031c041c987e6b12b0c341ce57a5a8de1d843b6983eaa1f06a480f46c98bda13acbd2950f06f6260436487faaeab0e7c18d82f128660cec181838b2ea95f4e27597d2a06740cc31790369c2f385c1bc584988521022349c7910d2560ae3f098490b3938ae3c98e2a8d8719b4c4a446d8de61f9a233c46d0d86119a35dc6730d751bfe37f85af3055230e33686fb087e230a9f0c39f286608b49f082e2af6309ec1b54299864a0a649f146938e2e1a4aae5c31f02a21ea4bd8983f2b956056048803291cf1f84c0a47f387361fca41ac71707d619bc41a934727ba239caf8d5f11229607e0ed809703bd594e2689652ae4b1c5cb924887910e0aba9dbc66d303d1abe30e93b687a70f4c357867aaf5f5ebc40258fd8b7e5d1aa40c60b290163ee494838f177163e62168406b1d719b4c754f5f8fb63d7ac4fc443313d227e6c4889f1aa163de05398f59fde06ac7de55e18e46100caf081cf097563ce37d80a72aad63c62259371112163be2cf942eafff1ad421c87232ffe52d2c76c55503d563ae37e92f8aa67153ca9958cd850624b2608cc1107423062367c6cf319963a61439830a67f4cfc2d593d6b03f0f5437d85b5303d5436273950cb1cf13a41ea85a90a1936ae1ea8daab1cb1d643a986050a9554362a78504925f1f5c38d843f125e22cc4c2950d06e5607e25f9376addf0f54c0f8f629207240c29253818fae0c6c9c0897ca98f5bbca6396d0b1c71a8448a58e18d424c32c6fc0ff09b9637618b83bab1b711442ce58d988961672c6bc0370076143a6a2c22d1a890ff61fe854aaedf17b4bb7894eb1ab182c40058d38c16562a2fec5fd28d5384e3888713187538467088e12b1a31a9c3508e66a91f020403f948eb19f249463158cd854211aac5dc4b1316f10ac20456ed886e5bb2c55c5b1315562be0fc8662b1571c0c0538972a683187c9a0584d8b6650bac1fc14506c20d32c08c60128d55fae0bc808508565f5621a84b2af4f1a7c6315763886e5282babc4f103255c46014802d03252ad612a8ab4ab3321644409598ac3b022406055df8efa1fb2ae9c7c50a521dbaadec2bf2ea54fee06d95bd27f65aaaabfc0b901765e2cbdd9531004e01e4099944eaaeb3fa40db90c4aaaf318c1ea981ea6f7029c381937aa85f13ac2f5942e8b4716f40c184410b46161431a81bcaa43060c2d385e12c3953fe2d89520a9db110449754c58fb26042a54c41d307d51460d497d4a7eb037cb88538b81be5d5a9aec4132ae9050e0358142a50b1e34abf4f638ef653fa721c5fb2aad36de373984c98c71dec9c5472f8c2a1cba615c39926b92d8e1ca94ec8b4711042d184689253204c9fa8f63113e2d8cbb1832b0c2e520ca65971f268a20643b086e103d61654942859f071630ac4948c631c86398a615cdb71c8630aa9fad4f9113d24a67b1878906361f6ca6284e71c7224a462652858bfe520ca7c93ed03f21b84393971f07720edc3b0859d03164a14981d87901e2077a7b1cb63113e3214c5d489f913e62ea735c38d1759227e44f8e45901a34125f3d451242a43440db8ff6913f2d8c2e58e452ec61dd440687890f560c6c3ed97eb0c020e6c2cb817f113e577ca3b84e517ce0a0c1bc88b112ba19b467c489f96c618042e581f90cc6199421a97630f560cac9a984dd00f603fc44f4e4596c60e2cbf54e43a8664fd4c554e2b863638aca194c858bfe172c72187ed190a1d4c37095d29c8717fc36986d92ba61d842ca4b6390262d8a6cdc79f116d2d8e5b18d9b1c8a5d8c3c4831b0fb6329c2e186f519c262dc1ea95c30c3224cc65a88e330492d8e6cd9763165a39143c4831b0fb653e45ab84e71c862d8a6cdc31b0f123d8c3ba8e6b29523914bb187890636366c1cf930327da62ea981c72917ed3d8e72298bb0ffa13a49f68729260539ae1c58e451cd62064c19860b03d539ae40c8f6303d539164068ce91c8a39ac3ba880d0f120c6c3ed84e92f4e16a4a628b79295313a43ed8183300e52a4bfa57a789d25d8c3ba880d0f120c6c3ed8bcf166a0a0cbd38183315d39164068ce92ec620346588e4507363412735d763101a1e2418d8e6b319a2f841c68b6ab19b63343ed84e90b5253145bc838d17cd63365e7838d166939ae1c59763101a32c46748e45aec620343c4831b0fb60cac27485a9298a2de46cd839f18ca391473558c9804e0352c63c153004e046c06a81dcb16f338466984e71c8561763008596a98b1dd43368e6107aa1beca62583390024d143a986d30fdd3d8e27487750c164fb4a7c94cb29061c9cc5b985d0b5260cc3378c691bda0e7c2f58f62b0bb5d8c3ba878906361f6c615985d1b6d5d8e4099763318e6324c5d58cb88961c142e68c84b193182c40087530ec252e4a358ce6b18f5d8c4068d0519d21734382844b190a1804c5d58c585062eb2bb1d8bb318a13a43c4831b0c16532ca4193031b360e7c4008c090ea652e2981c7750f120c6c3ed8b0315ba19bc1169303073e1eccbb158c589d21dd4406878906362c246828d9b073e302cc5d87db0d2a5ef41cd8cf919822eb433686f10e22110c14195dcb187245c48e895d27a6) (ReplayFast.packedGroup 6 0x3a5eaa6873b1e7a3cdc79c8ef70a32507a4c5cee504ba1cec40dcf831e0a3de47b58eb901ce059427f96c88fcb199c33486230bb25b84ab680b70bf63a5c772802702a60974766873b1f063c140ad94148abb2e143e38673294210dc7a98f33075a19a4b1998a304f658844a286e50dce1dac36a855d073a4f8ca26971d3151157679983ad04562e1433994a1086e58ccc51827b2c4225147a986230f8e1eac3ab87e5297258dc05d881b13164ff4a0b873b1d56157477b54179e0a157475c4ee59e7a3cdc7558ef7282e3b92799c22b2c9a19cca5084370dce1b543ab87ef059a3c94bf88f330e763d42aafcf1b0e763c4a792c6e70ed60e02115d633314609ecb108945170a5934b458673294252b421b840f1ea61f1c3d588bb0cee0934373876b0daa1d5c1d883ab07021fbc1158f271e4a3d2ebf8830d0666322255ac39f1b110ccec358c9e845722ec6448cf90eae1b543f7822b0eee3412115c6f10a2608ac19945138ce633fa199c0490eae1b543f7876b0dce0e0468283331ef23dec78c8f031e9e0594074955f15690cce116876b0dce0e041999695061a302a199c0491e960ccc28959138ce65d8ac7dcf890c8a3e427a9c67319e65d8c5c2964d0f8e1b9c3b586d50eae59041d683b10fde0e0416697f11ea619147a8566d97de2f0cc7d8bd8970b19cc35a438f871e36241c98b26871f0e3c1c68b848abb59b4c89991503523a2c27f855cb22b2de45aa83d51669644e74281a916114d669ac81a9032e3a82ba3c1832e8d1aee13c86baaed319dcbb458699d0a11847b55859a7e25692bf8cd052d2b2eb4aafc38f193d510633b867500e261629acd4411d493bf678986791e6d39a623b83dc958b19cc33a8531081122ee3ab88bb0d3e39a245dc8bb26b219cc77e86b491774d64aaf875f0ed65fc458488bb075e3c3c1a68ac52d2922ee33b88bb2a26088c78f8bad0dba1b9c79f8305054a302c748940f05f922ee45d8d04afe322ec68286d530d14d6645d86d50ce61d5c1b186b51cde341468187ef2a262eb4b148f1f0eae0eacb178f3f10320a946798e9129725d8270ec6731c3939a6a148e6e917739a445d97f11dfb1daca5294469cd322ec3ab94289c3b33e43508cfe958f034425b4ac58cee19d40ca81a91dea3a44048811b007a00ca45dd7f12abe3bf43f2832b0dca1da433986b51cde4d647a48f931176204c5628f0f0cb619547cb85950b663952562cac715862b147348e6f0dca1b5433b81632c4e4ef470e86591eea50c41ea8f8b2c5e36f40748487277e0af412f8f1e91771f9445d59118e1a1c446f759098f9a1ad2c7cc75f0ed60d3277ec54d0fca3bf4bf8c363074d3bf63af87570f9a208a289cf511ea61f5431186691dfa167c07481650fce5c6c4ba85132fe13b36766873b1da962a624385d8b14719ccc4fc07d00f61ae2c4cc6730cea63e2bd4c6b50ebe1d5cae54e6f8ce65ea435586a11cdd5ea633997a91cd15fe633b82bb2ed15a8e37286d50cea10bcaf4c48907c1572e3e684392719547e08d96a2a94b1d7c33987570d6a09bca5286b8a8bb1d7c3ab87caa47b5b3c81cc43509c136de6db8cee9f9f10dc35d4b7f96fe192c324932296ff483c322920895831584a8f48bb9706204c5c248239a0a0e9e4098d02848b1ea4288831f06560db40a8945d104657a4a25826d1582642414d94f92ac260fcb0595cb0c4618140fc9637301a077c0c4940f048a62641cb83ab313e62a4bfc903916fe3f3c1d388bb117221644369689226e05740d481ed01ce3f2a89bc737226d3f3e31194490bb24e447e791eb0e7647127e7c15d03523f3c80598a312ad2dfe5bf86a7170540e6c8883a723e648f481c81a915b60a949465911917622e442c886d2d123f4c8a098fd81c20574c72c1a903c95fe6c72873721a642acbfc9114b1cb430c87390a12ff30e9c0ab97f9028162a640693d0b13f1af49f484370ccd386e4068e1aab970a6cc848ac10f520c7ca2588232c6e627cbc6829927c6053c37195cab13f208ca7c829b321251741368189048a62641cb94c9a6b24f6c40798bca6b34d6440c8db6a6b333bc40b8e729b6f07ac707429b853606341c44245958236dca2e82450f520c7ca25946526b20544bd998e5006662a4a6483533212572c2bb86e12835532656087a9063e512c411945d02a205eca64818d031262a2ba3c66f0e2e627a48dc43512355326411817302f62b04a2e826d0f520c7ca25815127c653240a7829b31513826c7e8b532e8e16e4704590fa366473c1528ff4b21b07ac67758a98f520914bd998a8ae6b444498084ff25e15326bc6829904952b2e3e291fe95832b04a64947910122882560d4c92e6a51e4c84839715962034560590986c6208aa64c01d28ba208c136824b29926424c86880d10262b2ac86d90910460d8c00e945d04da092ca648ac110122b12c84c82306c60074a2e826d0496532403881510f52642cc848403321a2884508880f03d62a0ac86c60503f261e2c85c31f26c164263ac807300ee151cc728576adbb1d4c3ac9902abf31e84c6a548d899e12ca72ec4ed2bf11ebe037806b0add1eb63be948c8ae315c4c24988a89eb11549b884f4895f12bc3d78e5c895f1c5c1f584af0f5a3972020c0412db9641e1368248b20b0e5c44b5903809e014c2a557cf89da1e6cc1557af8322)) (q (ReplayFast.packedGroup 6 0x9b495982d70cee0f2c42d88451e7a3cdc1778e992c3a031c742848f092a0af47b48f17313209847ba4f3d84ba5132119c85704660f2e7aa898a8467215c01b8f29009208cc76881551e7a3d4c41683cb282e3daa1e5c2331da204141e58857086a10a47b796af1ed1505e07580e91e463cda1e5cf2904663b4442b875f0ed61d943398757294a3dbcb2b83cb1ed2505cac254a59e5208cc768885702f6529428894151ee6194c2b754a5820a055409f9417866e3d5a7a9ced10ce619d42078e671d9e3d4c7ba84171ed2102428889569ea709ec3e38fce9d9f103c3af876b0eca19cc3ab8f6f082a595c7674e678ce6399c7b5423384663d5a733c41f28623dbc3e396c684673d4c1198abb1d3221fc05887f903aa3dca43fc75f0dba1ffa119c2331e6e21fc60ec73b1ed521fe79482331e6e1b747a9875f0ce61ffc05887f91ee621fcbb18f7490ff21fc42086752ade07547b48e9929de03740068c1c84671d7c36e82330ffe02c2119cf2910fe21bc373876b0ce619d43fc8f7307620eac7808f4d070205740d58f3d1cce644cab782331ee9399e7b580e91ccd08ce7b4868504660e8464c4f539e521d7c36e8f531eae505c70e4c6b9ee63d5c3af86dd18d5505ea0b815d03963c02a0bcf57065621fc79e9416a89b58a478b5417ac523c5c0ff95bf03aa3a6279ec67700be095412b825b1e2e3cdc7ba97f9057a644c79e8e849ea70cac42b8f52a82b144433986750a2e146c7b798b71ed13d9e13b86730cee09347aac34306563d4eb448ed09e9701240238f2906863b4279ecf4d036a21bc7338f2387623c02733c1e32c9607ba6a0ce991cce5874abe812a845f0cac4a48f290ce608bc1168b0290fb21f47918355044e1d7c3b587571e7a1f2c1a58f750ce6351c3508d409e7b19cc9c683550ebe19cc3ab8439321108be43e822e9e673c8c1ae4f2f8d463dd2796cac51ed121f61968f56845f0964aae8f1703fe08bc43e88a51e5a3ad40af83569e5b557478b825903fe08bc43e88a526fe3b440ac8f2306b13c9e1d78f4c9e473c8c35dc7ab0d7610e43da8f6e9e4b023c8014f238f663dd2790c08f27713b3677396071d993bf6bfc97691e9a0a740d780a89dcb022433986752d725b8c7b5848f09365c2c7b44ecf87963da2765c259066208ba733c6dd0dce399c180894905f9399e74c8f571576022406c8c1d1086220400886730cee09447948e671da2043408283371dce3ad411782591d5704c47a14e67820602840278e671dce518c083803f1d69399e7ab875f0dba074470ecf7318d720143fc80b0957719cc33b82d705c22aea60ec6730cee0304b5d82d71577094479448bb9012203473347e584de3f3a2aec36313150e3e3af8757294a1f2a166c07718d502c6339867711760b3455d80b10aba093403a87e5193d02c655d82cd183a0e3c05886dd0dce1dac1138337065a0c0464f8ecf039e4f8a55dc2cd1dca30722aec2cd016222ec7558e1d1e5d0b367658c0b0ce622ec2ae8c1d071e1b9c3b582cd045a4f8c55d822a9d9719cc33b88bb04a230741c780b10dce1dac791832f1d96013c19993e3144208aa77bc04d00a20c02772c757016222ec3af8eab0f96340c4948cd09d571b74373867317e25ea417c4e6f902e34fa60ec8bb19110e3e45d8c890ce60e3c70e8c1c871f0e3c0588d458ebe19cc3ab95cb0f952526339867704d609323f2c7e500a21b7437389490fcb1dac3f2438f871e22ec70e8d449ccb00fc33b8675012e04540194d458dba1b9c17c8bf11ecd31ae33980750d71307635a8f66871f0e3c6054bf18ce619dc5f5c26f0499227e43681e48a271b7437382f8871f0b5c1c7822d0a250e3e33986771176094479342cd873e32641168c1c816322ec05886e70ed61b543ab838f0fde38747aa82cd07023d2c7b344ff913e387a166c0b11c3a3cfc1c78f551176262c79787570daa1fbc373876b0ce658a478f82cd05465fc45f58bb9293208b45c9438f871e22ec4c586730cee0eac27f93bd18d639bc5f8836704421cdc77e8f211a8a3992635c38f277a22ec4c584ff075a0eac05887690eae3cbc79f8f0f1ece3dd416c8c1518ca311c19b962f07aa3b7461696bf1f3218dc62f8659297251ac7cb8c710b56315a5f8c67318d61a8463244ff8dba1b9c1d582f8871f0e3c05887570ebe1f24792839710450e3e05887570ebe1f2473788bb071e3dd4b23808101060daa1c7d62901621d5c3af87c91cde3e4c45d898b0dce1b547888bf11eaa13fc0b9838f059a0ec49cd8f671e1e5a7c77a836f164d0e3e05888bb13163c441c78bf181621d5c3af87c91cde3e4c20d803b1176262c797804907560eb479f8f0f1d560594a0a438f8eae1d7c05887c91cde22ec36a87ef1eaa0e3cb368bf09d9b19247b74eabacb63e4a74bc6750eae52e41f049df93be3de255ecabd084610847c14abdaa923e4a51fc6752c79277e7c586851e59262e33986772c192516339867508121834203481b880e3da23f2c22b2f19157651f8abd045a277a27fcec309fe3342115c189031a224a058c673294210dcb26822b2abe08ac33988bb0cee09ec1268f33170a1f1ca5084371ea60eb4b2694ad081e01dcb1998a32c4225142ae945b026e544c333968b0c461eac33b86750fca116405880331316046c0e98ecd1d2e3cb479d95531035) (ReplayFast.packedGroup 6 0x20c41298213043e3c5a0b5c0a900223ad43af87690ed61d5cb03982b02d60866b358f0082d7004475a82151d0a05d421a856f0a22581c773816b01c25064093421588f6174a0b5c1970ba611ec74240a981523dac7b980111d6a1d7c3b4876b0eae18d43168f011ede581c0b540a980223ad40548f01042a5ddc773421580223ad43af87690ed61d5c0bf816bb05605aa108c10d282a04f20b5c6e50daa56c42ea85d3004e544c24394e1272d02a60088eb5015204fe0ab8127a6fe3b42054cf731ed603a40088eb503da21b4438885527fa02a47b796b10217004475a810302263b44a0a965e81533dac7b980111d6a107c08394150152044c76841078aae63b42ad40a99ee6004475a803f0dba1b9433986750a22505428a8ed11ed2013c2068ac7112500460548011021659bc09f8e851e0206b47b8974d1ed6041c79e410b9eae041c79b816b1e86057c3af876b024e0cac1a5834d2742042c0e488a51dce3a6441f80dd05ba5aaa093c13f1d0a00f4083816b024e1b743b486e70ed619cc33b867504220144085825105fa023c0e495408423041c79b816b1e863d5c794851305b20cb45f9413f815200440ce8ee70352399c780410b8ebe1b74373876b0ce619dc0e281c305fa0d341284107815200440838e85035206d47938f00820f05ac7a1875f0dba19cc33b810710fa3ca4135824d1eae63e40e58e1c820f02a40088f012cde06acade8f4c815305ac7a1826304be3cdcaae8f16802302a47b5816b1e86057c0088ed1020a04ac428810710f203ac7928f371e5263e44a44107820a011c7b5816b1e86057c01b86730cea212c42888551062103ca1884131ed21024288813f06560cc45f88f28802302a47b5816b1e86057c01b8673009e041c08588a910a2084410d8e99008a20b443b82331e2e5adc0958ee70206004410a8219057a3a141528f37160608bc1ac86bb1e5d0af633b8675007a6052119c0a91ed6557479b964d0e723dd210dc10b10a205ac7a196b7039e3b9a108c0df01d23a640e48f00821702a47b58879021603ac06f8f251e6e3a64794812f84d60bbc959410b806e02a47b5810702d63d0c0af899710610426b708e84820f103c20f84131e5a3dba054c1091dce041c0b58f4302be04ac426886f01523c040858f3701ce0792085c16b02123b9c0838f4302be04ac42983cf02163cca054c1091dce041c0b58f4302be04ac42983cf02163ccc0978f1702123b9c083816b1e86057c095885110763cdc1088e85054a02a2108cf37025e3c5c07e81091dce041c0b58f4302be04ac42983cf10a2212c08584bd006e1b74339821b159e265c5818b012ec2503c9cb8233042211ec74c8087267a005c7b880dd15fa111457c88310afa13f41f383c10849086e0978f1702123b9c083816b1e86057c0958853079e214443c810b0ce60a7410d953b1e522c0c1198f750fca0b545f8423382d63d0c0af9716825f0424773810702d63d0c0af812b10a60f3c085964d1eea1ecc1ae40a98116038c054410982123c040978e85046605ac7a1815f0ebe1dac15e8e9903860d347ab8abb1a810af608481c51e0108ce06c81c51d3104be0848f0101fa5d347b8971d15f2544c27e8b071ede16dc32f8afe821305ac7a1815f0212038406d8e851d3200f402681d32a3e3dcc76894152a5d04260b58f4302be04240f2410b8ce6094c1338f75086e1ae2084c16b1e8639d4335887110e6226c0048f1702d63d0caae8f3704c6057c01b86730cee19d4b268223277608847ba829d1e52020cac6830b1ed20b6c20384a91d31002643888a710de21dc426815f006e097c097812b06ba0d5c0048011021604243c48775105e085410c88d90dfa24ac1e9416b84664fc415e8c1d1e6e05ac7808c6b01ce12fc1668c1d1eea1cdc79b42cd8dba1b9c339827b1f9e10dc16683632712157417d89a713363ca411689909dfb1becaeb44bf81f203cc7428e99097e0224054416b82d6399e3af86dd1eae071c70e4c1d983a3c8c635c16b057a06a40d68e852e9a3dc260ec16b0466213460e8e85007a02441d88f0102ba04ac08181051126013c7684c1d983a08ccb148f1707623c040ae957705523d4a60ec0e11e4505ae60e8f0104664fc4773816b1d0a067463583b11e6d31ae07184bf2d213076773816b1d0a08cc9f8815d2b8e3bf425f8c1d1e9905ae7738e6707623cdc0b58c6b1dfb041c119884d033e04aa0b5c177057a03e401e823310ee05840aa8f6f1da210d49d1816b1e5209cc78b83ad1e9a0a8ca9d4e679dce041c119884d1e0259bc0ae812a983b0eac79b42bd857a307479b4c6b875a3d3225fc677053a0a94aad8f16857b0af479143cb8ca231aa15ecf211d320af47428089046621dc1e58f291e4a01247338f6b27e200dc0ae8efd03523c5c10b8255105e21c442180c3097e079a15ec3ab0cee0af478b83cb1e5208cc43b884d1e9a54ec14e900301223b9c083819f025605747914f218466213402683b11e0205747a5803d011e224c0818f211e9a06ac0954f4b87963ca411988772c523c5c7428f4b1ea70eac7a64f4b855254ea792cf6b0cee03ac06f80e51e6e3a6474282bd1e4a3c5c14e953a8797399c7b5826d25660f2c07580df1e6e0bbc74c4e67881e399a1e5c3cb13160d0c76881551e9600dc418885b1ece3cf639d8f368797))) (q (q (ReplayFast.packedGroup 6 0x42c77396071ede000c20f8f6b26fe3b3a001c0111d6a042c7739607045e3a6405481e30146000c7b5864f2e9a3dcc7428ee510864ff49bf81268007004475a810b1dce581c05484bd00223ad41178e9901b63dbc10d8ed102ea004475a822f1d320604483813f10aa000c09e418180223ad40c08eaa827f01143398677120e243441f88551062050409e82530656002c12680c104523ca2085c0a90146042c327864d1ed603a409f81811e860044b1b8eb483033dbc7b5841f0146188c0088eb50f6a156c9bf8ed102eb061c39a8f74827f028c311890a8217004475a937f1ee6042c05481e31da2084442f8911024f3dcc76894151ede028c31186730cce3b3c2ad87ab0f6a1ec47a187851ee9042e05480a30c46004475a86592d623dac08580e92e0902a6008813f1d69028e05180111d6a19cc33a80a90af20bec1ac858d1dce049c780817102ea18540e681cb081a3a647688f69011a04340c2886110c6216442296af2d7a3dbc7b584350add05d605186110151049e0088eb5024e05d47b78165014602a41ac858d1dce0bec2bc8611030225147b4851916b2558c323808701163dacb468e84830306049ea840f02ea3dbc05180a906b2163477386730cea3dac323821f0c2a103421d4175814602a40088eb502ea18442b7843505f619cc21c8f752c9258c21accf7106b23c0432180111d6a02a43b486e50b360bec01f86770cea268c9b8435980220f0475a42fb81521b943b482fb1ee2166c1ac97271e010d660088eb50362599474242fb8302004475a875f0eae0becb5895cc85f7028c054858d1dce0bec0c0875f0ce61d5c013968d1d0a065c0d18f011e9a0eb49ea87cb0c2a564435c42fb8152028c0088eb50ce619d47b582fb1e020f3c2c68ee7039618540e686111da2103474c810d1ed25af442188592d5e0d621e7c0111d6a0bec78083c181521b9408c42fb8152004475a86e50ed21b5417d8f710b36120c0d881152b5e3a1217dcf6b0152028c0088eb50b1a3b9cb2482fb06b354e47b742fb8302004475a854d083e5184093821f82ca04340c38107283a597a0c3c6730cea144428c96ff1ed106060c38f01030233bc0088eb52c92192417d4181830e3c0405480a303023da4308856d1ede63b41ac80a30152163477380111d6a4dfc7688519169237dc0cb8647043e3a147b5847b0bb50d667b780111d6a00fc37287690cee19d47b8859b0c7a2a149b84181830e3c0405480a3128a590c21684291ede3dd47b586470301061e1ac80a9078215e405186730cea18540e681c7039618442068e991dce3d5c7688f69011a04341e78f4d06de061c430886310b22114b5796bd1ede5b647b543cf81463d5c0e68e9901621b7437383af1e6e0bf440782dd03d631021e0c35919de0e3e40880b086b302a430b80a2815321fc05442fb9ede10d4b4741818ce6598a054c181016202a440781eb169902a60c080b10152004475a82fb101e0d6477396071ede004475a87b51d550d660f5876b0eae060c9b08d6a85f70bec054859f02d62d4a0c0c0b127b602c40c083590ce63dd4408963086b3004475a867306b24fa41c78f2926fe3d0c76898f90662204458a435980223ad43af87690ce61d5c7b787cd26fe52847688437085a3dac7b485470c8a14645ac418180223ad40c0963728b90bee2ea8f70843700449bf8eb4830302a405180111d6a19ccb19821b1ede10e49f486b9271a3d0c1c7825304ea3cdc7948f1703fe060474c82db024e0b560ac83311d960d6c44188a88303004475a8e651dce06040ea8ed102b20cc4b74421bac6602a405180111d6a1d7c33987570a9a1f34a508437085a3dac322821b1d323994773818326fe3da42a6875f0ed21b9c3b58ed10a8e14649f18d7284371d7c36e86e50ed202f425a862126fe151a054c0a91ee2175457e80a91ee2086c10f8f01059b0044b358eb4843f544c0f1821f1d0a592c119c47b2ec1087e0088eb5032e3b3210dc0111d6a1d7c3ab8e032c6e07ac67795390f9902a6054972f015238220b5c6d52c3d02a636a859f2c3d028e37287691ee6028c7b8859501523b9c2bd816b1d0a06943148b6082d73dcc0518f7101523b9c2bd86e50ed216540088eb5007e1d7c36a86730cee19d40b5804d011e503cb7080332a26120c0898ed1282a086c2a584292cc1086e7108b570b7e38920b5c0111d6a4dfc0f080a98dca1da405185951ee6004475a875f0dba045411780a91d0a5894048804f00a6640c0c98ed109764f9ca0a940b152902a60088eb5045e028405486e50daa028c2458e991ee23dcc36e8f6b096e61a431384971b1502a60088eb5045e3a6406c80a31ee23dcc05480fd01fe3c0479b862b03623b94420883f27e221b425f81e702c63d0a054c0a9086a1b9436a80a30142122c27140a981463dc47b980111d6a1d7c3b48f6f043e1894bbb937f1e0215140d88b588147028c7b980111d6a59ac31b8f0081473dcc054816b1ede087c0088eb50ebe1da43b58757014615e4c15974d1d0a08bc10d8e98845f0134732421f8a22145410ac2151ed1086e7b986730cea086cb9c8dcd081a126c7b4421b9ee6123c77289230be5085633986753091028e0b58f6f01523dcc0088eb50ebe1da433b937f0baa08547688ecf0a8a544c7428047282a056c0838a9716b238a45ed890d0146) (ReplayFast.packedGroup 6 0x167c06f84bd0dca1b5433a84891cf20f740448461015610c441e8f0711e618e426640a98c7e1b941f286dd017a12f425a80a90b3e1da4372817f0b3604245a28e97167904262d78b3a8153104c06f8358810f1b543ab87ed1689004600181090022021c08c810a810f3b8405e875f0dba1b9433a87571cf24d640d293bd1e123c1c51f881d2c6e3c1425a8f032e023bec3e784951e1e1edc08a4011821202f400186dd0dca19d4043821b277a28fc40e84b5078202a4b80937f02e2188c3288211002207a20b8c87f01621d7c3ab96370f9a59549ed40a9800602f410d881d01520f043728a3f0dba12d4021875f0ed21dac3b2875702e2087c328838f28d201bcb23421f800628fc9de83cb033a3a2c744821f1d1d0f2e0018a3f277a3ae47608ebb043f125410f438f871e086c51f93bd075e072c1c7875f0ce61d5c1d687cd0d6a59c4b2a819d19de3a2c744862d1d1d0f0640e93bd0ebe1da42a081cb0a8d0e3e1c7819f033a3a021c7ce7703463ac20b8ce87033a3ada054c003043628fc77580bd0dba1b9425a8ee9092a02a40b89646843f145431681e882e33ba43728003147e1b7425a8eeb277a3bb4021875f0ed21dac3b2875700de51a40b881cb0a823bcc28a81e882e318b40e58ef281533ba49de8eed0ebe1da433986752e024dfc77a85471d8e14646e786a11ba1021e05e80030dba1b943398119010e109c7a0861b096d021e00181090232021c10f8f78810f042404380030cea5a149de87690dca166c08c86dd017a12d40b8875f042a116405480df0826072c2a382290c46133447888ef10b220fcb5e96971dda3b1c00596ae84531d7c36e87ff0c41021e001811902e219d404393bd2d0a0e3c1148459042a000a114c7690ebe15043b5875730561b9436e80bd096a0f047bc8f7b04524d249fa43c187823e0c7c385150af6372a1e0c0df2d7a212447993f52da2189c7c7438f8ed21d7c2a086e50dba02f425a8eed1dd23bac77785150c4e19846e64359aea25af217dc003059b19d4b4240879de63dfc08c8f890826037c3b587570ebe1da4c1586e50dba02f425a81710cea4ef4b428f911f2a18e4114884911e6133422c80868453037caa740879f2a3e247c886390cc2021a0b8c1190ce6123c21380110ce6123c2138675059a0f84054c1191dd603d43af875708fe3e1c0d381a11ea23ae49de817101523e2c21982290f9a2e12054cf830f621a7c7bc875f0ed21d5c1d681cb0f9e3b542a380a8859b19cc2478427092a087e774821508fe3df40d381a11e9e3adc0b8821f2c8d08a613d96d72935087e2198f810266009c9dc87391e71085633a83e082eb0cbcb7541198cea10bc7344109817a000c36e86e50ce6042408c8175042a024455984b7084e00443af8215030a1da433980030dba1b9405e8091156612dc213854b030e5ca4a898043043e19cc0018427277a084210fc6dd0dca02f425b87690b2a1d7c5368dcb1baa16cc75e8f951f0e3b644ab885b045621144028f611aba4e2c1d180b0842b000c10a821bad46591a10cc0b10ebe1da433984270a96502ca039408842b02f400186dd0dca19cc51f84b7084e0854008c0111f1212547bf421580064ef433984270ed21d7c2a081c3042207a43af86dd100a0e3a0f4c0030b3e373474b81e88423084476d41e98dce1dac6ea81e907220e2c1c08d5c8423084428a85171da508467bd851b1dad07a63398dcf1ba2375437c87770fce25dc49895c082eb046408480bd00061d7c36e86e50ed219cc7868ea502ea12dc7828427092e3c0c9de8f072cfa150428a86671b99061e33a809108fe536cb7e4185809e046c15e41758cea10bc51f83dd1e1211dc0ba4119800604640c0c42f2c8d05d60db8e788233071c08c413f8cea1944b23970100de5a8c15e811b1dba1cd476a41278cea5c0208cc0030217042cb2341158ce637ac3508de8821710cc78787351e09042600180a3822a028a054c5191c61028eb2380810265021e6c585b11bb1004624b849b1ef1000e05480031dce0044b038eb48007021c74c80a900063dc405186230212195432996431e023dac7b4819b02165af2084c003010e3a640548f710146188c33986751ee60b34780819b021210d408c848f0936206a08cc0db2a9e042e41f810a8213000c16686650145021e05480031ee2028c31180111d6a01347328ee70232021c76881091ee619547808157024e3a14c348836824f046436a80030dca120cb704109824e000c36a86e50232120c02680111d6a39947738f71034a0422093c0031ee201340088eb51cca3b9c2bd86d50dca046424187690b365b84c348b2c810f04647b5804d00223ad47328ee70152000c7b880a30c4600fc08981d511263dcc043808f1d0a61a40d280e5015620f447996d11ed210ac56241198152028c3af86dd0ca620147b980b10ff23d5a085c86d03d102a60018f7100223ad408c81151dce02a40cd821881533dbc001876900223ad49bf8ed10152049c3728119022a166c77381031d9e3dc4051875f02163c0432b8f730a8a55ea093c5110a320852085c15b0146188c339813d2832217c07389111e6e156c3d597070215046600881351d6902a600180a90cd2028a085d63b1ee902a600186d50dca120c7b880111d6a1d5c08c87ed1b2d000e051800307963c02001c0111d6a)) (q (ReplayFast.packedGroup 6 0x12542498e9303a63b02055c0a9000628fc55e808b024e04b4108801102ca19d401b882f10e202acb42812b800628fc0c040ab802206a40f74001842200440b28355000628fc02186752c8e0f84037808108fe5a1c085882d00ce4fc447984cd1ef23a2410a812b1dd606a4055821700023a6c28c951f1da908560cb96f0821700e401a810a8423087c084965c83d3035c1089687011e5bf2093c003103a004400180a9147e3e2c074968102ca2af47c0804b024e3a4401a80a32825049e00182cd0151022e00180a90cea049c04581e92d0a3a420f4c0030152049c0458a3f0cea0f8423f81818e6a3a22093c12704ca099c1308f312aba3c52093cf4904c6097c79f955d1e3d022e04580110436000c0548a3f157a049c051801101c200d4001881d03023e02051c011000606a40cb8ec301463bd20c0c04b2825049e3af87570f9e02a40938011000658ec0cb8a3f2c8e020409fc73502573ae49cd8eea824f00443af87570f9e06a4b1d408b8022086c00180a9147e2af4b4081272cf2022c7a3812b103a3dea095c267002206a407080350006012cac68839006a20b4426867507c2045622c80ab001604aa045c011000602a451f9681024e59e40d4967b01c200d43af87570f9e086c55e80430ed219cc3238f450f6e099c045812d1ef2012cac6882d107221340c0854f027e591c74d806f0106547c08a854713be38da0c0d57903a23b52096c81d0005022e00881a9000602a451f80e12d42022c40e8f788117022c01a86752b1a20e404380aa824f004407080350436000c0548a3f0cea591c1f0881d010211649cd96a10116065c0558839024e56347bd86471ef1049e08182672d3902a600181810151046633986772c523c4478c824d0a320d0c764410b9cf658a473e40a9800619d436a80a90dca57a2081c26704c23d14b148f1a815300440018119015203a407382111f0e3e0c79d808f27723d440d9812702063ae427e8af882070464a079513025e3e1c37287690ce608bc2cd881d13be0d62054c01100060464b22867307962af41e7821508b2591c40e806f015207a47c98f971f163e0476184fd169e040c08583eb030a133477a88f1109e5682081c4fd025a242408182bd1de90d665be8b4f0b562d920f4c3cb03d202a600183cf2c8e01f4037881d0796046400880432c4e02a41ac83d39dde065475e4359833606b475040a987ba5a643b48abd2c8a1d7c33981852e3a151cb2e951301520f4c1ac85c51c6638e454e86a50d465c6a054c3dd1d3e06b405443dd9f1e06b475d43d38ebe1d5cb2c87c91bf90f3e09b973100050f2e093800287835d24185421f8096012479540a981523df210dc16502c63d1a10cc25325663c42108c0e92d3505c677a8f8b1dba042cc0141158ebe1dac33986772d49042e7c996a91f01021e22c83e08023004400180870302042a043c0030ebe19cc3ab93bd043605c40438433022a2e12043d3bd010e1b74a30875f0dca1da43b58757103a07240e281cd0ffe152c108982b096255ac10c98fb321905c6001821b043e4ef43af86dd0dca1da433a8e970ca22014058812728c20f8440e946b0a8205c210fd3bd0ed21b94b9386d50eae1fb4093875f0dba1b943b49461010e07340e48805043e152c0588171896205c21c7c7352c5d0d667c387351f2d049633b8675009a023c01987690ed607240e281248453202469e421f8ebe1da43398f410392151210dc181000505c633988bb101223b47c88f990f621a8473640879d3a1cd474d40118022021c0019647085e19cc24784270cea5c040b893bd03d31d7c3ab87c92c7505c67c584951f01021e00880870006060400186752e0202f436e86e5103a12d47c0867302e1021e00880bd00061b74372867307ca021c0938181096a3e2c0b8cb410d422cfa09fc67509fa0f847c3845908fe085c7444115a9421f32084c3431315021e00884bd0dca0f9436e80bd096a021c00186752e0219cc5a08b3f0d423c3a043c0870dca0f9436e80bd097a12d400880030212045409f817103d21b943b497270c1608a20f4cb39027e1b943b497270396188432a80a882e31d7c3b481cb277a151a09fd3bd1f2a0f943af87691f1e150428a8b38822b03d43af86dd277a11fc0938b290176544c5a281150ca22014a3080b1100e2d0a08ac4cb167904260018011010e1b941f286dd017a12f425a8109277a071c3af87690a82070c1088b388213000c1f286e50dba02f425e84b5133a010ca3181150ebe02f43b48757133a1dac021876528d219d41f09701277a2cdc22c81cb0a822ce408485510f922d0a08ac3e50ebe1da433a93bd0226151c59c8211015219441f08b37167a11642a78109aad23a2a054cf8f0a323b62044c4e70a19021e1f284130022000c05480890b3e1b941f286dd017a12f425a80030daa19cc33a8b3f1682021c24483dd165210cc23086a11d21021e001859f0dca0f9436e80bd097a12d43b481090b362cec04381151679021e2cf85a5010d04562cf87690dca166c59d867316822cfc33a83e12e022cdc77a85ab0d462d14b9e8b4282131b941f286dd017a12d4001875f0ed25ca40c29513168a04240938547166e2ce42db8211167a04fc28c94612c763e4a084d3bd0005022637286dd017a12f425a8ee101122674b1293bd1d4a3c1c27e8b368113) (q (ReplayFast.packedGroup 6 0x1de42d593d72f4501d6a9897bb077101ce13f838d2fc202fca194071a0f20b6c8e040438dd6121a00dc4470781001e0038a1905a628844098817142257cc5004007800e280440c801b142100f63be87970fde1b4c3ff401f835206547eb401d850e4f8200dc2bd0f2e1df43ef80070fba01cc00d801d00ea01dca7b87fd0ffe1ae436e94290f920ca48ff856e803308b4349400784320064b9e82d300e2007c03a8077000e2a4452a879728aa1ff453484dd150e101c35c84c10d422b0498c83eb14f5001e10c80192e7a0b4c003807100ea010c4ee8a65135a06044e18317060a00f20c0c13f0031010e10c80192e7a1df4003807500ee32143cb94550ffa1ae43e4854d29ee17740c0804313924b0c4e9418194a24b0c537404380ea01dc00c8c850f2e1ff435c80712e7a515426e821900861c7c16f8a59153e0f540c042df89d200643cb82192e7a1df403a80770d721f24560854d29ee17749618a571666297210cc01905a601cc038807500ee57cc4a14019940e001c4e38019142100f601e8043043100664f88019057b0b4c5104019884a0f5437d8459000e01c401e8019003a010c03a80770d7e0af430c860301aa1374a65824b0d56318c7bb903f21264c34932892b141a116c16f9736857b01d403b86bf07aa01cc2b98043057a27dc2a8930e884b3214039807100ea01dc35f94f90ae658fc15e89eb13f627dc2e7932e87971f6436842d3800e271c16983ca87bb439c80581a923890f2e4048a1885a70f2c408880d000e01c403a8317073604fc38387f3155a33bc169859f0b9e172c33686f1051e297c4d58aa3149e11040c1874e8797204440683dd079626c21eec3051402284401e80432e7a281c4f88995043227aa1e5c39b2fcd0f063848486859b118494841738b22064a09fc77d2a29001e1e08006807f48bc1ce40079432281c09f8173136227c41cb82cd0efa1fbc38289eb07aa001c0398071007e00f4021807500ee58fc05390211f7a20440d58a0103f23fba09fc9e7027e286217dc151069104fe09f89e3059a1df4039801b0032007c03a80772a1250a435c93370796061c3b685312efa15bcbc99477032504fe17d813f13622864003870f07421e3c166877d0fde1c1421287fb102217741ee889714010f7614183dd116627c400387d7140e27ac23289fa87bb001c039807100ea01dc1ee4425800e01cc038807500ee26049a583dd9c8e58fa17dc13f0656006c00e8329140e0e2c166800707ba27ac17d89c12e7a20444de42fb93e21dec33680070f1e0a0c9c084e914320bec4fd43dd8716001c38789f1059a01cc038807500ee28643be83dd12562214631963f13620a0c1f3c7372fc10f764f8877b0cda0c6c00383a10f1e0b343eb933b26de23643fd971329c6139c27485dd02fe26e4be789ba827f04fc50c43cf8e064cca1e5d589048e1f1caac43c19012001a1acc78f27010bee382803d0086112c2e6848a859b28444068006857b1aac50341ef83de122a117d0cd1fe606748ba4173872a05ca003c0072726288210fd0cf307a45da10dc5c50d8108661ea80a720190846a2b921683df111c2704007800e28820f4cfb9218e065c859400783d201cc00f80772a16001c5458a4514561f6c18d98b30aee2a0ca3c94830c2e29ec3fe85dd0c3e29fc2a98a87081229a427583eb095e4bd2003c00703de62cc67741ef800e62cc0f54007aa1601cc03b86230aee001c10c8211043624a451381ef1b3628d20f7c5e509ce15540f7421b89ce1554a858a410bca1ff452681efae4a07ba108c21128f22922108d50b1252084210cc61f2905001ea858a3900e601c400d801f00ea01dca4188b70ffa1e840038ab70812054c54d854f0c3e29cc1f5926722c60cdc97a4211a8f228ba0f7ca331252292a0f4ca212a4e2884a8582950e5201cc038807500ee1ff49a2800726cd078e3bd947e830f562412387c70691060626098e082e70c34bf341718ac2542209fc39b05161c1c1694067877e019c46b957107d9005633c8015295104ee0789892825f09bc2169572825b0f040f6412b83120c9cbc6412785b60c2a092d3c52a0a092208cd3f703c9042ec868b4c820712f433040a98bb663642ea40a39c122d4cb974061807a049202ec75f0ed2151c2149656802301740308010811719cc33a970a8023004409e4087877e0fb202fd82d0275004642d88d107d9000e20b88308003000c9de80030cea5c0400180a90cea5a14000808b0146021c000801104c2022c12982650216017c0848102821758a478941038ce619dc12582d713160cac09796291d4e39ec7648e952c3a4d6cb4440a3ac523c42008c0870002022c00180a9147e0044b408ec32c52017c00880031e22086478f898b05ae097419583431e7e3b7409796891d3a216c9fd88451dea58740c38e90810f00040458003015228fc00886752d0a58a40b9881d1e224e6c4c58343010e040cb408e91014605c2081d6291e22262c1a1805f04a609840818e7b02323b2477186470157065ca0c40879f26098478e4001800602a451f80011f061cd47c94001800602a451f801103c659040018675010e000c0548a3f002207a40548003147e2af40458127025a0004108801102ca0d5405582fb021604ac41693f1042a04fc75b81311dd104fe51f818102e604fa0c0ceb91d42) (ReplayFast.packedGroup 6 0x28da02dc779007600dc02d40898dfa202455f405b811217144d4405994161bf455f87b500ab1c9c9f6400594161bf40fd86fb00aa2afc3bb8681126623ec00286f91511001637d86fd157e1a0449988fb11c624ac47e87770c4600d401d8a890b8211ac4cd86c70009015e3cd981280ab07ec50584d70bfa1cbc37d86811266238c2d788fb125623f43bb8623006a00ec250846b13361b1c4f7800580aa015c02d8059007600dcc6b850d0ab61d1c48680050d421a1a250c59f0b8229e453e85610f364f642fd95eb09421982397c6fb0d0224ac47e8a0b31c61ddc37d8681126623ec37c8a290eee1bec340893311f61be43c58a670eee1bec340893311f61be447185af006a00ec53e898d08ce12f4397498d8b8e267a2d7c035007611042d7846a8f171ddc37d8681126623ec37c89cd0eee282c01c96a68df300ec01b86f88bfb135c3bb86fb0d0224cc47188fb125623f401d80370bfa27bc37cc5c1011117f62fe83630c4627bc02a805700b6016401a803b0b8211ac4cd98d70d8e15342ad87d1121a1a7c00286868bfb1d1c3c587910bfa2a3c2e098268bfb00ec30395f914d629e42e0866a8a17089ca2341fb94161bf450781fb142d135e37e8a1683f700ec01b86f90eee1a0449988fb134227a44f7899d03f615342b0850b09ca139cc088a9283f71be43bb8681126623ec2fe899d125623f40fd84d703f219a22fec99d0b9227e20fdca0b131a07ec3e8973b0d7209bc4c789d12bc617f44e798e31395263e3e8869f2e7622b44c78a312bc617f451698e31449263e3ce87cd0eb6511a4c6ca0b00da263435c977b0fa20d8c4c741fb86d20d9c0fd89230cd126762d5899c934f17ec33149a1a726202450f47b590122b0a37eca0f140a04fcb9e87b50df61bf44da47b59356269c01a8039135a26843da899e935b27e401a803b29fe237c492867e93575cf44f449a7827e5cf43be85cb2bbe1fc4377838b072e26bc4f489930072279414182b111122494502867f807200ec350867e93471e5cb8f48678996119a432c86709d223dcc1347418e861d0401a8037030606fcb288864933b13a4c13493b8e121f8422585c92a7a24ea4cdc03500765f7a340c03900761ddc34048e98f220fac38b85eb088613ac474849c9237056c0b090a8800f001c48d422b800e08aa4cac0072e2913d600384f49323001cc78496f800e5faa4b4c0072bf9225600388948643001c1904949800e4dc24a2c0072f05250e00397b29277001cbfd4923800e4e42489c0071225244600396c49217001c9c24909800e58aa479c00726c923c600394fa91df001caa248d7800e547245dc00716c522be00394649153001ca4241fb800e07ea452c00728cd2286003945a9137001ca314897800e5032449c0071b49220e003935690ff001c457487d800e25a243cc0072745117e003939e88bb001c4b74033800e00ca042c00701090b3638e883a854f0a9c166929f08be4a4a166c46305990a9e80a901108ba4032151c2a705463e7243bc2a705463ffa431d27924ee125483f48618822019a42ccc11074a0e8c68448538eee4df2428c1f328a5213e27984ed0819212e003843527811abe3d086ae90931e6cae9412781ba049a00ac26100290b5612c82d49083202470d46c98f1a1b2241ec6fb30751b3e36286ce90771e34bb7481b8fb263a2403c779267d0e3e25e838e900b1834af047f58eea53aa3f2c4472ca51f3e3bd98e68f6f1becaab47b58df65bba3c4c39f1c550bbe37d97be810f104404342d388560b4a09dc2ef02751e1627787f48ecb1c3c709432381b258720a7c323029d08ee187823b05ed1d463bd8e608e3f1f6cbf246d18fb23d7235dc7d92fb91ade38688a0898f1c4426346a58b5a6242351c7d9306111963ec84648cd71bd4c1240fb800e10e413c80fa8a370554082851b001e59ca32bc271076918e61c98b088c0710042bd45cd90122aa22dbc817159910f63be806b00a6013c03787530eb210f225ac6d30db212d22d2c053009e13b4ba245918c72482a2bfc4992bb2318a2bec94d28ea1ada2bdc0070642152229ec007271114de00396ec86f7364c5b840c389d21e3c38783a12f2a1d44aee898127a61fec2bf837a8013057c07081a900124eba05fc0bf1702394c2d88dba817f02fc2e385af16cd003e42288d10186003c1f64343882a012c0748647088a5092084c007068609b40b6810900a207742bd8249049a4f143cc811d02a614f429b876f1b020ca4358829529e115ee084834302da09b40168209068a054c29b876e80f701f403d86bc8abb1e1c38883eb0d4e1a1c49d849c8aaf0d24a83834c8aab034c39594aa8a2f4bdc848849525f9144e0b1863703d9143eaff96e0842b038410a4507806e00d47d8435b84b20cc41ad96e70281133616e82db24c112fe844907d05b24242257c22d24bd122e186950505ee4e54ba542ad8dee09fc18282ac890f00ac017819288ef03ccac1446181ba038c7d5445b800e1d8c3b699030fea00ca222c0392a5110ee0ad813c884f132c2608d60884b40ecbdd929085a31df434f86a10f921e6464c42cb8a1e1d0428342218e0e0b2c168820304410f060038085122609e43e542df800e013ca1142d38a62584c0178408857b0cbcb444219a5fa40d422f92f0830342641709268817f2cc42d98da280ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156434281cd038a1672342c36d1376223415192232012452c924927b21ca41fc4e2803901b2011c082815b04aa0cdc2a794908ab3072c0e1859c85bf04fc3be87ef0da658141da8363139e22341dc966b06d20d9c32b947300ea1eac1f181f50a7a26dc16f805329ea156402682a28ab349dc8a5924924f6439493a92810a321a142ac49e1874230324efc77d28e626b2151c2a305ba27748a182a51f9927764088c14939f22341b689ce85470a8c83d82a51f45275e069961693a71cdc95049d186da223491a89cf871a0ccc57849cd86d20d9c29e89cbadae5b4c0c996008caf04fc11283670cad26361c6898c939327244e583eb1a5a0e8471749cb9a3e0e846f349c99a760e8472f49c7a5b20dbc8cf49c598f233441d089c3902235aa4e0c79b30e61f224dfc6db0da63bda4dec77d2a121e741b19429294e03ec027888891fb2e2c1d28bae911b223447e49bb9376360c69f839f18bd26ee4dd8c17074a341a4ddc3a30742303a4dcc9b925be18dc8ef49b98c66192c8f249b7849e21e43cc86b12c5a1a5a4dac79d06c603ea4d8d60b044a0c3c17c49a1827e26845dd89b1016a0e5c50a83a5171a175c0c885d2934304fc5e589a1176254242a689b5179e04fc4088bca936b26845d887fd2c0a2f343938bc5098a61b4a7c8bc911d22f1a4d0c3a1073e26824d8c13f177626bc5d8433b8f1e0cea4d7c77d321526b62e987f09357064444a49a9902202d24d0cbcf27262e324cfc6370c5e47b22d1c82510d2168a4cec64d0c22174a4cdcaf9014e2e724c9c02f00620ca24c7d6d32dae064a2d1c0a70e06168a4c6c2830e060f2a4bdd4b90b96322cc798c9285ab0e5c6b741ff83fe0b52486cbf5045a31ca47ecbb9073e2e4a446c3a307422e22444c349030e09bc35c4867af125b7a40fd50f21f91beeb3f81d68bf7158404487cc8b53082c376445d898a23a2107c61512d102d62fd87df072e33a467c80b50cfe32c466884410b52083c38386fb175a302c2eb817f2f962c2448c8827079d083e3ef80b519a219fc658839719f217ec67487ef10ce1d6c5d6845d2a6e083c0bf82ee8df71f7c05a8cd10cfe32c41cb8cf90db6207c37d48678fbe02d433f8cb10bf633a466885a909d211041cb8cf90fde1df45848d03079e237c49288f716d902d61cb87df19e602d465894730efa1ed205ac7df19e617ec1cb84591032174c05a46fb8e261bec33685fb0fbe33a4bda86bb1a0609fc09f8bac90cb0c9c0c48382900b43240d78fba900706d47f4478b8f16092207dc0fb07691e2e136826f0f951d1e1ea947d1ec51d0640c8bee8bf71d1c1cb87410fbe1e2c58485c319e633e4c8285cb0bf602d4bc88cdc8f171f7c401878b1611200ea8d87b59032340a3c5c7410e8e16d4265862308b21f7c5d68cf9014e0f543bd846711be249447b95c318c607dca868d0319fe33743be879906a64d5426d873708491d1e3ef8cd08e831f7c658839728d91cbe50985848ae30f2c3a697f488670204a6c429382fe6332120c5710dd6220c1209774848f091c14943c788660f1c1ef433386660e841d28bf48dfb00d40718830820f056c20a8519020d10ee0ad855b283a10ea37cc66f07d6200a1a9c805269d0c062bf94c125850a5e14b8ce30602268c67d43019026206467e8c8519d90a5e14b8cfb103233b4665892931a6320a14bc7271976110c38595f319da205c67e813f174e2c0ca90818300bf246448e93d30e3d003612b959910860304005800d00bd0a4e391976d07fe034c180829705260c84019814b06a51b161d1952a8d0f11042d885808d03060ca6b40fb8efa50f43e680fb076d0aa681b82a9247519fe1cb86948bff605cbf445fd8b56110c03b97e90d8a5dc22e0c0cb03ea077a2d7d83f26da0344190450db03e0c82236d35b2dc911ae4a681832ee10dc60fa81f101090b2e3ec94ec855b11241e641fb806a00e401d803721b23ecc23f90d68383282c00281c1071607ec1ca82cb154e26fc37b8371055a28ea1b8c03b006a00e401b83630f3a0c7c4aa960b069a4dfc86c8fb321ae11fc2ed42ad937e00e44088ac9272658144ec8727055a09fc1168a7511122214a6293dd154a1a4cc378a9c8597205c4ff41fb93ca264c50581c103f6285c1c582cb02fe060c1b887d50cde00dc4ff89f9089622444fa89ef0f221de4273981b2a650dc601a803b006e0c641b8831b13c20d8c3ce834d26fe44447dd847f22190b2e01a8037037e21ac4bd89ff08d60b2c3a1846c88d70a1c4e2880b2726287a165c035006e385a0fdc9ff1416070416581fb14090b2e52d881714c107061c5813f072e11ac0e0838b00722a04529899f136e290c14182b1111a238c28641c193ca04fc01a8039007600dc4f48993135e27fc9bd828311ee0ac4165888d10d2238c0e0864708cd11ae3be947b13f227bc4c9846b13c907ee0fd95d50a1b00d401d886689af03e426e44a192ea1f9a235c035006e060c3a08865037d07ee378867e83ef1decb99405983e607dc042400594161bf40028059155d02260fc860929460224333405980b2001440495f315610226269853c80b71e741b187cd0eb61f440fc942d307e242c333405994161bf455f8059153253e43da4059941601645388a890dfa2afc0448ac300b623e447a893d04fa1a4cc208aa10bfe520c4eb822d2b16) (ReplayFast.packedGroup 6 0x4c4a39978b00ea19443e7860b0a062c223e7c7f70efa1fc415486510bba084c0989509027e51ccbc5817f00ea167c302850315ee2bf438d883b0f9e2d223fbc60905511f3ea808825130e20ec3fd878f18f5179e0da81af21a10aa63be87ef0552179c10987f128e602242e9467d838a0ee232bc4d509a602122f3c6d90da6013402984ba8a3314642f185e719a5146666f85ed19a913263bd8cf885531df409f821306ce089403a94732f16132428c82a88b172b4c56d8ad515ae2b44387878f0b310aa696482a9159d1466264877d28e604fcbc58213026201d4975911289931df4a39813f13be5e2c3f786d3290e084c3f8813100ea132428c866680e7315c6d38be11a720c140394519ac06588ca15850315fa2c242f685ef1671140e2818fed23b606d48644503903e06ac40244c983f2277a1a2c64b0c924c92193c4c11865084e3be94730fe2174c1098651076d084e3be87f10fa2084c21b94732bb6174a109c7d10efa1f343cc938d076903ee59784c11679033e3bd867c80eb1df4a39813f00ea1fbc36996050db61fc410985d33072033c6688cf319622c2464f8bad19f20f5473580a709964084c329024819f1df43f786db0fe251cc10985d33072033c07d8811192a0e8463f4311a05644240d491e481f704fc3be879d06c650a44de80fb04f201a418b421383f221dc067877d0fde1b4cb0286db0db251cc1db836706d2084c2c58c79191e27cc66883a52c120e041c2832717f5084e10988770efa1fc42e587ef0da6581436d859f28e604fc1888cab0ef619b465387d909d22e6465888630fee1fe41a24311842621dc3be87f10b9661eca39813f00ea1fbc36996050dde1b6c18883d5099202d41c087f90ec64d541808ba131ee2bf2264c50309922b3c4318af28a072e844318c9289930d0c24c98070ff2327a1a1c3d51232245c41388f7301e06d43e7431184260edc43b877d0fe2172c06787ef0dde167c09f8ba50cba325c05a87f906ce32045808ce114120e9405384e9180625cc18884c11126022465c421390ee1df43f885cb30f6195ca39813f00ea1fbc36996050db6266c1098ba519f232045808cab19c21f5c3fb87f90742029c2748499192e3ee473f8343122e0e0428195f4842704fc3be87f128e61fbc369960500ea21dc4cd85cb0db6167c336877b042632c463a8ca70fae1fdc3fc83a109d20d166458381070a0c640bf894b104a5402109c13f0efa1fc4a3987ef0da6581403a887713360edc1b483670b96188cc3d80cf0cae1b6c3d583d50686268426496f52e7e0f8c9aa83e1081e52cc3b1802b005e00c41c08345049a064c28c943904262bc489d8337237114668529105220242cc08685190875084e070803502ba06a49d48acf15fa265ca09821305dd132601a90ff24624774c0292cf02ba038456789970992084ca0949a18c46580c3278659062e26fc454840f085e10a487f91dd25a64b44966815d01c214549fc43439ffa3ee47f5902102ba573cb7a973f07c640b48119027085e0d0c812499b994633444cd87f92056193c3049025098232ca193c7630eda0c9c0c6831126aa00cc44983cd08be1f224cec763070121de3be87f12a12196c9c34863871a1a1658483a115e11976a4a8ba48b1733442acc3a118f10cce1998c7285bf01f40418316819f1df43f786d32c0a1b6ca3987f1076a0ee41b180cf05be580c32e95a30b16136c21a89d70f921d8c1c0842789e6327a16fc77d0fde1b4c1da83b906c60b7c0e2961703f2033cb028427016a327a213c81118020e9463f42df819e195c3be9473027e1fbc36d8385077201d4369960503f20b7c64f83b903f21b6c1c283b506c61b4cb0287f909e6585c4eb81cd084e48d443b92a089e720444dd4427884e355c2628d5285bf2f0c4088bbe819f0ee40fc80ce85470a8c39d8737234d0a8e8c187352311033e1da83630772195c3be9473027e01d43f786d32c0a1b6c36c89df054626fc17c961701a6033c0e281cd09b622442ce887d09e6090c20682df06de15648c19187230218cc4e4455986de136c2ac89c90e76466a2acc13f0e7621dc17fc81117590b7e3be87ef0546585c1da83b901de034c36986db05f226fc4ef80cf0db207140e6887d048622442ce84f3081a51cc1e284db0a7a103c0e4966b06c6195c09f80752c0a0b7c2ac868500961cec17f9233204a440c8ad92cf231e26845d2825d01c604140aa819d07aa51c2342c9c70c664b522acc9c90e764b5216fd27f24ee1a144e442a387721df43f889df2cd60db41da836306d20d9c32b9473027e01d43f786d32c0a1b644dd89cf05be0a8c2b7858b0ab21a144ce89d08ab304fc3be87ef0da658141da8363139e223432b947300ea156417f458bac06138a2acc77d28e604fc03a86570fde1b4cb0283b506c618cc30889d08547273c1b689bb111a01f421a842b136e0a8c2c589d10d0a18cc17fd233054a4092151c9cf06da26ec446855905fe16744e881c505461a16319927885ff16340e682a32012452c92490e520fe45fc43180d9066e055417f42df8efa1fbc369960506da0ed41b189bb13be0da41b383b90cae51cc09f80750db20b7c03e89b70d0a277c3be87ef0da658141b683b506c626ec16f807d027e273c32b947300ea1fc4b91858b2b462744317863325b51a1620789cf2cd6)) (q (ReplayFast.packedGroup 6 0x33ac336877b07aa00044738319030e0d4c9a78ced02fe6294b994187995232dcc47871126ed030eb9e81bd018600f41cb8c94818706f43be947b2e7a337c0de973d0efa280ca7c8cf301860e841d18c7f180254241b1942902a215942b3818681875cf40de803d0716084c38295df0b3e13a40c1807529f233cc14187db0dee0ddc2ff88b5196e20941c3858718fe1b2c18d80c30ef633aa109c1bd2e7a2bfa0c3c349030e084a1c3c61b0efa54241b1942902a215942b383490b820bfe028826f010906f60de94f90c0d084e13782fe837b1df401e87052bbe51ecb9e8075072e06f410994f91022327a109c3ad0756167c1c5881129f233a40c184e910220a0c37b836306ce288c644892d116622d4493882530b654042c38cc10c6e18cc36382130e7a0c141c38c0a84271e6c34f87370f92084c8e5438781a61cac309949e837b1df401e879b0e0a577c2cf947b00ea0e5c1c587dd287a20440de94f919d106f640881bd29f2327a0dec4e910221bdc34f8183070e22cc45a8931124e209443495010b0e18dc31986c7037a1cf415280cf29f233e21c3c18305061e6c3e68379125a0c641c3960510021b748ff438782ce322217fc08503ea1e6c0a8942d1152155a109c56509a214f2084c2f70212075a03ac79b007a0e5c09f877d172e1f6c03a8ba3297205c4a15856117322e5434f87cd063658dcafc8bad07421e3c5d293550cda1dec1ea8c63221a4bbc27b892a80eb04fc40894f9175900f609f877d0fe21fbc36982130b9600f45d18075269a0bfa03ac77d0fe2084c2e5803d0e2604fc5d28b9d07aa1dec4d98ba30b3e2e7c4da854f09ce54345ca81e311ea1e5434f86a111a62e9c40894c3175900f6109877d0fe2172ca398075195200f4177c811196101d61c382ef0cda1df43f882130b961fbc377859f28e601d457c8af315fe1dec1ea84cb078a25fc4088b0927261e5c56e93391ebe2bda1e2caff078a181e4088b08878b1e5c9aa933909b64b3a03ac38705de1df43f882130b9601d43f786ef0b3e51cc09f80a7078a181c1c6865d19e65dfc3cb83d52672623c306465d8efa04fca3982130fe2172c1778387014e1fbc03a83c50c0e0e34377859f099618341ea96cd19a11836141846711be236c472892526de223c1b982af0e861cdcc104607993e325464793930f2e132c1ea8bf526aa4ce418284db08490f162e583c50a0b204464a43c5814e19b42e586d90da60e3428283c507aa17ee408977e8a0b0e3414186ef0bba24bc30a8811196d0f1628284db078a4094408988e878b5e2cbdd83c524ea1cec96745058a0a4084a9697612c1d1416b7a988307c50e1e05a82130efa1fc42e59473100a02d440889af016a0bbc336877d0fe2084c2e580750fde1b6c36c86d328e604fc63f977f14062bfc3c7877b07aa029c387838711be236c492933b03ee1fec67685dd0f3222549aa978b205d0e1e38780a714061f5c2cf868b08ce32dc25e85050bba163430687fb070e33544c183191891141644a84b12f165bd481742ef8efa1fc410985cb05de204467542ef8efa1fbc369960519f1084e177877d0fde1b4c09f821317421414b028bac8a0b04fc03a870f0a0a2e743c0879b0b3217b45cf4505827e26cc5d2877d173a0c0440885ef0bda2e8c5cd85fb173d12664088ba28427084c3be87ef0db60e14177849919c233141ea877b0cda27f43be947319261f6c28289b518fa1e3c18d860726aa1e6c3cc8cd319c6139cbe081f68c0f126464982ef19c233141ea8075258a0e3457e450589321df43f786d3103d1266109877d0fde1b6c1c282ef00ea04fc3fb8607050612646648b010cba606224cc77d0fde1b4c336849915f22634b02870f19a11266336828300ea1df43f786ef0da61fc42cf84e90ef60f5423288b311f224643408505093215342ee9509290e218e3ec8af116120c6c061460788821df43f8859f192a325c64784e90ef60f54579897b079e0b4446f854d30a50bbe10980750efa51cc43182ef19521c4c30389a91915181e57a8183071a4632177c77d28e62bd443182ef2a12084c03a877d0fde1bbc36d87f10b3e51cc09f8cab1732328c63a866d0ef6181c1c28c8a8c0f1f641418183071a0c6c06185ff1962181c6504877822e58dc09b8799291d218e3be9473194d0bbe109877d28e6329c3be947305de218c57a81831915218e3be87ef0db60e12177c2ef0efa1fbc36994732c0a32c2177c77d28e60bbc402c81119510bbe03a877d0fe2167ca3985611009084e03a877d0fde1bbc36987f10b3e51cc09f817f2f16084c2a6973f2c0e0bbc32d85610c9a521c4318877194e20164028ca490ef21dc5d08ce1198a2bf41ea80a731ea408243bc94b10ee201466b494b900a330a43bc77b26be5f2a431cce919a22eb467c8cb116125f2c1a18daa85df05fc3be87ef0dde1fc42cf9473027e218c43b8ba3195233ac177803d19e50bbe336870f198e5f2c1ea82ef0d76246441386ce90ef20443be9473007a32c405a88630efa1fbc369813f10ed23de27598aa90ef05fcb028cf919a2327cbe58919318a1192431c77d0fde1b4c66f8811103f581467448058e1e20ea102c20504451fde3be94730c4626b23e7d4bf0325084e10989de8e271df4a398651827e2e62154c7130e221c3461a4213855204fc109877d0fe2) (ReplayFast.packedGroup 6 0x1f7436a80750ede264c06187050db21ac434e853d05de52bc20280ef0b2a166c25684a52f160402077c2d501dd0bbe064961685a31f743be87ed0daa1dbc36d86d90da626ec17c8209049a0ca435881232dae166c07740c38f7a1b4c334843729421a7429b865701e61014b0b94ae805f00f43be87ed0da6581438283970f921e6401780c305de0b446458cb109e70d8c32e446b807a0e5c6688d550742343a168c2ef0efa00f43f686d32c0a0eb41d58363072e04fc1f182d1084f33442ac8c8e85a3170c1688425884a0f5467c83a119011096949873726250b462e1877d0fda1c1464a8b97192e19a405382d12ec2414a1f1c03d0efa1fb4369960506c60e5c1b9c68515e50bbe3be87c90f3200f43f687052c6e0eb409f82ef06e60dd4a248af886eb5d843348cc686e70dcc2e1973486e72c0458183d50d424bca177c77d0fda1c1401e9637075a04fc65486692ec2512457a40c38efa1fb4382803d075a030c1b982ef0b7216d457a42efa3de192498040c38efa1fb43699605018600f41cb83630efa1fb438286d32c0a0f8c1ba85b905dd0dd65858b3507422c6a177c77d0fda00f41d582ef0c461c141d6837487c71df43f6803d07560bbc3828623075a0dcc2da837596fe275c26d43738efa1fb4369960501850bbe177877d0fda1c14311807309b600f4369960506c600041cb838b027e109c179846a80e700f43be87ed0da6581438283ad06c601cc1ba84f316162cd41d28ade80e700f43be87ed0da6581438283ad06c60e5c5bf85b90b7a33442128d54805f00f43be87ed0da6581438286db0db258dc1d683ab06c60d9c1cb813f103a0f8c1f0807d085e00c405d8669049a0be401784550b3618540e9807306e6145c17785bd16fd0bbe01e877d0fda1b4cb02870505dd145e01e877d0fda1b4cb028705075a0d8c1cb837509e62c6c3098ade89e716d45bf4375807a0e5c6688425163d0dce01e83ad0efa1fb4382963728922bd457b84cb0a2e18ec97d4073937651241ba402f8efa1fb436d86d3007a0eac1b383630e0a0f84018824d05f20eb41f1842f0cd204fc03e80bb2c0a58dc1cb802f1376512404d402f807a0eb41b1836900021df43f6870507c200bc0a98397090e076c2ee86db0da60eac1b38031049a0be41f1842f0cd2581403984f3000200f41c5813f08d60dca1bac9bb06e91d0e8bc864b23491cc6319863722e51cbe08696ea8e27066c0ca912c8ca32bd4328944f060a2fda33cc31b191119761d08c748c1b4bfc91b867925d9168e04184e289e700f41cb84f30e2511ae30683a3073e32221b9c03d05df0e5c3104073800200f41cb838b027e0bbc039881117862e4c56d8be117be1974143846a80e720441778001007a0e5c09f807306e635e459384cb11ed0dce1c5865d05060dcc45988b5104e20942d1894d16bd01ce6bf807316d51c4e01e8397193d1c0e0c197712ee51b1e5c38ba7172a1e245cb468198ea0c6c645465d8e920e2c18d809b17e632242918c7c8c4332c464583a317ed184e1cf83a31a311836446828313ba0e8418d8aef189e11ac62b460791fa2f0a177c2ef195112be182801c878b06740cb90c886eb136c07d8b1515d212bc5b740ef81de075c065862082fb07c40be433d81e2021216ac1230f9d05c618d83a10f1e1fec4c0934b1c8e0dd40c18ba081372c244088afe80eb0da43de811e800301d4a7c80010f3600f41cb838b0efa1f7416a8171285615840fc8605070e1f34331866706aa0d9c1d587eb086e0f144e6817f314603cc09181df0136064c09c8029278a334417b842518f20c6c3c7833d29c5170627b8cd085ab53e40008cd1000213da03ac001007a0e5c16a89c3007a0e5c0008b1f00ea04fc5de80a70e06291c16a879b0efa50ac2b081f90c0a0e1c3e686670cc635a404484bd086e0f142cf84411ab611a40bf85ef0e5d0b56a7c800105aa00f227bc811198d13a60278051069110961d189e081df58040f081db01de0212150c027065107dea7c8e0e837b060c38895210886246448e93d30e3e0de41438b8e80eb01d4a7c8001018720446684075800201d4b9e8cc680eb328c000c0c3000206f4a7c8cb0800304fc03a80c300021e6c3be935508ca13a4150861907aa1dec2da84cb084a029c23388df124a60840fb869f2a22204467f4425800204fc03a80c30f361df49aa846509d20a8430c860685430f542da862309b6132c7b6923f084a029c1508af70e224eda212c3d508ce109446f8737319d13a600085b500ea00f41cb838b192e2c041098ce1102261bc67c4465827e0894ae88367287906f64088001807a0e5c0008c95018601d43cd803d072e1df4a1585610d3e1f341d6838715e6324c64580a70f6e325a000c0c300ea1e6c01e877d000205c4a1585610d3e1f341d695f9070e06f21e2c1dd01e627321c3c5cb134d06f601e838b318206f40c389ed1962329c63a83a109d21e3c26f80891941061e0c3835399c2084e05386f705061104c03818312322474413888b27a611a4bf087310e3d06f657e899915e22c24274878f0742137c0448af6830f1bdc141866d0ef60f546318933126a238c447818710c62bf20c3c283014e5f8439d8466800301d414180c319522bfc0008cdf300e33ac2328918800300f457f80c31952170c03a86f705061f6c3cd838b0efa))) (q (q (ReplayFast.packedGroup 6 0x46618397191e0e2c16a859f29e617ec66242d58e1e13dc01e8af9027e2e741cb8c8f199219b43be87ed0e0a328c4c68cc50fba1b5416a81f90c02165cbc5944885ab54e443b42d183061b2214bd7131166222cc2f9444843315ac4549444837b07e430084f50776219c33241878b86078a012c187043200942cf803d06c60d540008397071604fc5ca8b9f159e06f45d683a129e62e842e58498837b4e4c3fe86c6830f06f410c87db004a167c01e836306aa00041c5877d0dee0a0c16a818727261e5cb0288010ffa1c9c2ee829718f6320c63b86f918ea51ecba38c7c852f20042ee872705060b4445a8825052e2fe4a1b8332852f1ff43c482968667185c5ff42d186360de4a1981832e3e2ffa0c3c2d5043206f401e802506c60e2c0c3859f19120c041688c7c8603084c63a88112e7a31fa168c5cb102231fa0c3c2d504320a0c0de87db007a0eb41d5800107161df43ee831b030e132466e8cf909ce1e54336894712ba22c4a198379181605fc0c182d119d23304a3d87112fb232c20c3c21906360b540de8025007a0eac1b1835500020e2c3be870f074220443c78e47116622c49e9888b27fe262419d87fb044e061c28c8cd528f64a146548cb730fa0ccc60041878b3e52e42e58187194a53cc653418785060f9c0c342d5843206f401e836300020e2c16a8af115f60d6427383010cda2c021acc77b16010c06141835916110b5610c803d06c60d541c593930ffa2bc456e8789160506f610c803d06c60d541c5813f05aa0c040de8b55161e4e4c3fe8ae30f122d3a180cbb317b24e4c3fe8b8f0f122f4a0dec2d5043200942cf8363000200f41c58283060206f470086791c16551c0c1870306f2366445a973d104a160c70741bd86020864012803d07560d8c1aa838b027e4e4c3cb96050ffa1c9c1b9973d18f20c6c1ba8c3f185e06f4620437585061bdc182839f0f1250cc79a8e051b861a8c4594373b1aa174a199c39f1c590c0616a89a319a10b561b182190ab2000401282190b3e2be416a8cc50306252a177d0b522e206a47ee42d58bf6009210cc03d072e086464742d181a60422153d7411069086601e9637075a0eac1b18001072e0e2c09f8219272658143fe94df0e4e32645798b9719222fd4646890d0dee09fc1828693236e436c49c81a9110d086601e8397192e0094000803d072e0e2c09f8219193e322cb9e850484332bcc5cb80ef8b3e029c4b18c9f1922139c017827d102232542e580cd992617b4343402f87aa24ac44288db18c6119c36787392f2d009601e8363072e1df43f686d32c0a00bc1b9802f007a1df43f686d32c0a1c141b18397004a322c32e8cb0804b0334017877d0fda1c140128da1007a1b4cb029637075a0e5c0778c9f191e325c3b083d523f2445c3fc819526220c046498593232d03be066877d0fda1c140128da1007a1b4cb02813f2c6e0eb41d580ef19a233e41ea929323f2445c39d81a926120406bb0903c81df0334017877d0fda1c140128da1007a58dc1d6836307421564640876107aa47e488b87f9032a4c4418091970b2631f2066c02f007a1df43f686d32c0a0d8c1cb80cd0b86109a066c03d075a58dc3be87ed0e0a04fc066978b005e1b4cb028363072e11ac64585b90b5a62fc3fc83a117ce344c3008d10819b00bc06685c301dd033601e877d0fda1c141cb8c8b06c61df43f687050da65814017846b0b7216b4c5f83a11a266174688402f86ce00f409f82252c6e1df43f68705004a36841d683ab005e5124a96978b2ec255fcb0b8075019a08642e185bd02020dd210cc13f007a1df43f6870507560eb4b1b8367044a00946d0802f289254b4b0b978b0ca104063e3873b0c1903365d280cd060a309a066c5c3199101d68f79111032a464a017caf916022bd41ea91e9005e190c978402fa506443401784fd25de1f1c39b92f2805f552c8f7911124724a2497880e702ba09741ea83d1134a504a012c03d0efa1fb4369960506ce04fc38286db0daa58dc1d683ab06c60da400083970fba00bcb9f87bf0f8e1dbc15080b9004a15bc03a842b086a1a5c080944915ea08642da85c0804b00f409f877d0fda1c141cb83630fba1b5401787bf0ede0a8405c899306ce58dc3e386d32c0a1b6c36c83ad07560da40008569019a01cc17c810128922b7457a876f05425cfc1778153065200941538653000e165416a81d6854f02e433282a70bba180416842ef8ede0a8405c973f00460474091859b03ae001c33282a70bba0b46182858a820304041f142a180520a82066c6d30d321a5c1048879080a1e2c066961682031f743be87ed0daa00bc3df876f007a1b4cb0287050db60eac1b18367072e01cc17c81011916184c2798c2c820300f41cb83630efa1fb436996050f8e1c14b9f83ab066603bc2e1842481df00f43be87ed0da658141b18397084d030e446860680eb15bc9bc842b01761a5c04d944913760be4039c209049900be01e877d0fda1b4cb0287050daa58dc1d683ab06c60da41b38001072e04fc3ee802f0f7a01d43b78993018601cc04d94492a5a5e2c0eb407380020d9c1b48363007a0eac1d6877d0fda00bc3ee86d50f7a1dbc1cb8993018601d436996050db60b4407786b9086e01cc17c820917d503be09f803d072e00041b3836906c60eac1d6877d0fda1b4cb02802f0f7a) (ReplayFast.packedGroup 6 0x39c07240eb81ca03ac0718ff0807300dc01c80351f6507be21a81ee84bf173412f82672485197632e92b522be0cc492f465d8cba455c19691488cbb0cbc19b92568ca7187cb3f46518f46155a310c675286918568e78739242d17ee07380e9254515f6073857c8b3717ec86544fd89fa15f22c5c15d0b1513f607584fc84c7099412e826304b248b220cc4190b351836306929508224a72306c41d082e4a3a303c0d709c60392210c60704b34eec12c44198832108494a460784be099c91445fba1861ce486945cda456098496045c18e1a2cca2dec05104d602121a2c63706890fbe1f785468b7320442e645b582be05740aa9138867b013419e459ba546107494845998e6a454a2cbd0870e6a422a2cad0190e6a4042072c0e501c203a480840e59fce03948e5451991064dca06cc51920de03647f340db81b6165407280df1f3516567f880d920e5036e07080e901b63e9a2c9d26f065e4a1a001d2a300064a5a2c5c16302ae428a2c1c04d01da02122bed5512a9a421a2bad1cb0e6a474a2acd0f50e6a43b228dd0f320b6126c875451981c2036c7d045179026205c67741ef83de138a282c6d70dd21222280c7250d3912960ae84a4864f486c1938c2489fb037483944f9804e054a27bc8b9075113ce0ae81e489931aac3508be8895f0a9405744ad81ba038c7cd44a582c2055489e449982ae059485340038096000a235c11b02a5119e16c82dd20b1119607c84e288c71cec825445d8e76449a213c42b0a6205bc2ba442582f25bca202c80d1bb90126024804520d9096612c840504ca095c92c440584b2491c12d927284b30964133826324a50fbe0e8854080230efc008435782aa0cbc15e96e706ad0f9e39686ec87c707a40d7895887c30e6c9c143d18e6e44d21bac19f03463ec20f4d43903d1003616d800c86e71cc43a1435b82b20d6a1acc15702aa430a1a9c2dd066e003219dc4130926146a199c50108c606dc595413f893604fa180c20d115d0b5645b958b0396155a158c8432dc90a5e4948b3682fb051c0be4219961a2c545888b1308ba2c5a0f1cae715d22b7c5708ae50afa2baa0dec4eb293a50ba0c3c5611ec905c643f84f8800f0134003413f81b2146a080c3bf11822324ac783ee81df03cc026817b0a6d033607f843709b900be03f895a804b2f446938c3d095e37ea000c025005e1e5ca53877d0f9a4e4c000813f2c0a200436995df0c9a4de42b7807f02f2637204dc569043100f632b8664805f0b540128001007a0e5c1c5813f0efa061c0de870f013600bc5798acf15f62664578878d2e260e849e989890ff64a142ee85ed15ee07e457e94770b9613d43b687612e761fb4332943d08ca244436d826f041900be3be809b2972188c09f803d07160e5c00082d5030e06f43eb802f067631d46458b990d02139c3c697131162548c655402f827e00f41cb8001030e00bc63d8b9f02e23242017c03d027e0e5c0f18b97014e061c16a84e70b861df404d94b9071600040de8c9707aa258c077802f04fa07e406697fd0c020f84080866483c704fc01e838b072e000401282d5030e06f43c684e70b861f5c0f18b9506362e94336877b0ea2251c2a689312f4e1f420f1c2d50b861df404d94b9027e00f41c58187014e084c0b88c7d0b965ff40fc860107c219946409761311105c614182d5013604fc01e838b072e00040128187052e06f204dc13f007a0e2c1cb800105aa061c0de809b02e2170c282881118fe2e8cb898283014e22cc9b7888b056200bc67541718a0a1df40b8947b100905c6387851902e22e5463f8c7d0b720c020dec77d175a327c6448b0919ba0a0c33c879509ce06f467981e3196251ec67481832ee21a920f1cb090efa2eb466e879509ce06f467985b90a9e1f6c3a88cf8837b1f6c58494b9317e32c40538cf9099219b44b188d9005d061e16a80010efa5424a14854d0d3e0dcc0c38cf329720d620c3c373004a1e74a53950905aa000401e839707161df40c381e306760ccca5c85cb19162bd44f681bc86773354a5c8ca483c7061c2cf837305aa000401e8397071604fc0f18afb19aa2e7c64885cb0426334a0f1c03d030e167c38780250f3a529ca8482d5072e0e2c09f877d0f1a0ccc2e581e315e6266457e85ed0b320e8c10c8adc83c71534a14869f09ce078c64b833b13662e8448083a304322e1a19dc54d0d3e139c0f18352830f0dcc3be94290d3e00943ce95090a9a0b54000813f0fda1c142328375030e3354675833b1951061e3ce84650efa1fb43828025294e50a4a8482d5000200f41cb838b027e061c6458af5194a27b41f181bd994e240410c8620830f1df409f803d072e000401282d52a121e741b987ed0e0a11941ba973f0db250a434f854d07160f440c38cd7173e32440f183d5014e084c272903d19a65e2c2cd4187807a000416a95090a9a1df4a14869f027e0e5c012879d06e61fb4382846506ea0f441c584e7030e325c5048ba5042606f467043d195f60cec5804375a85263041ba83d107c727b40de43d18b8626640de437595fe170c6544359b17e0d621b9c62306650d6667c8cdd19620cee27381e286675424012879d294e00042b7816f02f21df4a14807f26f204fca168889062d0b56012803d072e323c4f98cd105aa0e841d18c7917f654243ce94a7043213da16ac03d15f2)) (q (ReplayFast.packedGroup 6 0xf8a06dc60b01b50b5616a8574864b234c8a742d588c606a422e40db8ada182c06d9379268240e215dcc5b0d4231620f1c1e3076d097e07d873b0d01086637186d32daa0b3a06dc0db0f8e10e401d81c70ffa4e341dd4211831a0c9401941e3ab7a0eea0c0c817160d036e01d86530f2e1ffc06d81810002185c3d7970911be5edcade843105a9060600097092b29036e01d80db26f255b206dc79700761ffc369861f0ffa0b1c0e988b70c2e194c3d581d10a9a5c649bc973f0ea2000418b85d11b220dbc12780db042206ec07d818103c5084601a83ab0576162c10c825f04221734a2447518ba6577c46f46d5916a47aa108c0fb0ea21cd436a82108ca7071c01d41b9837222e40d0916e89131cec2cb403b8c1600ea224c48d0e0a122422483de807700ec9bc9039268215b22b7c70905721bb2212d2290e6a489200fc01f287d00ee2b6879726f21ebc01d8617116e236c32980010ffe109429e843111c910962b680010ada1e5c3ff85d50ade1094bdb48df8baa1eda458c575054622c40ca88de8adf15b43cb87ff03ae05bc2b78431294e23962ea97b691b715b43cb8617007600043ff85d52b2920d62218834903f4ecc10a47b781461a1a397c95f043e066c0d88fae895b039c2564655a2461cec87846518e1215f614682ce89fb15f427e458fa1da49bc1ab928688434a7c2c780dd213107fe8a89271097e49440ff922686df0d8c32842d587720edc07b89128077182c9bc88f90ada0b542a693410c2e174c32a8d97084203ec3fe952523464b7497e836f15fe205c01d46558efa1fc2210c6170ba64de42b6842105aa365c40f96e1016e009c1db81d702f60d8c0a9442185aa15340bc86550ada5c649bc856f0f561e5c00088f9039652dc21c93410c2e22dc2e88d970d0e0ec4328824f043210848b291a325721edc32e872e90c75a0c44b97ba82d31cec0b488da903f218c40f91e28b1f163c94f459981ee0f022cac73b0b31118e2ca873708c5234e39b91668ca3542c32842d585aa182c2b6455991a6482222ec5590e6e11720c0c18125f90b56a9c82d48d0f239434348d38e76473a0b4c8d302d2432a480c897073923f615f97ba91cb1cec47248f9886a138a47bc0010bb5234e46988da8d9f48248658ff1066647da1f1d0870e6e426a193c73b21010b563cb9341116e185c30584db2e324de416a8327062e0e5415f82bb07360eac9e485d11b220f8c9049177219e3fd40ce80fa87c7136c1f180fb1f0a411c89192b900124902193c2d50c164d0430b8797116e0c9c32987ff0da6174caef8d912aca136c3678686864f0b54305861726821e5c45b87ff03ae1b4c0b7856f0872174c0eb84db2bbe36443438327097e50b4bae42d5875e0b52472c73525551a1e94f873726510b563058617000236442e887970ffe1c840e69719268222dc2a683ad05aa093c25f83270d0d238e07883c091bf156439c845c843f0f8c10f48dba346448c0ca920891a706b40cd90b691630a8c2ba88d3032a1cdc89344cd8d66021225fc4cd097e22c4944438fac5e0e3c39b8f3a91a7460c8768195239523268919047033a468a2bad20d0ae922e60d681b3033642ca45ad0310352443a443c8b5110e3ed40d790e4916b470c7f381b521850f0e246844708620f7c1e184b08b1f459495c9269213205642c74887835206ac80440438db6010a241d3bd090521a6246802b07bd218e43188692052065c8c84863833206cc43146c98d921b5689781a920a51a0634086d5036206b47da4743910e1d0a446c877116a42fa00fc88d003e065c7da48b583523f92363c6c720c11b5680a81a921e1120e36a86e5090522c61709250912b067c8bb4169834245ca089c11302d1163e198800c8ae7020c2c7407d80fa01e42b9488f88721af42c7c07f0ae50b062c785d4856705bc23541ef83de1232133c2c10565098e13382632442098493946158c2a48221f1c95f2176065c7e2437582f60daa0f4c3e303d20dd4c3190ac911b007c85748899fb206a48584887af9240b40d4910a90ef06540cb8fc890d306c40cd8fda90cf09e419e4863835e3f8240fcff5034645da402cfd1035242a23fbcff1036e4822266c4cd097d1f3e22397808f7f3f040d891228d4b06a40d690408d03473c35290c28b9b1734994916525721a0419793be8d9f03eca2787390d9d04fe95090ed210e404494b813f229d1ede8d392e1034e4ca2161c2b505861bb210cc0fb0cba08623a8cd8d1bc636342608da88e935cac05b41bb8f6e1d243a88fb10376433a3dbc7b7035e06ac0d98fc48f6f5f6c0d681b11f711d460dc94511fe91d267f59451218d1d0e8f390d3036a3fe2398c6ab0d4e36c2381d1ad032a44ba2dac1ad033642fa2c5c58b0b6903ee07d84cb098a2ca2367c6cf0df3434c7fc819d22f51b5eb339638858f10ac20542b7856e0b1a367c95f225e1b260d681b11f911b1e0d481ad1f551a960db8fe6844706dc7fc42038406088a351c70f32211a5e97f92bb065e459a343cc0517fe2fe44748bfc8b27164c8a74685a2aa4abc19b925485430a843b74681883a105c9834669af564ab2279c4f3276a5682075d8d12fa2398a01dcc991aee35944748d7c806b00dc01d80351f79039607280ea8b6b16d484f815921891736025804722c11086c4784c52fdd099e131842081cb) (q (ReplayFast.packedGroup 6 0x43c493892992526057c043970f11a906de0db93970052094425f84030b7106de0f7829d072a06dc10c82751376037484841b7a0c206dc8884275843226ec95b92f725e2057c4304219902207fe40b8d0483df012c022909482d705ac3ee80c700025b3c1dd81790aee0e6c21a843129a64e5ca9897b7089a1c1437641b98dbe1ba425d40c7aa720104c4280c703de186c30c83c304ea06e40bc85772ed610c444486872a2207fa0dcc21f01ca042c1b9821930c206e422e85750b4213ca13ac1ef018e186c1e18619008262140008d9104e908662ac863710b107be0f7808303de031c02098850432364432a846c843307bc02082190b76031caca879b00821ffc13ac6551169086610f846c83df031c0208449091a0004c3088890d0e03ee19980fb082d031e02084350d9e186cb00830b02f203f42bb808511f21e6c06381c901a212a41e3854b03de1d643b688af0db61f2c17f820584ea0832063c0410d9e0c2c07e88f9088e10d430d960102f2021412985770f5a1eac30c848f0a2207840a885290a620534ba784bb26e6226c22987230b7622d415d821908425f34230839d05324f8c2488033040a12fc1de80c7108623041f6806306b9108688d84212339086636f86d3072a086416787bb277612fc469840390222272185c6cf0c32186c21a821f03b60c2c0a380cb0aee23e43d688b4842b4e3c10a43c78f3625343e583c712950c2e30c861b043e0764185840311691b3e180923d09b6087c3d6846da9f222d2210c19d20810c0621a80fd09c1002600491ea84bf075c29781dc808301040e283ba843b1d4cc3841b785ba0c02041d4f929910106a7c80410c22397404196f90775020e02093530c22397426d93990db213b40c5806f29921fb412f8753038605e4b3a854a80df4e6437586d90c22623427685650ace1694aef8945073a0b3c10e936b0109010602096cf00de5c743f994c880df0104b6781b70c3610840bc857700de020c4b74421808206dc185861b03bd0c2e30d81470a625f542bb41ff86661b5c30f41b7808207fcc309607247a11242468687036e097c0e38333125603ec985425fa47a6184343923d08921234b03825f0d9e190c15eccef101a36da0ffd4c90083581c3d585650ace0104247861b08060eec0e180a3057a5604b94809101ea059c14e8395058a5f1c0c9802d2dae61fc1298251097e07fc423830181ba031ca08830a857b1444b038041091e0eec0e1861b0806028c23687370b6e159c2b287ab03ea25bc21084e308b20af417f82750f9e1f8c0c6837f06fa08ac18087ba857b414c8b4909d225e4b04982892d05791f3e243839d2b261f3a44ec81718e1211e848906720c20d5c846435d9086211c453889d06ba0c2cc25901c88db40548a890f108da4222201c79b287a577c3d686d30db212dc25d95a30806627a236c46d12ad25666d688091b5d25363cd8759129720742a540418082070c1dd40418002252c2b385650f56581c1dd81c703ea16ec02088de929740e407e83ba8b7316e44048c5c84c703cc81c4009a21e3d647ad9031256a002491b425984b2098a434c61b0965120e2418935301221a42829800926b1f8ca7e45e98fc60df4115876e8bc317842f485e31861178662b85e1187524ce4ab892d90ae216c9f8884530ee0c14191492b925624b45a385e3167524b62f085e916d524ae5b98b3d0bde2d821e1d5950785232616d900487331f7409180912e3a0e640c946558caa232439d91848d1f111cb9544218d0e0bfc13a892b08410d261a482ff285116e65f2830518bd16de2dc85b71555037e34789d32655010617f80df08420104495c73b03fd249e0db8686916b1ebc40b97208f5f2dcc4048b70889310c4224973e86671174199846281bf1a1c42c865505fe037c21045978b2e1ebc2e285b31b8106de22e81b708c5037e39d908922a2037c94c4859a5521cec993472f90b21cbc6c3839f1a9d1cbe42c8c6e8d4b1a9439747318e6222d2492d79d124a17bc2f68dd2924b37742f88e22917319d433986e50dba62ea44ac321309d1fde0d681951de106e65b3880d16d5069e3fb81b9034e433c0cc90ba834f22e40d390ac83731fdc0dc81ab11291fde3fb90c71172441a3fbc1b923c606548c847138fee1c4c8bc81a121a11c4e38981ad21791fde8d5912d032a48523dfd36329a64f8a39cd75303751cbe7df81b12235087e10f872f0e723f540db90ac8e7306940d08fb08c2b18543fb90ca8b371a0411187390b3618563df81a9035a411a2cdc68104461ce430a859b036e3fc2486c6f10dee2e9215dd0611f56067483540db85760c1406d48db8052081c4b248d393760aec9824385a6c6534c1c248b59b6a36ca444c68708c6069415145cd8b9a4852381c703242d1ebe2cb8dc70b5a377a2d5c4350cbe566a2cbcb37168a16ac59d433b8e761a3c2cb929d22a6037e06f833a8ea30e549e146c9843a1942350c6810ca71cdc111c6c9242e088c86944c9a43241e424d9204895b13245d243d187a244ca20bc61f0e6e4a4209fd2a3027e105c94b4489895a200201dc4890076520cac5856d00fa01540fc987902de631a30fd2950e764c322e8d8d5095b4d143b1951681b312b406c45cda402126c83b458b9112065c0ca8fb6891300eca7b40db974a1a845f1403b81b6581c01d436f8912) (ReplayFast.packedGroup 6 0x53dc94387f916e502b622e815d006e02561e881ec811f18dca9c845d02ba00dc07387370e7607b498c886d10e22334047861f08fe5cfa047c04b010e104424d882f2136094c2c1401381be18dc22e815d08c6039416a81e510de4fc4009845911ed004e41b82170546073c1b74011816e0254448400b8926531a001c0412a72159428880030aea0464ace88f708b211d428380470aea002c8e990c306b2471c4ab841d10b6234400880d701b240e424784a908e100468e98445106246c412d93bb236d002e226873721a647ec4ab885b125a234483c8263091e12a404392048007000c020808f11ee11d422c85652b3a54e42cf854d0a2202bc08a800b01ae038406c90391f6a403424784a9020a0044807400b842a002c80c81a921e9002e0ab8047006a0b147da90e9083a0984418885b028204f400580130222043c056426184b6098486d93bb21a902b620e8ea91d5a011c41788cb105a20e446380ad29520f6414e90d50ef6582c28490db11ea0ce446c43d1883a21bc43888c7105e1ab41ec42c582ae011c4ab81a910b6403420e844510623fec12d93bb200108560ab81e510da11b442a89571f6904560ab84750aca5674a9c803508b214440738737022a0b147e4911907a207b431b821522610f46023886d10de21cc41f885527e204f400580ad06120c1441883230822418c227911e858b055c28889570352215443681ed0c6e415410ac0012e1104560ab81e510da11b442a8448815f54e4229846101c202bc85081a903ca21b4437883f27e2213408a88f909b603cc24796e520c902be07095390e6e42ac0d498fd10da21bc41f93f1015e23e426d80f3091e5b9483440af9dbe116423c80af042e0dcc14e9069228a098c10184a280070104a9c845d064a055c023808f0a22255c42e885710b6215443d88c708fa0854048800301ae03a42fd971d2ada517cb7e8464802b00549484003aa72117401b886d00064a8c32581ec80071cd4162806508320f4400142c58e6a20ac222825b084a4934162960a842b0c94288953908ba255c42a886d042911f61928511008254e422e895710aa21b40ab808f01ce085439d873703da3e3431b80df0b1a5c24ac0877d23fd0f4623f96f4842b055c23182d5275d023e02095390aca144404781190aea567410a8fe722d6430c4ab885710b64fc442288d107a2035c06c8607207211d424784a9238e11c604391c887a35c0c22c88f909b603cc247954f20dd085610a873722f5085622680e307a20852226c7371ff10f4639b8ff9033a434a10ac7371ff2434c4ab885710b64fc442297032d22116418288f9064603cc83c4119a26e4502047c565008254e4047959d0a22046406b80e101ce036481c84e308c23f5c24784a908ea043480780112019046602095390aca023cace844d0a22085422c8118842b08541e8815703ca11b6436886f10aa4fc4b65813c823323e426d80f30c360762047c0410a220c94458845d12ae217442b887b118e046406b80e701d217ec07284fd2dc2503c04796fd273a119622c829d252200542124119864a144408c444d803e1134232873710ed11360d481970e6e42fa1e8c3d108a6207a10ac46102ae113410a8fd6889b1134232c7371fc911867e587371fa5114e0ae90a10e6e42aa227c4a904c50c962ca8324823304140ae8118815715d428882a3032e02ac192844d82ae08560868119823204f2055c59502ae02ac086813d09960852224c9571f911086a1084b284131f841a396d50652082c104865109021a6c3964417a8420bdc1a39614879f256440888171b7d0f1e34b87370b250aee0ae82ba877b170c1e74211831208421bdc60b0ba10dce07184ae86bb1f64c2841738cf2327a055c0e10155027604e8172824f095c093433382ba126202bc56100ad0c2e30b97ae85f3113c3c242c98f3222ea15dc0e130510a9692282a520a909d675f87f71e1508a640b8d88836f06dc4088228836f39bc6a840618de6201a020c0412c6e01841d6804081f75d642a54061808205eca7c80612ed615dc21a8575057a190c3434061808253e4030804d0aca1f1c29e800101da03cc16a88b480df540cb8e406180820eb4030806f01f601040bd857708625dacb67825f012255b4b8e874908961fcc46f40fb80de018402087c70d0e11742ba81ad00821f1c2ba868704be5084a7c886901f618449cc8e5d01be1b6431595df06f503ee3e3838f11be560449587dd1596037a037c061008205ec037976b0aee59dc2cd8431091a1a1c43480fa80df0184020825f284206dc0c5806e836f1f1c49387c511be06dc25a87ec836f1f1c34388df08921eb407d4061808205ec21a806101f258d423284712b3621e43c293990c36097cbd680912b02517c15c816b841a031e0ef979f023600ca030c04102f610d42bb80010f8e53e435088b4808354e4020816b010501060b580c7008262142b285670f360eec07a81b7039a07240478061281e5b841e382c9057209d446f868f2f6e0bfc17c967e84eb16ac25484a30ece152a0dbc3bb018e53e40b58041310a028c07a85670aca06dc46f82ff03df0bdc0e0c4bf0373100c62e880918bd06de1dd80c729f205ac0209885014603d42b385650f561444b1a84650b5611c423e848f0c3658040f0940502a214c4129988b2e9e06e49d381c1036e))))) (q (q (q (ReplayFast.packedGroup 6 0x18a01fc003086a586430c804b007d018e07f81df0956034c023c267062d00fe0088003086a586430d8003075e10d4b0c861929921e6c07f843503be5e7c254821d0781004621a816f002200042bb401180060044ade83af007e4dfc21a852f2c32186445a944917ce1fe410c8cf2807f000c21a80110236586430c959f088e03fca64816f0b7a013c44b853307560f042ea875b069600fa008c01100060ebc023404b8ace5322023c43532025862008c011000610d4acf816f008e1eb42bb4047800605bc0278533086a225c00896190c320ebc9bf839d01fe10d4a6488b50782087c3ad87be808306dc06281b88023000c21a9619075e567c223847900221f741cd80010aee00bc176825e8023000c21a9619269e1752001c0030082011c1c784350022000402580870aed012e21a970c802301040018047071e02640258083086a1d7c3b487570ace1f2c2ed970906ce152c008808a809719dc33a804f0095011e02080030ce61ad4b1986770cea0004023804b92921752023c041000619cc05486b4801f178461940038082012c00181792ed6011c0e387c10f8e10e400085db001e1e6c00085d509da24d43f081230b4a239c2ed844b10021eac28881c303ea063c1a4854b05fe021440e82f700c606dc0dc865d0e7602bc062c9bb073e0e9411440afa29a49b41ad924a80c711e403195908153000400540478006012c0bc80472ed50266020800b8016176a025c00300965dac043c17b0775019e31b81ed10ea17ca031c4a70b52116a025d5650005011e02088f700825794021c0010ba9004630c84d10b6e0212001c0030022010421a857702f65c341dd4013903220445c140118026000c02096cf0022118c021852f26fe037c22e85d300c6070c151986f033a02640854011aada00442e9404380820c94023851108c6174c30880df010e5c341d6840f04b254e422e815512ae216c42a86fd2b56163a009c01302a20104021852f0a6614a400196cf0096070c054839b072e1f743f482a1272d012e00180132d9e0104021937f0a5e037c299857500ce1fa4c5883991162012a033d6cf029a14a421384730a5e14cc2ea80a92756073cb8e886930de1dfc47384170411010e009852f000605bcc3a95b50086118c06f937f00c6070c033406380c615d2009c003002602b630e80ab857a026640c80959022340a009c01300065b3c04a839b01050256a07971d03c1023e67781eb101a07da009c0030082118c06f84590a22021cb86842b0862010cada80672c0e07140094067a9f2010415195e511be1f743f595390dda11742238066810f118c2ba80e50156581c031c2d5009718dc0854003808215943cd85670006012cace80fd06024f341d6861b08ea00043e582f90baa5b744c8934f041e021436495a68097010447b80410006012c294852f00c5019e0ce892a80c700040e180a880970104001879b00960eb400087cb0baa1d64308854a8027118c192845d002604fc39a833a80970c940208003001e1e6ca9c845d0a2214ac06f83ad29f200043e585d512ae1d6c2bc885f069a086445f81b70be617d41e387f9092e0c9a009c73b12660f8a007c001038a002eaf285d48007159c2b280410a22000c2978531001623dca9c85752b3a141c22c847908de11d48fa800f01b2004c7f391d3218647448e491c720de0efc24d83ed07ae04044678839118e085c1ec81290d5a0412009c44d0e6e48148fd90790992021c46788c127e2210cc3b83050189003e2ba8263000e12ac247800f1df2474c8e491c709460efc04388cf118e52a48d882b70405003e1298507089a038c39b90d3240a47ec04383d7020a233c0af812927e247641b982732369002e02088f708b21594020800b2b3a000c298852f2a72003c0318013203243d407081a9015e19a4ab4908a80270104a9c80030a5e14c42b2800b2b3a1164007806308ea183423c846f0ace144404780d9002605747da90e90a36416c08082b08027012c01a8013201a405c1df86370129004e033851b03520794436886f119a4fc446382170026420a033c0670d5209841f981a9119a227a047c5310c1a00d429785670f3615942888263000e123c129808f00ce05740b18eaf0132438a047d00d202e040431b89210bf21fe4805406780960384418806710e663948744063a01e43ac94d80e102ba06a431b81e7106e21bc8c093f1042e073c842400f88ea11642b2959d0a6214bc2b3851101ce1cdc05680af001e018c0ae8fc92232418c89883bf093656ecb72400f8e6e039c01a808f20aa40fc7d686370822126c0079424811f012c39b810f022210440479063093644c2047c1a931fa023c437830930b1044698a849b2125043e39b80e7021e021c08288cf11820c1c18493f110860c8cad29062821f4c5488c90930c6e0aea057c47508de11e422c85652b3a14bc2b3879b04c6001c2478253015e05740b18ec521f6026625187c51092026408e820b08b502be01a8105015e40fa082c04b10c102be98a8637106e073c8cc40ada23e4114990815d035263f431b886f106e4fc48d08217039e425a047c0e711c1004e1df958f07e1002e0209539000614bc06f85310ace15942888013011e23dc06f863708b211fc05692a30bf64a74005861e815b116406f86370e6a4a5c948804b077e02b427e81cf1162) (ReplayFast.packedGroup 6 0x375438d8d7701b634c41d0878f0ff626044a8948b1bfd03360668e41064e204c71f432781b60c9a066c8091aee0f44698880d1c7a0e8406643d181b60f3e4068e3c878f20346ce4117822e01821a7c5eb069d0f1630094ce87870c6c3ca839112e20f0c9b7943318ad0f0e4b8827d12ea1f5427585b32bcd0cae1cc8128822f0cac682832b022e0e621e0c80d1a990e664068d00869b20346f8432b822e0856404882283d74dfc37d411f9036251a08bc1eb042a341464e831b07420b4467380cd822e07e4300979f0f321d64c08811f0cce0334b1b87c3015e03ccb70853d05de10a40c794bd2e85047e2b585690699045e30087e10f3207e433994b3022e047c33185c90731047e195811e8437382c10d8c5683d70854195880903d60c9caa341eb9012327c10a832b101205cc3ca8391064e33a42d981ea864f1e640fc86730c025e7c19386670cc617241cc80cd015e1f0c079853d085252f434d975d30f103361dd80cd0fa10e660fc86670f3252cc3e684dd01e602ba193c1f90c025e7c2b58569064e0d363e2834b876e24041dd4327aa7215a408fc56b03f2047c00883bb06ce5bec2c1800705a907ae6608cf90bd61ddc0f54215842a036c643411f8fc2180408f81de842b036c4048c8883d71b4442940db8f3207e41b19387285a13a41ce83150626224c3e687d10eb61ac41a5983f0b79018657f8061000233bc0f58cc680c333c428b80610732085418585d5014608543cb95ef06160c9c9c996050dc60d3434f87c90fa21d6ca6e963707560eb4a6a93e30d0e036cbd6868087331ff410a434d99be33541cc8919127a0d321ccd42f196d01866788215041662746779341073253dc2ee8cc719be018465b43bf830617f21ccc617313a53dc677421b873e086a1c7c00102150dce39197b886df110c9e5942e86c30644b008968869b33b448a8cb6842b08541a6419b8b02066c2c443598fb6630a1a7c1832fa50d361588cf286932524c6d4327864e15b2184c58b06110d16352920086774d8c107432780760c9c679433987a63c22193c00105610c8e1c886f30ef21f9a190c22d01a90bbe17783c51fda06547dd4311856661e2184d0c51fd206748b64307a09244940d4920a86030c442f38ff703563f1a174c7e50109079e432960929aa220c1748032815f07740f381de80135e7c0044099813206a405742f9847e5b0a174c76d28350b163ac87610f950aee8c690fd033a407a086d2e9258e4644958810d22b90ade72481831b050ac64048cf085471f8436c86e108965f12150d907076d0a4619984a5219909c621696b305fd0966138834504b109c61a292110c66481a131ccf519ca33342bf8cac84c31f0c3de876e84b31914317920a8453333c2a78cda843b4dfc0ed4111822233ba10cc515082a156a10bd8bd19dd085600082bc841f2bfc67883931745082e6788aff07223252104c6b10f320fe4a5e4111b142203408842038f3a0a420fbcd931b5a62047064175901a381a086c10d02e9079e0b6836308d507962a785c08373327c1c88d0482f303e4ab641638f3a155a0aac321069d04fe21995030b460daa09ec42f08520f32094c4ff1ce5048e1b0835f010904861c98b96823b0474090411982462dfa08ac1150231048609081290c6218d49914121a41e48543169208823b048408e4119823218bc31b920e82534c9c323932c824718fc321863b240d04563148114823b04742c89210824318943158627240d047631e86412649046699686492429045631d86432421044672485b316e5043e63683a31b090416373876b04564f8a080c5a70b7e012a07ecc7127e63622072d0f30352405a071c805227d03863639076818b203c06240d5a00e43840d491be818b20546824087810e43447fb819d22f102c6132825d04ae487a057c0af05b20b747cf40af91923e9204cc46721ba0b6c82e408b985a184c6ac4087810e42f40cb8fc6810f06a40ca8fe280c70ca4b6a857c8097394c4068e5680831b9448488908057013402984b2801314341a64003800600243af86dd075635143ff80b110220af2004c009005614b402580030736000445b80408097002401fc001015500ae00480012bda02aa008c04d11c500260018009075e004401f88fd0bb618640158083116a15942b38867026e088c39a8614807f002422380030c320ebc008861b00565e7c06893b9078617549d5803f2991010616f802f0aed00fe2b28567120100ae30d84208013000c1d78011001223f4a7c85db010600ac2b38136805722d41e7804b09821852004c003075e0eac008803f29f25ab49e3804d299215943cd8567078222a42de875b01aa002404b93e280134f1c05e804d06065324025879b0ace0f044548867067a1d6cb3f80d5037209c40b3802b004e06dc02095932d620024ada8735098a1a641748cec807f004401f843100c61e843ff986f11c9018e01f8565299100fea7c803f0a5a14bc2938003075e075c30880032b7a0044a6488b50baa581c28286150e6a088c3dd87c10242120a01fc003075e077c001804f02de225c01f88ff03220e72025c04b102e20446fa404b9bce20246f2403f800657b41d78011029a077400195bd0a6614a4a6488b526fe175430a84830e6a1f041114011800610d4b0c959f075e004401f80010aee01fc30d87dd088e)) (q (ReplayFast.packedGroup 6 0x39c41688e4e83b312cc16981d885c701840fc82e2838b182432d988708aa0714c5b84b285d707740ed937f0a1e0bba171c00500c20b8c1b386090cce15a4428802b06950b8e03080050c12199c42880db0056224c0658246858f0e345d542938e460fe4358983485131c8c3cc869d003601641fc86b1308d091e0ef846b03b908e63cc86b304725b0a0f0c94910f9006e3cc86b305f1004639187990d3a18240fc80db0022006c26a84cf09a614f46cb85d903e6198c0cc89110ad61accb619835044e12a409b83b707163414a1988b3279e0a1c1cf85d90e3a1e3c171833f02720764ab68652803718240fc87230f321a7433986650cce17642b484470fca522429e889307fe1acc1ef87cb0eaa0edc1ce856f003500460fc87230f321a7433987e108a2091c26a84d30a7a0784008424788a207e439187990d3a182425b86670962032c449856907fe14f435982c52d8608e41a4423d847a1accbdc4241901a394a0d2c3f90246069211fc0cd18e102fe72280be83330c6c6388c4d033231520f9cd311aa2304c69b83a303e502fe71e8e7318da02fc729810f03e7060c16640c180c2001402a80c0833705140f981da818320240cd8061000a327c1c880c11a6638042e2832312e24dbca198c4f2f8e5e4c1498bde818307e430480c12f8e5e4cc4d846b043705b41ce83b681830e4464480c1043616cc11f8c470ef20f0c191423f8b6608fa060c1f90482534406042418f2a0c6c1208c4709ce0c9c3368c648483171c11fc391073e1b0466840c1818230b211dc6670fa25b7c1dd41eb8f0634ba008c7230f321a740fc8609076e0ee404483690f8a02bc2b4801083c30e7413383ba83171e9c0c5411b8c1207e4bcf80d30e56046c11d936d0cae583a0cdc19b042906be133839c823718240fc979f2f26626c243811b0481069606580d10f4e0ffc1fc85af112a08fc042419b800a01840c7c60901b5062e280824682e719b41b74163888613ac3c6928509be26044a88589033605fc0d081a5219207ac7f641178e961d143a683590b0d040e1ea88c311f61fd2066c80d18d903066cc86132c9e346203bc80d186d001603080770c16001406680c11aee35946be8711007613ac2f584430206306ca4094cb0f021e5c64c8d8507d65e8449c893f12a220a44828589093e14940bf80bd02720782081c4430bd61c4430594cb31a6326468583eb045a1a4c49c893f12a220a4a17849d0b3e040a060c0cd3166182caf994cb31a6030471e8e25189a38e40b18d3081830aa408b81730182062c3c397a1127225044a8934b046e228c1a78d37045a5d520c5ce4f1a92060c1a788ab126d030655f8e53018239b20b9cdf11bbe37b46918163830662e208bcc55187227640608c68800b018403b8005022e57cc4098d74822f57ccc69860b299662cc1c881f91026312c71b81131a5d00160308077000a0334af998b30c16532c15481f9299632643c8866f0faa00ec37986630b3e045c1f588131af617ac163942e822f204c6b1400580c201dcaf981170c1607e49f698d50e161c84394958b0f020012089c01d315a1e22002c03b0cc6204c2cf86f307221f54002816312e20c8c3f3873f02e637140c580c10226314a0c5ce4d18ce0a1c1b741739a6a34840608d4682c70e4413e936f02c650cc629984d186d058e69a984d1a41045e0308077019b57cc30581f927da635406686e10e52562c3b0807d06221672089c287073e0baca1940cd8c1607e49f698d50cc6199c37087292b161d842e4859d031e5d0c0ef956708d501de03080cd0226058c7208d791bae1bcc1c888131c7e045c7138183088601da08bce3b0cde39046bc83910de6375c70081170ef2171469987e70f260c6c4bb8327104e1394c088d9f098220f471a41638226202466d40c187d61c5c3c8866f09d617ac221834f1232245c475893d09f6127c24e84c7122a1474292873309861aa4bad881b06ba210c14480c08227062c6828061019a062c64f83a70d46044c66081af07d6551c0b18172864f1f543bc85c529d20c8a0b9c39102e633441df8ce882c70c9c0d9839d06c613a40fc942d0f3a1e44189831502c6224c09c805b0f9a17743ad850b12050b1e1b79741123106be1c886f32f3639444038e18822706bc089811719a21714191897502e66112089c60107221bcc3ea81f9022e352c70c879506361de42e284e70fce25dc4ba8971104e25749b786cd0d960de40bf95ff03b636e408984c108d2065c0ce8ea2835f0e443798def022e34946e4831b0ef21714c2284a083170184066880907323274351818b035e0e2c0d98ce7190e50040cc41b383f24e1a0d7c8ed035e06cc1f583d1058e34dc221834f123223ac49e95f0858f23b40d783eb0f1a0d8c19395550e2a1b1460441b38f1a393c1a78523104a31a44c38327250a0e846a441af8f1a377c2918c39064e348c18d819987420b420c5ccbf0be233f41f583d303f218041639203036606640d781ab263e467c821911d03165d34b58866687a733f41e88117190d0f461f585f10f1a0e84942898513025d049a5897c864f07e49c3989528590b1e163840d266a102c427813d0ccd045e30080db83f24e1ca16979f00b615ac2b48900819b018408b80cd01b635e471381831bae110c72083910de601de03b8e0081b7202471288ed079e) (ReplayFast.packedGroup 6 0x1de30481f9292e000403b97871b2a2f5405d8e8d1319029600097c70fe6167cab58c43074620ea02fc05f00fb00040528ce880ef01f4a51405f8c1207e4a4b80010b964d44c4387f30cc651bc3b096692f165ffc0b782230e6e1a04c4d802e80230014030801100be182ca658c9931a662cc642803b2be601dc05f85ad191a32443c883eb0bd650bc0de89190aa224f460c80191a1102fe6b38d5b1ada17acbd084430aba24e425e895131de198203bc60b29963264c598d5f1ae235ec1f597a10f221a9c49f893d120a25ac6b484e70eea154429087b902720d540fc93030775017e0088c9f000a004402cc001101a326a012c6f7060a09fc1574011800a0184008860b299662cc01d82a92be60164c69860b299662cc64281f930660e2c1cd802500ee060ca4584431232017c49e8ba7173e5e845d4407798fa24a462981131c99009601280770306110c1a7805f171e2ecc0898bd280ef30fc69481131c090166c69860b299662cc64281f90cc660cc2cf85cf07160e6c02c8077017e084c5cd40bf983e34340898d8e80ef30c46ed81131a3901666178d1b0226370a008c00500c2004403b805919a2330438883e119d22eb40c1948b015f110c02f40778022016400080770e1e0f840578cc3017e060ca45844300be20345ee40bf901a388a057c70f015e02940c1948b0886017c4068ba8815f1c3c0ba818308860d3c02f880d17a901de000880d197900b61c6821280231d9402c8011005a302cb9e880d180d00b601685cf19d201dc2d682870fb61fcc4868cf919ba05cc6604077850e1f6c6e48e0108860d3c48c86c31c2900b6b9e802d015e060c2d68077017d02beb9e80a5901a3392016d73d2f1e05d4016807787161a52016c80d124a148a008c0590002004460580a5005a02bc06098071232209c03b84c1107a203463040c1901a314a057c80d188500b64068c2880231d941438011005a32c437a87db19d216c40579807068633e2057cdc91c0205cc70a402d850e1f6c65886f5005a02bc2e18de11c4e39540818e4a805b3724705843f030600b2008c7650022030437a83a3050e033406d81832fda1cfc35d40db8b861bd41d18405087e130406d880d250a388a06dc3a3130a260441397f3269611a43a681a326d103361d18cc5030611042d8874f059a19b46fc40c199460e8c65381830b5a0b341e340bf901a0332008c3a3050e02fc37a801102ea101440689251c4624bc3c6928509ce1cfc3a6972c8023060c22085b100221d3a05fc0bf0182060c40685ad019b0e8c14382cd0bfe374a060c80d1b4502fe4068d94815f060c2b840a5814a16c42e18c3e814b308c2d68c2080b318042e581f90002396a016c5b10796004639f8116800b030464e8061002201540024011800a0184008802d03f2034c30497c73136086c123404b8e561e6434e872b041208f402c404783f2514c123402d800a0044030802b8316046a008c0c100220cac00280610056133c00880c1017e01840fc8061000a0044304802d2f4a0bca016c061000a004401584d309aa1824bcf812307760edc0169343099e23f42bc80c1091e1964023823f074639047398dbf1c3e036c2a892bd209e4afc90985f7014a247c4368512808f134c26a86092f3e048c1dd83b7005a0e2c175817f047e0a1c1bb88b3279e011c38e97d6808f134c26a86092f3e048c1dd83032a7e02f49b6834a805b11443f086730e4606ba015c011018200b4015804b01fa04a40c180cd1c361c742d6883b079d00ae03081f900c2001406080110c12199c2b9802d0cca17640158155291202bcada8431008e5de2057c061005a00140608609002200ac333888f015e503c08781992a7203ac8f992cb035644520ccc2bf01d64bfc39d928c82ab15cc21598b72d6a5e620a5c1db26fe0bba057c1df03ba052cc044047af32066cb88824a8057182401587230c1202fcafd94890fca0692016c01100c2001406080af03f200b407e860929a2199c03e888f2a72011c0a2c6d50e6a50ea023d6e12ada0762016c6090e46583c01584510ce612c406583f9028a5b841ff80d103c200b407e87e10cce15ccb0896b102f6140c02383ba828b1724aff893b2e3a1212057c06103f2018400280c1002202bca1340db9ce61a9c73840af8c1202bc0e283c50c1202bc06d82eb03ba54e4b708d0502671fe404340db911e01f40bf956d2c0e036c087cd05101a043a06dc503047e0b541c5857300fa22e422887e106060c5c133870b050e0ddc45993cf05e254fc11380bd2f3210ac25940af88a200ac39187a7296a583c258814502f603441ff815503c1004603080050182182400882e309aa133c0578d970bb2036c07e81f3063606641688287280608b4c57865f0ad608141468133005a009c128917d237e065c05b9006851b069c10f838b2dc25e1419f4205ae2205e49cd825101a902be03081f9015d063e32c9607289102be0608061000a0b8c0c780fd002202bc10287d12e761a7cc0e83b718120e2c0bf828706ee22cc49e8c87115a33f2102ca1d011103f69f780fc815f182432c856b05e608141628367000e02ba102c659310e15ac9cd84cf02f206ec30484d309aa0bfc16984f5040a0a341ce42d393b628f45468ab914c6170c190420589aa15ac26982ff0cb20bcc3b6860909ea081448842d19c72))) (q (q (ReplayFast.packedGroup 6 0x206465e4051a252483c0d4904c804b005c0158061000a016c0128c2b00a21a5405c81f9000202d43eb871b0be2465404998b50602167c0f4864d02fe029422185851232209c060880d1959030622180b5000220345d48ccd077a33d2052cba1014a33146538ce519c2139c3bd855102061d1c14f90268173330465a8ca1196632e400094bb1979016e00287df002f00ac00b805b102e336a02dc05b0056005c0608cbf0bca1ff467e879107d6033405c8ce7045206f2066ccbf19fa0fac2f2861729ee340401d85530d4e4c74acb933080b700ac060805b1a0903060158817002d02fe2d3942e817b10a4270405b9022005a015d85700b600ac40887b5005502e62df85a719cd029e1c88120814b329c0538ba081430b1c64e405b80b62044015409b9a0a18e45d6405b800207fc0154025804a0e5c00240518c026412023d0f3255206b48e8403d807a43e48eb81a9203900f6aba81ad03623eda015c061004a00ac002403182660bba017d01b21ee4752015c60903f202d41cb867f185662d4049803c804b006c0308055002d006e0308017000a00940158d0500360e62015c0bf03f2182401597bd00a24b92015cd05017e18240fc979f006200bc9b18395005606341db86670cc604c4b46803d86021fe4281402f847e0904406871d007a38f46a68bed0bda0e9413f83050ff64a2c4c2802f279e091c05e82e6806302fc30481f92f3e028401885690ad6091c065853d11260eec135827906e6336c6438c0919ce33f42f68820806318240fc979f0171009600b800500c2009410a801baac202fc30481f92f3e026c02d942d003625542b4826b0276092c48884b300621022012c21510120184002801719ba028430480cd09d632245d68795004a33fc05280d32f7a5e4c0238cb102fe12f4053975f14261bfa052c70d175a1bcc3048c0b060a09fc11680a512ee045a05cc0890475029633793cf127a0b2c172868d196202f41f2948c804b02845d6839319121e5430481f92f3e1c8c1498799004a302c668949312ee25d444584fb1cb202946588189031a133c3f2948910a202141ff82390065029639181f90c12076c14c81dd027252c406883e508ee46a429040a18c1207e4bcf8395076e0ee404483150ad2244a028c1f90c125e4c159989a80574d8c1ca818d00560edc1dc81e71225012e45e83a8807b1e3405240258e461e6434e86090049006e39187990d3a0a4c304831f06ca006c17487230f321a74304831f05120d9400d85d90079009609580d30aaa012c12181dd031a031c1ff8518802f005c03098b300c2001400b860b061657cc24480510c164f0c244837d031a634caf981f929aa02840128666814307e430598d309b25d0cc3c8247005e05b41dd40518c16634c0fc92e5004b0acc98198792a060eea00bc0c11a0a030466d80c101b6005c2d68cce802f036c060857911da00140128061022632fc38d84eb0f1a137c05c8399285e246422187d9002e2eac37b80a119f9005e028845902560a54392890d136204d40fd8c87175633dc392942f123a21ac48b84fb123224c422184eb0fb219b43618281050a286c667877b12ba0c6418e83352f1a52641a0852502fe0e2c1f283e9306a005c34f88c5019e19ec25c82ab037d02e6a178919104e32bc3458baa81430fac1534025818234140608cdb01b603040028061020a046c08785ad108215e447681f902c616b4622816f0af223b40fc8163088616c42d6859f09d61f641d280b902aa162448c891709f600940508bb6804b23b41d280b9276203f40128bd682ab167c0bf8d2b01fb07e418f9447285a0e2413580fc821f046c2bc88ed03f2043c0b1411b8af2165a082c0db01821f64082811b088650bc0aa891882df0e2c0d98c09074a321a0aacbab18120286c758cf6804b4f3c445878d11da09fc1d2830531d6009405080b91a8607e418f879d06ca511c101942d289604dc113826b0272074417289230a4a125418340b98172345a08dc0c1197d04163c680db09d603042bc800500c2041426f810fa9aa55843b5811b021e08fc1d283c08237276c1d28a3c820b29dc2bc8105021e0d32060c0050182036c030880919823374c26882512f2044c5d68117a9263342028c31f01360144a23411383f219c2060c0db000a018440480c119b9043e0fc8395021e0b24b0488650e5a05c2060c1f90b661f646608443309a2464412893d12f2302c3798113175a208c51195610592030464441138e021cfc97c410f83f20e549b183b7077206340988315016e17640dd40b983f20c7c14d8365040602e409b85d917ce074410f40db800a018406d80bf19cd03f6ad4831681b700140308809019b02fc67440c1803233fa04dd535040607441b1809b00b502fe3008360814b1e3c0f5407787262e8202cc72505f900ae18a83b2800b0044c2b802b193e001402c802b8022615c00880050056018202fc2832fc2221413e936f12d900ae03b860903f2525c02f802b0002060c016ccb11a065ed467c402b800216b430481f9292e060c38780a5005a253c41d880d123224741d083a327a602fc220871f172200ac5da40bf985200ac68a402d8b5a2e7c0168ca4814b1c3c00081832f8e54543b8880d014a3674c538c4a814b16b40c1883b0746301a03bc05f19a200040c1870f101a029403b85ed1bf9) (ReplayFast.packedGroup 6 0x1ecc43382288063078cbf1402f8d2a5d9c43187430f6600ba00ec011007e01e407b8135030e05ac18194f902fa0e1c33386630b3e173c0c883b707160e5c1cd979f019e242c0188d03003a0b7c2148d8100be50ec3fc826280bf1cc42568c9b00be339200ec90b060622a4c6f872f19365444a1d8ce5003a3844109873080630044a7c8079007e03dc09a818702d605f433386630b9e06441db83972f3e242c1c3830307160e6c018817f005b2034674802d19a100c6114830900621ecc6c38bef1caa017c6de41918466218ca8a84290349061e2b0818704221f440be804f121505ae00894f9045e340c11793d081ef03dc0008137802253e405540f7802203dc00183b6825f0c4c18a8191112d03de00894f929921e6c01f8079026a51644b087d10f9a05f40278279085a1d6c22f88670d72225ca21812f01ee100406283b706960dfc0c6816a818b002c10f4079802253e430886050c3601e4b3483b703c604dc00080c4826f074430286110a225c24a6480a3007a1eac3cd800301c61f44b9d83ef06b604bc06a4079802201e4000861b0c0a1844a7c83b7018b0e5c1cd80ae80f3004430286110baa01e4a9c8003034d01e6008860529f253243cd86110baa186c01f87cd0eb60edc03c821f01ee1efc15f839c80f34dfc09b81d700f25ab406293e3312908be4068822838b121cbcf981f03be150c07e84a90852071210dc1c3070506462d2898e82870c340a18896830706449f240bd817a096209ad37f2cd2076a01fc01129f20eec0fc803f026902be15e881110321d046c38e551be6060c38880af2a410726a3987ef0fe2174c36c8890826b0eec0fa81f103f20044a7c821b076a08e4001813512c21f442dd81c30392117c054826f03dd082e0dc88110415086e1dd83b5039607340fc8011045e0bdc11c8003043604bc3e84239877607e4041422f87760ed40e581cd038e00440fc94f9001616eca64800304361f4409781c08267585c0994139827208ba11ac259046604520d6d169035a42aa118c45d12ae0c92093c25705b6049c1188881113104a6409880d025108a644686f88107020c00841b5802206ae3028082803b2ed45e08b91003a2fa203bc1ab00ee06d2113c7b30445086e3cd973b0a8d08562d280da84231584a2c413580065162062d37f026a6404c64402583f20044a7c80a1057626ec062872f015216ec012420f8016069a104c20f041231b2107c80f102a31c2104c80b18dd081e08a82bc840b18dc317822e8407096415e41fb85821512080d5c5020107de342832f065a451a0f9c20730a907ae93192c6836b44b40da9050801f003c2f08c510bde317a088c26d024904062a2819f0eda23c2015c79b005501b60808110805f00bcbe1806d23a9079e3f1875d022d057e448804180820a8a0acc15f02b107860a881d683b3579422b41c58f4a101a0dfc7e330cd056e199815a837b084446b411da35e46dc12a91b080ef083c04d87d30bc601da066c79b0f564e6437086eb311a184472e988509da1444c0585450a8204740e784fd05fa07dcb7a89bb25e24c048f7841b019905660ac90a483675394b3b834706e906c687781a92025050e1fb83fb0e5901ce83c814324250166bc6829505ee016403941afac1221940d74037a20e49f4963908f25c64ba48c8803702c2011406e82dd2d56108ca7341af806622bc1fe41aba20e4ac41ab915c834b1d4c3ac85408347070c02d8544833f1d4c3ac8544804b40a40129190833b4ac487c819f2315066e2a180530f4a56e44774133851604cc16740f982ca057489440d381f210dc06984d70e5a0d420cbc19701d50036028891b01c6038400680d483330844a6a40bd81e6073c05e41978b8a384202dc76d09e2016a0cad20f087644fa0c5c41f08264c6a0bac7e509662074bdb4173829a5d9429485e9301102f605e854282df05440ef4167a9ca0dd2004c1510f520022090d79f02a21ea4090415b894a0a440ad909e82c7077c0ee814d30110556bcf81df303e503c1ca94d52c121d8c477413b83ba0534bcf820d018e22bc1e6853f027501ee138869100f5050e022971a82775e7c17b820d018e23cc4a183c907cd04e609c8fc3032e42e209cc1a9032a3f7a099d505272a0bda095c09902590486c0f80fc814f3a0c77f81a91d65028605380a0819f1ea406740bd895202f208dc9950a95045e04880fc81a33ea40689074821f09a49ca8234820b0414953825724d5041612d8265249d040e0488193004603f2052c0a523c103f6b8888ef029a064a06dc5670aca0212069c6b1099903460d4905e819f0544aa1816680db200c862406b80da01ac1b540cd82ca4fe2060c20111b502fe22f854681730bdc07a96f729a600a402c824c816b57242bd40a5a20a06a48134071813201c204ad25d258e0b84847405b81220e040c9402b826e04d4a9c8142804b067488340178baa5fdc814819d2321004601280170002336402d80170056004440680b480b72064012801700023362012c0a5002e0004012805b0bca1c44262809519ca110c05f891911d6127440883eb1a061ff467d409580b600940528017000213142f28623005615b404a80010c465b3430b971f07364d14c6587610dc2136c2ce93252f16153cbc39048814b20640124093a64644840d6920680b7005c00080250056)) (q (ReplayFast.packedGroup 6 0x5e472e80fd0046602201cc36126c60a3c1ca805b2f3e06641dc83ef07ea225a019c02100020044a7c800d006607740b18e5d019a0c54ab6403380420004006825900120d9c1b480110f3653e40178511015200c4027814d030a045c04e85790fc257ac01995bd09fa176c059845f01be15d422e815d03da21b448f82b10be900ce1dc8143058500c63cd81fa805b09140f0980b024100860048011001a023c08a82592e9a11ec0f0813e801b004401682450fc600840e981d1038e002409886050c221444018803f0f5600042ea80a303765124070800306fa0eac022815b00a2036400686811316043c16e80390066108c20a8223068a14d41304033806619249fc4033b21e46cc12e883280630084016818d0312004412287e303a607440e38009026200c430286110a225c74ba997ad01ae540ca2083b90f56000400195810306028c0ad811900661f0c29d805900be07b443893fd00ee062c9919165020e4c5a03bd3f90e76024a02fd1fd241241dc900935d0329016695291cf253210549fc40338022181430887b6805b004402f8021038e002409880310c0a1844000839d0772010c39c400d81b2512400686808043004430286110c3a0024010803f0f3600b412296370066000c3e285652b66175c0f481c90f1607341d881f50baa028c29e84bf00d900ce0088009007e58dc0108605006600041d680c480670044004803f005a58dc3cd802103d205dc0e5838306ce07d43ad876d017e1f22016c03f004200c400886050c2200241aa8001073a0284051801680531ec4397402180620044004805901ea5bdc010802900ee159429e402980b203d400480110c0a0eb41c283b100625bdc01481cb005e503c308835500ee0d8c0008367014202e412485d501465fdc92e802d25c6423c8ae927d02c200ca02cc0770002004403c824500ee00bc018940f0c0a1844004808d07560d9c02c8299049217540518031281e00241d580110c0a18740e0408d8c0a083a03cc077000200bc01880110c0a0e741074077802200240da805f048a540c1cb838480cb503c12f405f8062004430d86050c221874057403d8c924fe4032812c806300fc01881d303a2071c004813100221814308836300020d9c01e85d5014606eca2483ab00060364340800d072a5c44092400d81c6003419b80d4807b00fc0048369000200443cd8031038e1814308861d007a0e54b048189051e53541dc805b0eb61dac18a956d0baa16dc0de817110fe225c09e83db2f6d00f601f800900020d8c008803103a6071c09886050c221874b8885d5014600f41d5811103dd00f6000848b03d60a844dd820b012a100a019c0dd06a500c6004803106c600ca01bc76d115e07cc2a44033806e002401880110c0a18741d883ad06be00cc11094c8806700c40088009006e18141d883ad03ea58dc0a7835f039a184430e94c90fe654542e987590eb610f404f847f0a920dc4060803307ea0ab201bc0110062054430d800906c6075c01781ab0736017c1dc40318022181430e8009007a05dc0e683ad26c607d4245802f007e00042dd800b006e5a4c2db820b0a6e00b4971803125b901b64ea89da806f00440048605007a00fc00081f526c600bc00585bb075a0d9c1d881cd0c3a16dc10580db24fa4ba41328036807f004430280ac807b0044004803d2c6e186c302861107361fcc00081e90ba611ec01f88b104ee0c341b5967f028e075a01fc27b0d7e02041b5403d802200fc29781d526fe051c027861b0c0a184430e800926c601b4107800b018a028c1d5833904ea01d415c803d0f8604240698119137500f6008803f26fe18143088009041e028c00583ab007a513a036c011007e07540a386050c221874004806d2b5a0dac18982bd00160bdc25f8208807f004430d800903ae00bc0da803f0756017e186967f03d100fe1b486110c0a075c28f800b018a028ca2780ed007a14dc0b4403d8e6e1c0a018c645137500beb1b8008805b43f48c681a1258d00762a180531356009400e899d0345009614794d2803b150c029810080130074000800903f204da00ec03f00120ebc0fa81f103f20044a7c94c90f3659ac2dd801d005e16dc0168253062609ac17d8025038600c41b0818d035e175403b98fe8063082c0db81f70d0a4564198925a804b004400481f929f253243cd803f03e207d400e85b7005a09e43e5875b04d60bec1878313005e59ac1d78383004900b606d802c805f0074004801103f253e4a6485bb007e0ebc0fa81f1005e5d4c0ec800b070a082c97392c723221fe40ff82b6805f1e6c18982b5005a036cb0085a500b6640a016c96108be1f4200ec009002207e4a7c94c90b7659ac3d5803f075e07d40f885110c22186c0e381cd039617540ce801d04164d8c19d881101350076086915d211e4b1c8c8815904f2586c1978141011a117c96e885b25ae2114b4b4009807e0044a7c807901ee04d40c3816b003a157c2b1802d076e0e5c1cd979f006222a4017803d2ece002201ec5630abe03fc0c785bd05f61cba004c665028a172c3978487001100be0a5980d0e5d00b607b8011003a158c2af803f00f204d40c3816b005e0e6cbcf8031005a19644858227007900b601f8079002203dc09a801d0abe158c0c3816b005e0e6c018805f02fe53e433285cb0b9e00b202fc30903ba) (q (ReplayFast.packedGroup 6 0x134008800f0012003400f80830abe00540148151048a048c0ed981f0772032c1ce8023006a17641a393e900f6180a01ac2450f520544af18709090e00dc07d857a80470044004800d001e007c00a8023010500a600a800f002200240068028806758dcb4982d4802b003c0088009001a007c0418659004258dc2af862302f614442c1940f2dc209ec139829d08b211fc458857508ba073c0ae823110ba215c42a887b118e21b40f680e701d217ec00a9224804300240078011001a007cb1b816f2d26008435080210012003c008800d02de00a600f80832d26008eb1b865905a90086004800f002200340b7801f010601ac010866503ba008c0bc4021801e0044004800d003e020c32c802100d6540cab68023abc61dfc1dc817303bd0086004800f0022003400f963703c25a4c458401f82f609dc1ba81510f5209140ed81df303e03c44ca83472eae152a007c00d0012004400786670cc6008c3cd836900020d9c014804f0112248c00f98df085257ac2ec401f80220034007866700460024331836900020d9c014804f01125ce4491801f039e05341b1879b0f56188c09880210a2203641dc80390f8610dca6685d90fc213b41b0805711ce18841ce961506525b54203829d03fa1a0c0198035007a05740b280d1024e437a01ec099025600f412b825d243900d601a80d90092047401f8043306e058482b81272181010e0688127237900fe8dd812720e100ce00f8011001a003c3338663004600241b4800106ce00a41dc804f124604c404480390bb20d841ce802106c60534b9c879b0f86239c03186ef039e04ccb6a96150af210dca6680350d3e03643d5859f097a188ca7c851107ba00fc01987650e7a254c46e804301ca507c3fc80670cd6022a021c049238e0474c1b4039803e0044006800f0cce198c011800906d200041b38029077200840e780d9009e248c1b187ab0c4604c428885d930ca15e41b08035073a0a7401c87372876011402181250402012c0f6886d123e014499887f90be9014601e941f05ba424a025d21323f646d420d825d00e50116022815d02ca44aa022d21302c2434a021c071006a0364021812b007a0412021d213274a47ec20d807280730f7401c803f084600cc9fc855b23a2241c3fc982e806705840b290c28053150c721805312461762011c00d001e198c3338009003e04c400894f90042008c0e78097033e150c02e8477085212a401483ab061a140c18098df0ff251cc23c846f0136029c1764029803e008c0e7800d001e199c008867d00520e1c1cb81c48053008c00f867d001e00340e780110cce150c2548429012e11dc07984dd2bc607141bf819b0d6a008c0068011003e073c2a1800f0cce025c23b866301e612a42148009026219f426e847908de0174af181c5037e0bd41bf819b02260db416b815b0c4653e401085112bee00a40588737287608bc01680e7025a07b4152886d0ff213da016d2190ff2340a014c3dd007200fc07587b10846156c404804b121d008e0068009002200b4011827712ce077a011c00f001a008c0088009005a540c0358667003e04c4a7c802103be0ee40a395ad072e0e6c29b82f700521cdca1d872f018620341828c0a80530f7401c8029007d008e0048011001a00b4035800f0cc6199c00f94f90046051cad6836b04ee09cc1dc80330fc60d840c6822b06fe0df42ec847508f211bc09d403f8362473201cd01921ea06a48e940338012008cad6801f00220034016814706d609dc17b950300d6003c3338537026253e401081290e5e00fa017c7370e85003e004801f02620044a7c8021001a00bc02681cf033e150c019879b06d200041b389c10a8a1f240188085067a13b42778be72892032c064868101465d6400782d901a900ce008800d003e00bca7c80bd057900be004801f02620044a7c8021001a00bc08a8be700725122017c02f003e060c09b80010bb6002401783ab026e0d9c0108001073a228400f8011001a04c40ef802d02660534a7c870900861f84276806304c200cc4dd803fa8761cdc1ee4033803e0044004800d004204c409b802d005e0eac000839d026653e401f899f006500fe201881710222ad40db4033a066444c0d491f0805f007c0088009001a00840988137000253e428181bb060200bc1b085d4805f1fe400081b9014a18bc6794023801a077a00fc011004200340048023009a00bc33380f3043a07a41d5801f03b6051c29b8737045100be0108011001a00bc0158001018900be010800d0012004401780870272081467781db0f6205440a397b1045100be006821c8043003401086670cc65d3423d96e103b9008600680090022008402680ed005e073c0cf8033138214f2019d4f9040e53e4ba68202805f0084076804d002253e4017800d02be00cc000800b01460454389807500731fe4679403380425b84a07801129f20034019847b0fe6045410b4033802253e4006820280430044a7c802f001a00240168021046a008cb8e97532f165eb403480d72a061eac3cd8001006603340f38117014608ac0aa83b902ea560401c853904c21a1a01cc01129f20034288803901f201640f6807710e2062c9fe8093264e086498b4039a42a47bc2e687f91bcd00ce00085d506c24faa011c00d03b900860068009002200843cd8369007200cc0ee80912e9a) (ReplayFast.packedGroup 6 0x18005161220340058001160e0044002c00530ae2bda002c0070076003c004800d0009003e0038afb098a003c578986d0ffa2bf458188e90a9e2be2007c00f15ba001c57d85e50f2a1ff4009400f800e2bec2f284c5116e520c3cb879f0c2e002c581800f15f9004e58183eb003224fc482937515f1001eafc8009000e0602004c38f00121eba002c1f90009003630580608017000c5824005800a198a004d4f900c1001e3fe8001001a002c009800716ca183c0044007802651e4005800d000e57e45b7401380160034000801316821c9ca8c8008802700040058b7b16b61e1c00687db00262d942758b750ee61bc433680152b16520c58b8add0636047a00ac00b00022dec40c860b16dd004e642881916dd002ea7c8015002e004c00587a32a321c9cc6a88191679004e00e86f70e1a00540068283002e19bc3ed800100362c44bd08939268e110c009401b8f460054000801a803b00045828001159e54543a9801b903263540854013962632140094017801a000400b801b15ba22dc3a9951515b224a456a401b801a0004582822d0e321e4c344893912824d2c11b88a32ea9005e0068001002e2b741cf801d045a006a00ec39f05060c1435b8b7680371a249ef8148802f003400b98b30002004c5a84017925200560008b0480272064085400d8fbe2bca005d857161900265bd8b1712522d3a003c00715ba2064000828715b253e45ae85df0dee00043ec98570ffa2d0c41a8b7a800f000400398572a2a1ff4a7c87531002177440c8b5d16862dec5bb8b5109d60792003c0010025001600280070016634c2e585cf00062c4c5a5860b0cce00040048b6712522c8a005c007000a172c03e4007800a001c2e794f90c16199cc5998d330ae559c123801f2e8613e40ed4009b1a662cc30586af06f65b6c0c4801f2ace054c0ef40078006002400580068013000c002800b1706173c2cf8b3516aa00245bc400b80020012004c77508820f54355857f1dfa1774c2140058016003400498d33166193ca6586230b3e53dcc6a94f927da01543b080050dc2005c0799743003e61e4013859d02a6020403f816d0d7a005200bc623000a193c2cf824703be020403f956702da1af42e48015876e00541c5801d00364af42f58016803b2c645928aed073e007200fc0972e850026c6998b30c9e532c9e186af06f663541be837f2db606343b09743048e020403f95670816093c23a82ad001208343a88224803b2e0458c8b250d822d4200dcb0d052e2c7200bc81316d100565ae8b11169224a4590400d80062c1c00180108017002c0068b07001a00464048b08801b002c006400f88861572006c6231eca006a005c60b0ccd002606381dc800f2034582400380220034007879b0012000c0bb94f9000207e40fa83b106ce16ec0058017002a001c27698850386151200ac36703ea0eb43cd8177002a1f0c22f8543275a013c0e188a527c5005e2b280db10f2013425f82f700d900563cd97230f9215143ad821a800f002400183ad00220034007800103f207d41b380070b7653e40bb8355003a005c22f80150a8500762b289cb01b5005e0048003075a0044006800f000207e400385bb29f21e6c1aa97230a8a00560e1820b002d001e008800d0006003c00081f903ea00241b3800b075a1e6c0bb801d002a00941c280070386016c08d401da7321694020401580220034001800f000207e40fa800906ce002c2dd836307620eb4a7c879b02ee0054b4981032c0214dc10592dd0e7649f200ac011001a000c007800103f207d40048367001616ec1d883ad29f2082c93e873725d1002e00585d503860854018400f802253e400181f90155001e07a801d03860e12001c009001e05ec006801100460084332800306be001c0b740038006008c00a80290022003c00680090002007c34096930ca500a6006800926fe04c40ed40158006003c0068009002a0042011c0110012003400780030002007c3ee817b0042157c32c85cb0b9e008c0148151048a0d7cc06981f131e5e7c1dc84872e22064c45798230fd202d2014c0110012003400780030002007c010865902f6173c019802380021f74b70816f2a060dac05d80b704e60e6ca8987072e965b02010c00f2a720044004800d000600040108397004605443d481db303e06ccbab98968047000c00780090002059a010c011001200340078003002a000400f88872b0e00ba00ac001003e0ee41cd940f00ca05bc03740038022003c00a856500121f142b08003001a00ac3cd817b004606ec010979f0b31008e00a800906c60d9c00894f9001a00ac00785610006083c2b287c50f3605ec2ea83610b4a00842cc88a9025e212c28180a1137226ea010c011001e00542b0800307710056004800f001a004400f80832c6e008400a866501de1a840048021001e05ec0068011003e020c00a8665000e0d7c077963729f2503cb7084cf2cfe044c01181cf289e04a439b87030b6a00a2011c0110012003400780830042503c00a86652dc2133cb3f811305ae58dc0bd800706be03bc14e82530c4653e409480230e6e00a407381ad02ae04b2014c02d23e5008e00894f900120034007801f01060084a0780150cca5b84267967f02f6001cb1b826d01de0a2cadb804700461fe44114023a51a065c94440158042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33505 : (runProg 6 (evenMask 217) (s33505,get4 s33505 0) p33505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h56 h64 h78 h79 h90 h95 h96 h106 h114 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3260 u95 95) u128 128),Z6806,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4286 u26 26) u90 90),Z7470,(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5201 u26 26) u90 90),Z1805,Z1805⟩,⟨(R u79 Z2431 79),(R Z5760 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3501,(R Z6973 u95 95),(R u68 Z172 68)⟩,⟨(R u53 Z1030 53),(R Z4561 u106 106),Z7650,(R u53 Z1030 53)⟩,⟨Z1970,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1970,Z1970⟩,⟨Z2585,Z5990,Z2585,Z2585⟩⟩,⟨⟨Z384,Z3719,Z7130,Z384⟩,⟨(R Z1181 u95 95),(R (R (R (R Z4793 u26 26) u78 78) u90 90) u114 114),(R Z7787 u95 95),(R Z1181 u95 95)⟩,⟨Z2154,(R (R Z5415 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u53 Z2762 53),Z6318,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z606,Z3882,Z7336,Z606⟩,⟨(R Z1495 u95 95),(R Z4901 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2316,Z5570,Z2316,Z2316⟩,⟨Z2999,Z6646,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3333,Z6840,(R u65 Z24 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4310 u26 26) u90 90),Z7501,(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),(R Z5248 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2448,Z5789,Z2448,Z2448⟩⟩,⟨⟨Z228,Z3575,Z7041,Z228⟩,⟨Z1082,Z4637,Z7675,Z1082⟩,⟨Z2004,(R (R Z5352 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u56 Z2667 56),Z6106,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3753,Z7158,(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z4817 u78 78),Z7830,(R u121 Z1276 121)⟩,⟨Z2213,Z5461,Z2213,Z2213⟩,⟨(R u117 Z2843 117),Z6402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z659,(R Z4017 u78 78),Z7381,Z659⟩,⟨Z1566,(R (R Z5080 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2349,Z5680,Z2349,Z2349⟩,⟨(R u121 Z3037 121),Z6719,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3384,Z6865,(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,Z4378,Z7553,Z954⟩,⟨(R u53 Z1879 53),(R Z5270 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2469,Z5816,Z2469,Z2469⟩⟩,⟨⟨(R Z302 u15 15),Z3620,Z7069,(R Z302 u15 15)⟩,⟨Z1117,Z4722,Z7728,Z1117⟩,⟨(R u56 Z2033 56),(R (R Z5372 u26 26) u90 90),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2722 53),Z6158,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3792,Z7200,(R Z518 u15 15)⟩,⟨Z1369,(R Z4854 u78 78),Z1369,Z1369⟩,⟨Z2236,(R Z5496 u114 114),Z2236,Z2236⟩,⟨(R u57 Z2917 57),Z6487,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z678,Z4182,Z7421,Z678⟩,⟨Z1680,Z5112,Z1680,Z1680⟩,⟨Z2365,(R Z5709 u106 106),Z2365,Z2365⟩,⟨Z3092,Z6742,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3445,Z6897,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z4505,(R Z7601 u95 95),(R u4 Z986 4)⟩,⟨Z1939,(R Z5300 u114 114),Z1939,Z1939⟩,⟨(R Z2501 u128 128),Z5852,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3675,Z7103,(R u4 Z345 4)⟩,⟨Z1146,(R Z4773 u78 78),Z7757,Z1146⟩,⟨(R Z2081 u120 120),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2744 117),Z6234,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3840,Z7272,(R u4 Z561 4)⟩,⟨(R u96 Z1426 96),(R Z4876 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2274,Z5535,Z2274,Z2274⟩,⟨(R u121 Z2937 121),(R Z6586 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4253 u26 26) u90 90),Z7448,(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5171,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2403,Z5731,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6775,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u56 Z3266 56) 64),Z6819,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4292 u26 26) u90 90) u114 114),Z7475,(R u65 Z851 65)⟩,⟨Z1815,(R (R Z5206 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u79 Z2436 79),(R Z5766 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3530,Z6978,(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4577 u106 106),(R Z7656 u95 95),(R u53 Z1043 53)⟩,⟨Z1974,(R (R Z5326 u26 26) u90 90),Z1974,Z1974⟩,⟨Z2635,Z6006,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z395 1),Z3726,Z7134,(R u1 Z395 1)⟩,⟨(R u56 Z1195 56),(R (R (R Z4798 u26 26) u78 78) u90 90),Z7804,(R u56 Z1195 56)⟩,⟨Z2159,Z5428,Z2159,Z2159⟩,⟨(R u117 Z2789 117),Z6334,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3886,Z7341,(R u79 Z637 79)⟩,⟨(R Z1499 u95 95),Z5058,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2321,Z5586,Z2321,Z2321⟩,⟨(R u57 Z3003 57),Z6662,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z6844,(R u65 Z29 65)⟩,⟨Z922,(R Z4329 u106 106),Z7510,Z922⟩,⟨(R u68 Z1851 68),Z5255,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2457 64),(R Z5796 u114 114),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z249,Z3585,Z7049,Z249⟩,⟨Z1093,Z4668,Z7682,Z1093⟩,⟨Z2010,(R (R Z5356 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u56 Z2673 56),Z6121,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z453,Z3763,Z7163,Z453⟩,⟨(R Z1282 u90 90),(R Z4838 u78 78),Z7838,(R Z1282 u90 90)⟩,⟨Z2219,(R Z5465 u106 106),Z2219,Z2219⟩,⟨(R u117 Z2847 117),Z6418,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z663,(R Z4037 u78 78),Z7390,Z663⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5085 u26 26) u90 90),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2353,(R Z5687 u114 114),Z2353,Z2353⟩,⟨(R u121 Z3041 121),Z6726,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,Z6871,(R u4 (R u1 Z91 1) 4)⟩,⟨Z964,Z4386,Z7568,Z964⟩,⟨(R u117 Z1903 117),Z5278,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u64 Z2473 64),Z5822,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3635,(R Z7073 u95 95),(R u79 Z315 79)⟩,⟨Z1122,Z4729,(R Z7738 u95 95),Z1122⟩,⟨(R u56 Z2042 56),(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u53 Z2729 53),Z6178,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z529,Z3806,Z7221,Z529⟩,⟨(R Z1388 u95 95),(R (R Z4859 u78 78) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2240,Z5501,Z2240,Z2240⟩,⟨(R u57 Z2922 57),Z6526,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4206,Z7427,(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5130,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2376,(R Z5716 u106 106),Z2376,Z2376⟩,⟨(R Z3099 u128 128),Z6746,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3456,Z6915,(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z4514 u106 106),Z7619,(R u68 Z999 68)⟩,⟨Z1948,Z5305,Z1948,Z1948⟩,⟨(R Z2506 u128 128),(R Z5861 u114 114),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3683,Z7110,(R u4 Z352 4)⟩,⟨Z1154,(R Z4777 u78 78),Z7764,Z1154⟩,⟨(R u57 Z2089 57),(R (R Z5396 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2749 117),Z6266,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3861,Z7288,(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),(R Z4881 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,(R Z5543 u106 106),Z2285,Z2285⟩,⟨(R u121 Z2942 121),Z6602,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4265 u26 26) u90 90),(R Z7453 u95 95),(R (R Z781 u15 15) u32 32)⟩,⟨Z1776,Z5184,Z1776,Z1776⟩,⟨Z2409,(R Z5740 u114 114),Z2409,Z2409⟩,⟨Z3203,Z6782,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u56 Z3272 56) 64),Z6823,(R u1 Z15 1)⟩,⟨Z871,(R (R Z4302 u26 26) u90 90),Z7480,Z871⟩,⟨(R u4 Z1822 4),Z5219,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u79 Z2440 79),(R (R Z5774 u106 106) u114 114),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u65 Z206 65),Z3538,(R Z7005 u95 95),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z4586 u106 106),Z7661,(R u117 Z1059 117)⟩,⟨Z1981,(R (R Z5331 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2649,Z6022,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z402 1),Z3732,(R Z7141 u95 95),(R u1 Z402 1)⟩,⟨(R u96 Z1216 96),(R Z4804 u78 78),Z7812,(R u96 Z1216 96)⟩,⟨Z2189,Z5446,Z2189,Z2189⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6350,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u79 Z641 79),(R Z3984 u78 78),Z7358,(R u79 Z641 79)⟩,⟨Z1510,Z5070,Z1510,Z1510⟩,⟨Z2330,(R Z5664 u106 106),Z2330,Z2330⟩,⟨(R u57 Z3013 57),Z6678,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R Z6850 u95 95),(R u65 Z33 65)⟩,⟨Z940,Z4337,Z7523,Z940⟩,⟨(R u68 Z1859 68),Z5260,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2461,(R Z5804 u114 114),Z2461,Z2461⟩⟩,⟨⟨Z264,Z3593,Z7057,Z264⟩,⟨Z1101,(R Z4689 u114 114),Z7693,Z1101⟩,⟨Z2024,(R (R Z5362 u26 26) u90 90),Z2024,Z2024⟩,⟨Z2700,Z6130,Z2700,Z2700⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3780,Z7170,(R (R Z487 u78 78) u90 90)⟩,⟨Z1349,(R Z4846 u78 78),Z7846,Z1349⟩,⟨Z2224,Z5479,Z2224,Z2224⟩,⟨(R u56 Z2869 56),Z6450,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z667,(R (R Z4126 u26 26) u90 90),Z7399,Z667⟩,⟨(R u96 Z1649 96),Z5090,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2357,(R Z5693 u114 114),Z2357,Z2357⟩,⟨(R u64 Z3069 64),Z6733,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,Z6878,(R u68 (R u65 Z117 65) 68)⟩,⟨Z969,Z4470,Z7574,Z969⟩,⟨(R u117 Z1911 117),Z5285,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2484,Z5831,Z2484,Z2484⟩⟩,⟨⟨(R u79 Z322 79),Z3645,Z7079,(R u79 Z322 79)⟩,⟨Z1126,(R Z4753 u78 78),Z7743,Z1126⟩,⟨Z2060,(R (R (R Z5381 u26 26) u90 90) u106 106),Z2060,Z2060⟩,⟨(R u53 Z2736 53),Z6202,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3826,Z7234,(R u79 Z538 79)⟩,⟨(R Z1392 u95 95),(R (R Z4865 u78 78) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2245,Z5508,Z2245,Z2245⟩,⟨(R u57 Z2929 57),Z6546,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4221,Z7431,(R u79 Z744 79)⟩,⟨Z1723,(R Z5148 u106 106),Z1723,Z1723⟩,⟨(R Z2395 u106 106),Z5720,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3103 u128 128),Z6760,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3471,Z6938,(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),Z4541,Z7639,(R u68 Z1008 68)⟩,⟨Z1954,Z5312,Z1954,Z1954⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5868,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3691,Z7114,(R u68 Z366 68)⟩,⟨Z1162,(R (R (R Z4784 u26 26) u78 78) u90 90),(R Z7772 u95 95),Z1162⟩,⟨(R u121 Z2125 121),(R (R Z5401 u26 26) u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6280,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,(R Z7298 u95 95),(R u68 Z583 68)⟩,⟨Z1459,(R Z4887 u78 78),Z1459,Z1459⟩,⟨(R Z2291 u106 106),Z5551,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2946,Z6614,Z2946,Z2946⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4274 u26 26) u90 90) u106 106),(R Z7458 u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1789,Z5192,Z1789,Z1789⟩,⟨Z2418,Z5750,Z2418,Z2418⟩,⟨(R Z3207 u128 128),Z6787,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u56 Z3281 56) 64),Z6827,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z4306 u26 26) u90 90),Z7486,(R Z888 u26 26)⟩,⟨(R u4 Z1831 4),Z5232,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2444,(R Z5782 u106 106),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z213 65),Z3547,Z7023,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),Z4609,Z7669,(R u117 Z1067 117)⟩,⟨Z1990,(R (R Z5335 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2661,Z6070,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z422 65),Z3738,Z7150,(R u65 Z422 65)⟩,⟨Z1235,(R Z4810 u78 78),Z7821,Z1235⟩,⟨Z2198,Z5453,Z2198,Z2198⟩,⟨(R u53 Z2819 53),Z6374,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z655,(R (R (R Z3988 u26 26) u78 78) u90 90),Z7375,Z655⟩,⟨Z1535,(R (R Z5076 u26 26) u90 90),Z1535,Z1535⟩,⟨Z2345,(R Z5671 u106 106),Z2345,Z2345⟩,⟨(R u121 Z3027 121),Z6702,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3375,(R Z6854 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,Z4358,(R Z7535 u95 95),Z947⟩,⟨(R u68 Z1864 68),Z5266,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2465,Z5809,Z2465,Z2465⟩⟩,⟨⟨(R Z279 u78 78),Z3606,Z7063,(R Z279 u78 78)⟩,⟨Z1110,Z4704,Z7719,Z1110⟩,⟨Z2028,(R (R (R Z5367 u26 26) u90 90) u114 114),Z2028,Z2028⟩,⟨(R (R Z2715 u114 114) u120 120),Z6146,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z493,Z3786,Z7191,Z493⟩,⟨Z1361,(R Z4850 u78 78),Z1361,Z1361⟩,⟨Z2230,Z5487,Z2230,Z2230⟩,⟨(R u56 Z2878 56),Z6466,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z671,Z4154,Z7413,Z671⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5101,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2361,Z5701,Z2361,Z2361⟩,⟨Z3076,Z6738,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3425,Z6888,(R u4 Z150 4)⟩,⟨(R u4 Z978 4),Z4482,Z7586,(R u4 Z978 4)⟩,⟨Z1924,(R Z5292 u114 114),Z1924,Z1924⟩,⟨Z2491,(R Z5838 u114 114),Z2491,Z2491⟩⟩,⟨⟨(R u4 Z335 4),Z3652,Z7091,(R u4 Z335 4)⟩,⟨Z1134,(R Z4765 u78 78),Z7751,Z1134⟩,⟨Z2071,(R (R Z5387 u26 26) u90 90),Z2071,Z2071⟩,⟨(R u117 Z2740 117),Z6218,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R Z7248 u95 95),(R u4 Z554 4)⟩,⟨(R Z1418 u26 26),(R Z4869 u78 78),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2266,Z5531,Z2266,Z2266⟩,⟨(R u121 Z2933 121),(R Z6577 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4245,Z7442,(R u79 Z753 79)⟩,⟨Z1735,(R Z5156 u106 106),Z1735,Z1735⟩,⟨(R (R Z2399 u78 78) u106 106),Z5725,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6768,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3493,Z6944,(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z4553 u106 106),Z7646,(R u68 Z1015 68)⟩,⟨Z1964,(R (R (R Z5317 u26 26) u90 90) u106 106),Z1964,Z1964⟩,⟨Z2576,Z5970,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z373 68),Z3712,Z7124,(R u68 Z373 68)⟩,⟨(R Z1177 u95 95),(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),(R Z7780 u95 95),(R Z1177 u95 95)⟩,⟨Z2141,(R (R (R Z5407 u26 26) u90 90) u114 114),Z2141,Z2141⟩,⟨(R u53 Z2758 53),Z6304,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3878,Z7304,(R u68 Z590 68)⟩,⟨Z1472,(R (R Z4893 u78 78) u114 114),Z1472,Z1472⟩,⟨Z2295,Z5558,Z2295,Z2295⟩,⟨(R u57 Z2952 57),Z6630,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4281 u26 26) u90 90),Z7464,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1797,(R (R Z5197 u26 26) u90 90),Z1797,Z1797⟩,⟨(R Z2426 u15 15),(R (R Z5755 u106 106) u114 114),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u64 Z3221 64),Z6791,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3261 u95 95) u128 128),Z6808,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4288 u26 26) u90 90),Z7471,(R u65 Z843 65)⟩,⟨Z1808,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1808,Z1808⟩,⟨Z2433,(R Z5761 u106 106),Z2433,Z2433⟩⟩,⟨⟨(R u68 Z173 68),Z3503,Z6974,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z4562 u106 106),(R Z7652 u95 95),(R u53 Z1032 53)⟩,⟨Z1971,(R (R Z5322 u26 26) u90 90),Z1971,Z1971⟩,⟨Z2613,Z5992,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3721,Z7131,Z387⟩,⟨Z1182,(R (R (R Z4794 u26 26) u78 78) u90 90),(R Z7789 u95 95),Z1182⟩,⟨Z2156,(R (R Z5416 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u53 Z2763 53),Z6322,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z609,Z3883,Z7337,Z609⟩,⟨(R Z1496 u95 95),(R Z4902 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2318,Z5571,Z2318,Z2318⟩,⟨(R u57 Z3000 57),Z6654,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3335,Z6841,(R u65 Z25 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4312 u26 26) u90 90),Z7502,(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),Z5250,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2454,Z5793,Z2454,Z2454⟩⟩,⟨⟨Z242,Z3579,Z7042,Z242⟩,⟨Z1087,Z4638,Z7676,Z1087⟩,⟨Z2007,(R (R (R Z5353 u26 26) u90 90) u106 106),Z2007,Z2007⟩,⟨Z2668,Z6109,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z3754,Z7159,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z4818 u78 78),Z7833,(R u121 Z1277 121)⟩,⟨Z2214,Z5462,Z2214,Z2214⟩,⟨(R u117 Z2844 117),Z6406,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z660,(R Z4024 u78 78),Z7384,Z660⟩,⟨Z1568,(R (R Z5081 u26 26) u90 90),Z1568,Z1568⟩,⟨Z2350,Z5684,Z2350,Z2350⟩,⟨(R u121 Z3038 121),Z6721,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3385,Z6866,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R Z4381 u106 106),Z7562,Z956⟩,⟨(R u53 Z1885 53),(R Z5274 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u64 Z2470 64),(R Z5817 u114 114),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z303 u15 15),Z3621,Z7070,(R Z303 u15 15)⟩,⟨Z1118,Z4725,Z7730,Z1118⟩,⟨(R u56 Z2036 56),(R (R (R Z5373 u26 26) u90 90) u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z523,Z3801,Z7205,Z523⟩,⟨Z1375,(R Z4856 u78 78),Z1375,Z1375⟩,⟨Z2237,(R Z5497 u114 114),Z2237,Z2237⟩,⟨(R u57 Z2918 57),Z6502,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4186,Z7424,(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),Z5114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2366,(R Z5712 u106 106),Z2366,Z2366⟩,⟨Z3093,Z6743,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3446,Z6899,(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z4508,(R Z7602 u95 95),(R u4 Z987 4)⟩,⟨Z1942,(R Z5301 u114 114),Z1942,Z1942⟩,⟨(R Z2503 u128 128),(R Z5855 u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3677,Z7107,(R u4 Z346 4)⟩,⟨Z1151,(R (R Z4774 u78 78) u106 106),Z7759,Z1151⟩,⟨(R Z2082 u120 120),(R (R Z5392 u26 26) u90 90),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2745 117),Z6238,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3841,Z7273,(R u4 Z563 4)⟩,⟨(R u96 Z1427 96),(R (R Z4877 u78 78) u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2275,Z5539,Z2275,Z2275⟩,⟨(R u121 Z2938 121),(R Z6589 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,(R (R Z4254 u26 26) u90 90),Z7449,Z758⟩,⟨(R (R Z1764 u106 106) u114 114),Z5173,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2404,(R Z5732 u114 114),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6776,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3267 64),(R Z6820 u95 95),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4293 u26 26) u90 90),Z7476,(R u65 Z854 65)⟩,⟨Z1816,(R (R Z5207 u26 26) u90 90),Z1816,Z1816⟩,⟨(R u79 Z2437 79),(R Z5767 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,Z6980,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z4578 u106 106),(R Z7657 u95 95),(R u117 Z1053 117)⟩,⟨Z1975,(R (R Z5328 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2636,Z6010,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z396 1),Z3727,Z7135,(R u1 Z396 1)⟩,⟨(R Z1203 u32 32),(R Z4801 u78 78),Z7805,(R Z1203 u32 32)⟩,⟨Z2160,Z5429,Z2160,Z2160⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z638 79),Z3889,Z7349,(R u79 Z638 79)⟩,⟨Z1500,Z5059,Z1500,Z1500⟩,⟨Z2322,Z5656,Z2322,Z2322⟩,⟨(R u57 Z3010 57),Z6666,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z6845,(R u65 Z30 65)⟩,⟨Z926,(R Z4330 u106 106),Z7518,Z926⟩,⟨(R u68 Z1853 68),Z5256,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2458,Z5797,Z2458,Z2458⟩⟩,⟨⟨Z250,Z3586,Z7051,Z250⟩,⟨Z1095,Z4672,Z7683,Z1095⟩,⟨Z2013,(R (R (R Z5357 u26 26) u90 90) u114 114),Z2013,Z2013⟩,⟨(R u56 Z2677 56),Z6122,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R Z461 u26 26),Z3775,Z7165,(R Z461 u26 26)⟩,⟨Z1341,(R (R Z4839 u78 78) u106 106),Z7840,Z1341⟩,⟨Z2220,(R Z5471 u106 106),Z2220,Z2220⟩,⟨(R u117 Z2848 117),Z6422,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z664,(R Z4038 u78 78),Z7392,Z664⟩,⟨(R u96 Z1643 96),(R (R Z5086 u26 26) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2354,Z5688,Z2354,Z2354⟩,⟨Z3052,Z6727,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,Z6872,(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4398 u114 114),(R Z7569 u95 95),Z966⟩,⟨(R u117 Z1905 117),Z5282,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u64 Z2474 64),(R Z5827 u114 114),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u79 Z316 79),Z3641,Z7076,(R u79 Z316 79)⟩,⟨Z1123,Z4730,(R Z7739 u95 95),Z1123⟩,⟨(R u56 Z2044 56),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u53 Z2731 53),Z6182,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3808,Z7228,(R u79 Z531 79)⟩,⟨(R Z1389 u95 95),(R (R Z4860 u78 78) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z5502,Z2241,Z2241⟩,⟨(R u57 Z2926 57),(R Z6534 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4209,Z7428,(R u79 Z738 79)⟩,⟨(R u65 Z1700 65),Z5131,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2377,Z5717,Z2377,Z2377⟩,⟨(R Z3100 u128 128),Z6752,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3458,Z6928,(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4517,Z7625,(R u68 Z1002 68)⟩,⟨Z1949,Z5306,Z1949,Z1949⟩,⟨Z2507,(R Z5862 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u4 Z353 4),Z3684,Z7111,(R u4 Z353 4)⟩,⟨Z1155,(R Z4779 u78 78),Z7766,Z1155⟩,⟨(R u57 Z2095 57),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2751 117),Z6270,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3862,Z7295,(R u68 Z577 68)⟩,⟨(R Z1444 u90 90),(R Z4882 u78 78),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2287,(R Z5544 u106 106),Z2287,Z2287⟩,⟨(R u121 Z2943 121),Z6606,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4266 u26 26) u90 90),(R Z7455 u95 95),(R (R Z782 u15 15) u32 32)⟩,⟨Z1782,Z5186,Z1782,Z1782⟩,⟨Z2412,Z5744,Z2412,Z2412⟩,⟨Z3204,Z6783,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u56 Z3275 56) 64),Z6824,(R u1 Z16 1)⟩,⟨Z877,(R (R Z4303 u26 26) u90 90),Z7481,Z877⟩,⟨(R u4 Z1825 4),Z5220,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2441,(R (R Z5776 u106 106) u114 114),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z207 65),Z3539,Z7014,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),Z4589,Z7663,(R u117 Z1062 117)⟩,⟨Z1982,(R (R Z5332 u26 26) u90 90),Z1982,Z1982⟩,⟨Z2657,Z6030,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),Z3733,(R Z7142 u95 95),(R u65 Z415 65)⟩,⟨(R u96 Z1219 96),(R Z4805 u78 78),Z7813,(R u96 Z1219 96)⟩,⟨Z2191,Z5447,Z2191,Z2191⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6354,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z3985 u26 26) u78 78) u90 90),(R Z7366 u95 95),(R Z650 u78 78)⟩,⟨Z1520,Z5072,Z1520,Z1520⟩,⟨Z2334,(R Z5665 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3014 57),Z6682,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z6851 u95 95),(R u65 Z34 65)⟩,⟨Z942,(R Z4346 u114 114),Z7525,Z942⟩,⟨(R u68 Z1860 68),Z5261,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u64 Z2462 64),(R Z5805 u114 114),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z270,Z3594,Z7058,Z270⟩,⟨Z1104,(R Z4690 u114 114),(R Z7698 u95 95),Z1104⟩,⟨Z2025,(R (R (R Z5363 u26 26) u90 90) u106 106),Z2025,Z2025⟩,⟨Z2701,Z6132,Z2701,Z2701⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3782,Z7176,(R (R Z490 u90 90) u106 106)⟩,⟨Z1352,(R Z4847 u78 78),Z1352,Z1352⟩,⟨Z2225,Z5480,Z2225,Z2225⟩,⟨(R u56 Z2871 56),Z6454,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z668,(R (R Z4128 u26 26) u90 90),Z7407,Z668⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5092 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2358,(R Z5695 u114 114),Z2358,Z2358⟩,⟨(R u64 Z3070 64),Z6734,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,Z6879,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z4473 u106 106),Z7576,Z970⟩,⟨(R u117 Z1913 117),Z5289,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2485,Z5835,Z2485,Z2485⟩⟩,⟨⟨(R u79 Z327 79),Z3647,Z7080,(R u79 Z327 79)⟩,⟨Z1127,(R Z4756 u78 78),Z7745,Z1127⟩,⟨Z2061,(R (R Z5382 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u117 Z2737 117),Z6206,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z543,Z3827,Z7236,Z543⟩,⟨(R Z1393 u95 95),(R (R Z4866 u78 78) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2248,Z5521,Z2248,Z2248⟩,⟨(R u121 Z2930 121),Z6550,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4222,Z7432,(R u79 Z746 79)⟩,⟨Z1726,(R Z5152 u106 106),Z1726,Z1726⟩,⟨(R (R Z2396 u78 78) u106 106),Z5722,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),Z6762,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3472,Z6940,(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),Z4542,Z7641,(R u68 Z1010 68)⟩,⟨Z1959,(R (R Z5313 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3696,Z7115,(R u68 Z367 68)⟩,⟨Z1165,(R (R (R Z4785 u26 26) u78 78) u90 90),(R Z7774 u95 95),Z1165⟩,⟨(R u121 Z2126 121),(R (R Z5402 u26 26) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6282,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z586 68),Z3875,Z7301,(R u68 Z586 68)⟩,⟨Z1469,(R Z4888 u78 78),Z1469,Z1469⟩,⟨(R Z2292 u106 106),Z5552,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2948 57),Z6618,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4276 u26 26) u90 90) u106 106),(R Z7459 u95 95),(R u79 Z791 79)⟩,⟨Z1790,(R (R Z5193 u26 26) u90 90),Z1790,Z1790⟩,⟨(R Z2423 u15 15),Z5751,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3208 u128 128),Z6788,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R Z3287 u32 32) 64),Z6829,(R u65 Z21 65)⟩,⟨(R Z890 u26 26),(R (R Z4307 u26 26) u90 90),Z7491,(R Z890 u26 26)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u79 Z2445 79),(R Z5786 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3548,Z7025,(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z4610,Z7670,(R u117 Z1069 117)⟩,⟨Z1995,(R (R Z5337 u26 26) u90 90),Z1995,Z1995⟩,⟨Z2663,Z6078,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),Z3739,Z7154,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z4814 u78 78),Z7823,(R u57 Z1248 57)⟩,⟨Z2207,(R Z5454 u106 106),Z2207,Z2207⟩,⟨(R u53 Z2820 53),Z6378,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z656,(R Z3992 u78 78),Z7377,Z656⟩,⟨(R u96 Z1541 96),(R (R Z5077 u26 26) u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2346,Z5673,Z2346,Z2346⟩,⟨(R u121 Z3028 121),Z6716,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3376,Z6857,(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,Z4361,(R Z7536 u95 95),Z948⟩,⟨Z1865,Z5267,Z1865,Z1865⟩,⟨(R u64 Z2466 64),Z5810,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3609,Z7064,(R Z280 u78 78)⟩,⟨Z1113,Z4706,Z7721,Z1113⟩,⟨Z2029,(R (R Z5368 u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2716 u114 114),Z6150,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z514 u15 15),Z3787,Z7192,(R Z514 u15 15)⟩,⟨Z1363,(R Z4851 u78 78),Z1363,Z1363⟩,⟨Z2232,Z5489,Z2232,Z2232⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6470,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨Z672,Z4158,Z7415,Z672⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5103,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2362,Z5705,Z2362,Z2362⟩,⟨Z3086,(R Z6739 u95 95),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3427,Z6889,(R u4 Z151 4)⟩,⟨(R u4 Z980 4),Z4485,(R Z7588 u95 95),(R u4 Z980 4)⟩,⟨Z1928,Z5293,Z1928,Z1928⟩,⟨Z2493,(R Z5842 u114 114),Z2493,Z2493⟩⟩,⟨⟨(R u4 Z339 4),Z3671,Z7095,(R u4 Z339 4)⟩,⟨Z1135,(R Z4767 u78 78),Z7754,Z1135⟩,⟨(R Z2077 u120 120),(R (R Z5388 u26 26) u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2741 117),Z6222,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,Z7251,(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z4871 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R Z5532 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2934 121),(R Z6579 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4248,(R Z7444 u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1739,Z5158,Z1739,Z1739⟩,⟨(R (R Z2400 u78 78) u106 106),Z5727,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6769,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3495,Z6949,(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z4554 u106 106),Z7647,(R u68 Z1016 68)⟩,⟨Z1965,(R (R Z5318 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2581,Z5974,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z377 68),Z3713,Z7126,(R u68 Z377 68)⟩,⟨Z1178,(R (R (R Z4790 u26 26) u78 78) u90 90),(R Z7782 u95 95),Z1178⟩,⟨Z2145,(R (R Z5409 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3879,Z7305,(R u68 Z592 68)⟩,⟨Z1473,(R Z4895 u78 78),Z1473,Z1473⟩,⟨Z2299,Z5563,Z2299,Z2299⟩,⟨(R u57 Z2954 57),Z6634,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4282 u26 26) u90 90),Z7466,(R u96 Z804 96)⟩,⟨Z1799,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1799,Z1799⟩,⟨Z2428,(R Z5756 u106 106),Z2428,Z2428⟩,⟨Z3237,Z6794,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3263 u95 95),(R Z6809 u95 95),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4289 u26 26) u90 90) u114 114),Z7472,(R u65 Z845 65)⟩,⟨Z1813,(R (R Z5203 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u79 Z2434 79),(R Z5763 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3527,Z6975,(R u68 Z174 68)⟩,⟨(R u53 Z1033 53),(R Z4564 u106 106),(R Z7653 u95 95),(R u53 Z1033 53)⟩,⟨Z1972,(R (R Z5324 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2623,Z5998,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3722,Z7132,(R u1 Z389 1)⟩,⟨(R u56 Z1186 56),(R (R (R Z4796 u26 26) u78 78) u90 90),(R Z7792 u95 95),(R u56 Z1186 56)⟩,⟨Z2157,(R (R Z5417 u26 26) u90 90),Z2157,Z2157⟩,⟨(R u117 Z2787 117),Z6326,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z621 u15 15),Z3884,Z7339,(R Z621 u15 15)⟩,⟨(R Z1497 u95 95),(R Z4903 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2319,Z5584,Z2319,Z2319⟩,⟨(R u57 Z3001 57),Z6657,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,Z6842,(R u65 Z26 65)⟩,⟨(R (R Z916 u90 90) u114 114),Z4325,Z7506,(R (R Z916 u90 90) u114 114)⟩,⟨Z1839,Z5251,Z1839,Z1839⟩,⟨Z2455,Z5794,Z2455,Z2455⟩⟩,⟨⟨Z243,Z3581,Z7043,Z243⟩,⟨Z1088,Z4641,Z7678,Z1088⟩,⟨Z2008,(R (R Z5354 u26 26) u90 90),Z2008,Z2008⟩,⟨Z2670,Z6110,Z2670,Z2670⟩⟩,⟨⟨Z436,Z3756,Z7160,Z436⟩,⟨(R u121 Z1279 121),(R Z4823 u78 78),Z7834,(R u121 Z1279 121)⟩,⟨Z2215,Z5463,Z2215,Z2215⟩,⟨(R u117 Z2845 117),Z6410,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z661,(R (R Z4027 u78 78) u114 114),Z7385,Z661⟩,⟨Z1571,(R (R (R Z5082 u26 26) u90 90) u114 114),Z1571,Z1571⟩,⟨Z2351,Z5685,Z2351,Z2351⟩,⟨(R u121 Z3039 121),(R Z6722 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,Z6867,(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R Z4382 u106 106),Z7564,Z958⟩,⟨(R u53 Z1888 53),(R Z5275 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u64 Z2471 64),Z5818,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z304,Z3632,Z7071,Z304⟩,⟨Z1119,Z4726,(R Z7733 u95 95),Z1119⟩,⟨(R u56 Z2038 56),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u53 Z2725 53),Z6164,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3803,Z7213,(R u79 Z525 79)⟩,⟨Z1377,(R Z4857 u78 78),Z1377,Z1377⟩,⟨Z2238,(R Z5498 u114 114),Z2238,Z2238⟩,⟨(R u57 Z2920 57),Z6510,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4189 u26 26) u90 90),(R Z7425 u95 95),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),Z5127,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2367,(R Z5714 u106 106),Z2367,Z2367⟩,⟨Z3094,Z6744,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3451,Z6905,(R u4 Z157 4)⟩,⟨(R u4 Z989 4),Z4510,Z7610,(R u4 Z989 4)⟩,⟨Z1945,(R Z5302 u114 114),Z1945,Z1945⟩,⟨(R Z2504 u128 128),(R Z5856 u114 114),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3679,Z7108,(R u4 Z347 4)⟩,⟨Z1152,(R Z4775 u78 78),Z7761,Z1152⟩,⟨Z2083,(R (R Z5394 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u117 Z2747 117),Z6246,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,Z7279,(R u4 Z564 4)⟩,⟨Z1430,(R Z4878 u78 78),Z1430,Z1430⟩,⟨Z2276,Z5540,Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R Z6593 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4257 u26 26) u90 90),Z7450,(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨Z2406,Z5736,Z2406,Z2406⟩,⟨Z3158,Z6777,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u56 Z3269 56) 64),Z6821,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4294 u26 26) u90 90),Z7477,Z859⟩,⟨Z1817,(R Z5212 u106 106),Z1817,Z1817⟩,⟨Z2438,(R Z5772 u106 106),Z2438,Z2438⟩⟩,⟨⟨(R u1 Z186 1),Z3533,Z6988,(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4584 u106 106),(R Z7658 u95 95),(R u117 Z1056 117)⟩,⟨Z1976,(R (R Z5329 u26 26) u90 90),Z1976,Z1976⟩,⟨Z2639,Z6017,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3729,(R Z7137 u95 95),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R Z4802 u78 78),Z7806,(R u96 Z1210 96)⟩,⟨Z2161,Z5443,Z2161,Z2161⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6338,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u79 Z639 79),Z3906,(R Z7353 u95 95),(R u79 Z639 79)⟩,⟨Z1508,Z5061,Z1508,Z1508⟩,⟨Z2325,(R Z5657 u114 114),Z2325,Z2325⟩,⟨(R u57 Z3011 57),Z6668,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z6846,(R u65 Z31 65)⟩,⟨Z935,Z4333,Z7520,Z935⟩,⟨(R u68 Z1854 68),Z5257,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2459,Z5800,Z2459,Z2459⟩⟩,⟨⟨Z251,Z3589,Z7053,Z251⟩,⟨Z1098,(R Z4682 u114 114),Z7685,Z1098⟩,⟨Z2021,(R (R Z5360 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u56 Z2679 56),Z6123,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z462,Z3776,Z7167,Z462⟩,⟨Z1346,(R Z4841 u78 78),Z7843,Z1346⟩,⟨Z2221,Z5474,Z2221,Z2221⟩,⟨(R Z2857 u120 120),Z6426,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z665,(R Z4046 u78 78),Z7393,Z665⟩,⟨(R u96 Z1644 96),(R (R Z5087 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2355,Z5691,Z2355,Z2355⟩,⟨(R u64 Z3063 64),Z6729,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,Z6874,(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,Z4402,Z7572,Z967⟩,⟨(R u117 Z1907 117),Z5283,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2481,Z5829,Z2481,Z2481⟩⟩,⟨⟨Z317,Z3642,Z7077,Z317⟩,⟨Z1124,Z4732,Z7741,Z1124⟩,⟨Z2052,(R (R (R Z5379 u26 26) u90 90) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2732 53),Z6186,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3809,(R Z7229 u95 95),(R u79 Z532 79)⟩,⟨(R Z1390 u95 95),(R (R Z4861 u78 78) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨(R u57 Z2927 57),Z6538,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4213 u106 106),Z7429,(R u79 Z740 79)⟩,⟨Z1706,Z5133,Z1706,Z1706⟩,⟨Z2382,Z5718,Z2382,Z2382⟩,⟨(R Z3101 u128 128),Z6754,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3469,Z6933,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4520,(R Z7634 u95 95),(R u68 Z1004 68)⟩,⟨Z1950,Z5310,Z1950,Z1950⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5866,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3686,Z7112,(R u68 Z361 68)⟩,⟨Z1158,(R Z4781 u78 78),(R Z7770 u95 95),Z1158⟩,⟨(R u121 Z2121 121),(R (R Z5398 u26 26) u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2752 117),Z6274,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,Z7296,(R u68 Z580 68)⟩,⟨Z1447,(R (R Z4883 u78 78) u114 114),Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R Z5548 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2944 121),Z6607,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4268 u26 26) u90 90),(R Z7456 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,Z5190,Z1787,Z1787⟩,⟨Z2413,Z5745,Z2413,Z2413⟩,⟨(R Z3205 u128 128),(R Z6784 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3276 64),Z6825,(R u1 Z17 1)⟩,⟨(R Z885 u26 26),(R (R Z4304 u26 26) u90 90),Z7483,(R Z885 u26 26)⟩,⟨(R u4 Z1827 4),Z5221,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u79 Z2442 79),(R (R Z5778 u106 106) u114 114),(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R u65 Z208 65),Z3540,Z7018,(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),Z4592,Z7665,(R u117 Z1064 117)⟩,⟨Z1984,(R (R Z5333 u26 26) u90 90),Z1984,Z1984⟩,⟨Z2658,Z6046,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3735,(R Z7143 u95 95),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z4806 u78 78),Z7815,(R u96 Z1222 96)⟩,⟨Z2194,Z5451,Z2194,Z2194⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z653,(R (R (R Z3986 u26 26) u78 78) u90 90),(R Z7367 u95 95),Z653⟩,⟨(R u96 Z1528 96),(R (R Z5073 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2342,(R Z5669 u106 106),Z2342,Z2342⟩,⟨(R u57 Z3015 57),Z6690,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,(R Z6852 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,Z4350,Z7528,Z944⟩,⟨(R u68 Z1862 68),Z5263,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2463,(R Z5806 u114 114),Z2463,Z2463⟩⟩,⟨⟨(R Z275 u78 78),Z3595,(R Z7059 u95 95),(R Z275 u78 78)⟩,⟨Z1105,(R Z4692 u114 114),(R Z7699 u95 95),Z1105⟩,⟨Z2026,(R (R Z5365 u26 26) u90 90),Z2026,Z2026⟩,⟨(R (R Z2713 u114 114) u120 120),Z6138,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3783,Z7186,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1353,(R Z4848 u78 78),Z1353,Z1353⟩,⟨Z2226,Z5485,Z2226,Z2226⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z6457 u95 95),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z669,Z4141,Z7409,Z669⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5099,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2359,Z5699,Z2359,Z2359⟩,⟨(R u64 Z3071 64),Z6736,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3422,Z6881,(R u4 Z148 4)⟩,⟨(R u4 Z973 4),(R Z4474 u106 106),Z7578,(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z5290,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2487,Z5836,Z2487,Z2487⟩⟩,⟨⟨Z330,Z3649,Z7083,Z330⟩,⟨Z1128,(R (R Z4758 u78 78) u106 106),Z7748,Z1128⟩,⟨Z2065,(R (R Z5383 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u117 Z2738 117),Z6210,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3829,Z7238,(R u4 Z548 4)⟩,⟨Z1394,(R (R Z4867 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2254,(R Z5522 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2931 121),Z6562,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4228,Z7434,(R u79 Z749 79)⟩,⟨Z1729,(R Z5154 u106 106),Z1729,Z1729⟩,⟨(R (R Z2397 u78 78) u106 106),Z5723,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6764,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3475,Z6941,(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),Z4545,Z7644,(R u68 Z1012 68)⟩,⟨Z1961,(R (R Z5315 u26 26) u90 90),Z1961,Z1961⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3707,Z7116,(R u68 Z371 68)⟩,⟨Z1174,(R (R (R Z4787 u26 26) u78 78) u90 90),(R Z7777 u95 95),Z1174⟩,⟨(R u121 Z2128 121),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6286,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z587 68),Z3876,Z7302,(R u68 Z587 68)⟩,⟨Z1470,(R (R Z4889 u78 78) u114 114),Z1470,Z1470⟩,⟨Z2293,Z5556,Z2293,Z2293⟩,⟨(R u57 Z2949 57),Z6622,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4277 u26 26) u90 90),Z7461,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1793,(R (R Z5194 u26 26) u90 90),Z1793,Z1793⟩,⟨(R Z2424 u15 15),Z5752,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3211,Z6789,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6835,(R u65 Z22 65)⟩,⟨Z891,(R (R Z4308 u26 26) u90 90),Z7496,Z891⟩,⟨(R u4 Z1834 4),Z5234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u79 Z2446 79),(R Z5787 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3550,Z7032,(R u65 Z219 65)⟩,⟨Z1076,Z4613,Z7671,Z1076⟩,⟨Z1998,(R (R Z5338 u26 26) u90 90),Z1998,Z1998⟩,⟨Z2665,Z6094,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3741,Z7155,(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R Z4815 u78 78),Z7824,(R u57 Z1251 57)⟩,⟨Z2210,Z5456,Z2210,Z2210⟩,⟨(R u53 Z2821 53),Z6382,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z657,(R Z4008 u78 78),Z7379,Z657⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R (R Z5078 u26 26) u90 90) u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2347,Z5677,Z2347,Z2347⟩,⟨(R u121 Z3029 121),Z6717,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3380,Z6859,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4364,(R Z7537 u95 95),Z950⟩,⟨Z1871,(R Z5268 u106 106),Z1871,Z1871⟩,⟨Z2467,Z5814,Z2467,Z2467⟩⟩,⟨⟨Z281,Z3611,Z7065,Z281⟩,⟨Z1114,Z4708,Z7724,Z1114⟩,⟨Z2030,(R (R Z5370 u26 26) u90 90),Z2030,Z2030⟩,⟨(R Z2717 u120 120),Z6154,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R Z515 u15 15),Z3789,Z7197,(R Z515 u15 15)⟩,⟨Z1364,(R Z4852 u78 78),Z1364,Z1364⟩,⟨Z2233,Z5492,Z2233,Z2233⟩,⟨(R u56 Z2882 56),Z6474,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z676,Z4162,Z7418,Z676⟩,⟨Z1659,(R Z5105 u106 106),Z1659,Z1659⟩,⟨Z2363,Z5706,Z2363,Z2363⟩,⟨Z3087,Z6740,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3428,(R Z6892 u95 95),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),Z4494,Z7593,(R u4 Z982 4)⟩,⟨Z1935,Z5296,Z1935,Z1935⟩,⟨Z2495,Z5845,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z340 4),Z3672,(R Z7098 u95 95),(R u4 Z340 4)⟩,⟨Z1137,(R (R (R Z4768 u26 26) u78 78) u90 90),Z7755,Z1137⟩,⟨(R Z2079 u120 120),(R (R Z5389 u26 26) u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2742 117),Z6226,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,Z7253,(R u4 Z557 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4873 u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2268,Z5533,Z2268,Z2268⟩,⟨(R u121 Z2935 121),(R Z6581 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4250,Z7445,(R (R u79 Z755 79) u95 95)⟩,⟨(R Z1760 u106 106),Z5162,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2401,Z5729,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6770 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3498,Z6967,(R u68 Z170 68)⟩,⟨Z1023,(R Z4557 u106 106),Z7648,Z1023⟩,⟨Z1966,(R (R Z5319 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2582,Z5986,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z378 68),Z3716,(R Z7128 u95 95),(R u68 Z378 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z4791 u26 26) u78 78) u90 90),(R Z7783 u95 95),(R Z1179 u95 95)⟩,⟨Z2149,(R (R Z5410 u26 26) u90 90),Z2149,Z2149⟩,⟨(R u53 Z2760 53),Z6310,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,Z3880,Z7328,Z595⟩,⟨Z1479,(R Z4896 u78 78),Z1479,Z1479⟩,⟨Z2302,Z5564,Z2302,Z2302⟩,⟨(R u121 Z2973 121),Z6638,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z811,(R (R Z4284 u26 26) u90 90),Z7468,Z811⟩,⟨Z1802,(R (R Z5199 u26 26) u90 90),Z1802,Z1802⟩,⟨Z2429,(R Z5758 u106 106),Z2429,Z2429⟩,⟨(R Z3258 u128 128),Z6796,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3265 64),Z6814,(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4290 u26 26) u90 90) u114 114),Z7474,(R u65 Z849 65)⟩,⟨Z1814,(R (R Z5205 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2435,(R Z5765 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3528,Z6976,Z175⟩,⟨(R u53 Z1038 53),(R Z4570 u106 106),(R Z7654 u95 95),(R u53 Z1038 53)⟩,⟨Z1973,(R (R Z5325 u26 26) u90 90),Z1973,Z1973⟩,⟨Z2634,Z6002,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3725,Z7133,(R u1 Z392 1)⟩,⟨(R u56 Z1189 56),(R (R (R Z4797 u26 26) u78 78) u90 90),Z7797,(R u56 Z1189 56)⟩,⟨Z2158,Z5424,Z2158,Z2158⟩,⟨(R u117 Z2788 117),Z6330,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z625 u15 15),Z3885,Z7340,(R Z625 u15 15)⟩,⟨Z1498,(R (R Z5057 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2320,Z5585,Z2320,Z2320⟩,⟨(R u57 Z3002 57),Z6658,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,Z6843,(R u65 Z28 65)⟩,⟨Z917,Z4326,Z7508,Z917⟩,⟨(R u68 Z1848 68),(R Z5252 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2456,Z5795,Z2456,Z2456⟩⟩,⟨⟨Z248,Z3583,Z7048,Z248⟩,⟨Z1090,Z4665,Z7680,Z1090⟩,⟨Z2009,(R (R Z5355 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u56 Z2671 56),Z6114,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z440,Z3757,Z7161,Z440⟩,⟨(R u121 Z1280 121),(R Z4825 u78 78),Z7837,(R u121 Z1280 121)⟩,⟨Z2216,(R Z5464 u106 106),Z2216,Z2216⟩,⟨(R u117 Z2846 117),(R Z6414 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z662,(R Z4032 u78 78),Z7386,Z662⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5083 u26 26) u90 90),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2352,Z5686,Z2352,Z2352⟩,⟨(R u121 Z3040 121),Z6725,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3388,Z6870,(R u4 (R u1 Z90 1) 4)⟩,⟨Z961,(R Z4384 u106 106),Z7567,Z961⟩,⟨(R u117 Z1900 117),(R Z5276 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2472,Z5821,Z2472,Z2472⟩⟩,⟨⟨(R Z306 u15 15),Z3633,Z7072,(R Z306 u15 15)⟩,⟨Z1120,Z4727,(R Z7737 u95 95),Z1120⟩,⟨(R u56 Z2040 56),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u53 Z2728 53),Z6170,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3805,Z7217,(R u79 Z526 79)⟩,⟨Z1381,(R Z4858 u78 78),Z1381,Z1381⟩,⟨Z2239,Z5500,Z2239,Z2239⟩,⟨(R u57 Z2921 57),Z6514,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4190 u26 26) u90 90),Z7426,(R u79 Z735 79)⟩,⟨(R u65 Z1694 65),Z5129,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2368,(R Z5715 u106 106),Z2368,Z2368⟩,⟨Z3098,Z6745,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3454,Z6913,(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4513 u106 106),Z7613,(R u4 Z990 4)⟩,⟨Z1946,Z5304,Z1946,Z1946⟩,⟨(R Z2505 u128 128),(R Z5860 u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3682,(R Z7109 u95 95),(R u4 Z351 4)⟩,⟨Z1153,(R Z4776 u78 78),Z7763,Z1153⟩,⟨(R u57 Z2086 57),(R (R Z5395 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2748 117),Z6262,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3859,Z7281,(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R Z4880 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,(R Z5542 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2940 121),(R Z6594 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4258 u26 26) u90 90),Z7451,(R Z780 u15 15)⟩,⟨Z1768,(R Z5182 u114 114),Z1768,Z1768⟩,⟨Z2407,Z5737,Z2407,Z2407⟩,⟨Z3183,Z6781,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3270 64),Z6822,(R u1 Z14 1)⟩,⟨Z864,(R (R Z4301 u26 26) u90 90),Z7479,Z864⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨Z2439,(R Z5773 u106 106),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z202 65),Z3534,Z6997,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z4585 u106 106),Z7660,(R u117 Z1058 117)⟩,⟨Z1977,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1977,Z1977⟩,⟨Z2646,Z6018,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z401 1),Z3730,(R Z7139 u95 95),(R u1 Z401 1)⟩,⟨(R u96 Z1213 96),(R (R Z4803 u78 78) u106 106),Z7810,(R u96 Z1213 96)⟩,⟨Z2162,(R Z5444 u106 106),Z2162,Z2162⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6342,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u79 Z640 79),Z3914,Z7356,(R u79 Z640 79)⟩,⟨Z1509,(R Z5063 u106 106),Z1509,Z1509⟩,⟨Z2328,Z5658,Z2328,Z2328⟩,⟨(R u57 Z3012 57),Z6674,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R Z6848 u95 95),(R u65 Z32 65)⟩,⟨Z938,Z4334,(R Z7522 u95 95),Z938⟩,⟨(R u68 Z1857 68),(R Z5258 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2460 64),Z5801,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z254,Z3591,Z7056,Z254⟩,⟨Z1100,(R Z4685 u114 114),(R Z7688 u95 95),Z1100⟩,⟨Z2022,(R (R Z5361 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2680,Z6124,Z2680,Z2680⟩⟩,⟨⟨(R Z466 u26 26),Z3778,Z7168,(R Z466 u26 26)⟩,⟨Z1347,(R Z4842 u78 78),Z7844,Z1347⟩,⟨Z2222,Z5478,Z2222,Z2222⟩,⟨(R u56 Z2865 56),Z6442,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z666,(R (R Z4125 u26 26) u90 90),Z7398,Z666⟩,⟨(R u96 Z1646 96),Z5088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2356,Z5692,Z2356,Z2356⟩,⟨(R u64 Z3064 64),Z6732,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,Z6876,(R u68 (R u65 Z116 65) 68)⟩,⟨Z968,Z4410,Z7573,Z968⟩,⟨(R u117 Z1909 117),Z5284,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2482,Z5830,Z2482,Z2482⟩⟩,⟨⟨(R u79 Z321 79),Z3644,Z7078,(R u79 Z321 79)⟩,⟨Z1125,(R (R (R Z4752 u26 26) u78 78) u90 90),Z7742,Z1125⟩,⟨Z2058,(R (R (R Z5380 u26 26) u90 90) u106 106),Z2058,Z2058⟩,⟨(R u53 Z2735 53),Z6190,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z535,Z3823,Z7232,Z535⟩,⟨Z1391,(R (R Z4863 u78 78) u106 106),Z1391,Z1391⟩,⟨Z2243,Z5507,Z2243,Z2243⟩,⟨(R u57 Z2928 57),Z6542,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4217,Z7430,(R u79 Z742 79)⟩,⟨Z1712,Z5137,Z1712,Z1712⟩,⟨Z2388,(R Z5719 u114 114),Z2388,Z2388⟩,⟨Z3102,(R Z6755 u95 95),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3470,Z6934,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),Z4522,Z7637,(R u68 Z1006 68)⟩,⟨Z1952,Z5311,Z1952,Z1952⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5867,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3689,Z7113,(R u68 Z365 68)⟩,⟨Z1161,(R Z4783 u78 78),(R Z7771 u95 95),Z1161⟩,⟨(R u121 Z2123 121),(R (R Z5400 u26 26) u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2753,Z6278,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z581 68),Z3868,Z7297,(R u68 Z581 68)⟩,⟨Z1450,(R Z4884 u78 78),Z1450,Z1450⟩,⟨(R Z2290 u106 106),(R Z5550 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),Z6610,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4273 u26 26) u90 90) u106 106),(R Z7457 u95 95),(R Z784 u32 32)⟩,⟨Z1788,Z5191,Z1788,Z1788⟩,⟨Z2415,Z5746,Z2415,Z2415⟩,⟨(R Z3206 u128 128),Z6785,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3278 56) 64),Z6826,(R u1 Z18 1)⟩,⟨Z887,(R (R Z4305 u26 26) u90 90),Z7484,Z887⟩,⟨(R u4 Z1828 4),Z5228,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u79 Z2443 79),(R Z5780 u106 106),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3543,Z7020,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),Z4593,Z7667,(R u117 Z1065 117)⟩,⟨Z1986,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1986,Z1986⟩,⟨Z2660,Z6050,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z421 65),Z3737,Z7148,(R u65 Z421 65)⟩,⟨(R Z1231 u120 120),(R Z4808 u78 78),Z7819,(R Z1231 u120 120)⟩,⟨Z2196,Z5452,Z2196,Z2196⟩,⟨(R u53 Z2818 53),Z6370,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z654,(R (R (R Z3987 u26 26) u78 78) u90 90),Z7373,Z654⟩,⟨(R u96 Z1530 96),(R (R Z5074 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2344,(R Z5670 u106 106),Z2344,Z2344⟩,⟨(R u121 Z3026 121),Z6694,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3373,(R Z6853 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z945,Z4357,(R Z7533 u95 95),Z945⟩,⟨(R u68 Z1863 68),Z5265,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2464 64),Z5808,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3596,Z7062,(R Z276 u78 78)⟩,⟨Z1107,Z4698,(R Z7701 u95 95),Z1107⟩,⟨Z2027,(R (R Z5366 u26 26) u90 90),Z2027,Z2027⟩,⟨(R (R Z2714 u114 114) u120 120),Z6142,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3784,Z7190,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1358,(R (R Z4849 u78 78) u106 106),Z1358,Z1358⟩,⟨Z2228,Z5486,Z2228,Z2228⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6462,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨Z670,(R Z4149 u106 106),Z7411,Z670⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5100,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2360,Z5700,Z2360,Z2360⟩,⟨Z3072,Z6737,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3424,Z6886,(R u4 Z149 4)⟩,⟨(R u4 Z976 4),Z4478,Z7582,(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z5291,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2489,Z5837,Z2489,Z2489⟩⟩,⟨⟨Z334,Z3651,Z7087,Z334⟩,⟨Z1129,(R Z4760 u78 78),Z7750,Z1129⟩,⟨Z2067,(R (R (R Z5384 u26 26) u90 90) u114 114),Z2067,Z2067⟩,⟨(R u117 Z2739 117),Z6214,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,Z7242,(R u4 Z551 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4868 u78 78),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2264,Z5525,Z2264,Z2264⟩,⟨(R u121 Z2932 121),(R Z6570 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4241,Z7440,(R (R u79 Z752 79) u95 95)⟩,⟨Z1734,(R Z5155 u106 106),Z1734,Z1734⟩,⟨(R Z2398 u78 78),Z5724,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6767,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3489,Z6942,(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z4548,Z7645,(R u68 Z1013 68)⟩,⟨Z1963,(R (R Z5316 u26 26) u90 90),Z1963,Z1963⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3710,Z7118,(R u68 Z372 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z4788 u26 26) u78 78) u90 90),(R Z7778 u95 95),(R Z1176 u95 95)⟩,⟨Z2140,(R (R (R Z5406 u26 26) u90 90) u114 114),Z2140,Z2140⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6302,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z589 68),Z3877,Z7303,(R u68 Z589 68)⟩,⟨Z1471,(R (R Z4891 u78 78) u114 114),Z1471,Z1471⟩,⟨(R Z2294 u106 106),Z5557,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2951 57),Z6623,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4278 u26 26) u90 90),Z7462,(R u79 Z793 79)⟩,⟨Z1796,(R (R Z5196 u26 26) u90 90),Z1796,Z1796⟩,⟨(R Z2425 u15 15),(R Z5754 u106 106),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u64 Z3218 64),Z6790,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R Z6839 u95 95),(R u65 Z23 65)⟩,⟨(R Z911 u90 90),(R (R Z4309 u26 26) u90 90),Z7499,(R Z911 u90 90)⟩,⟨(R u4 Z1836 4),Z5247,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u79 Z2447 79),(R Z5788 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨Z225,Z3574,Z7038,Z225⟩,⟨Z1081,Z4630,Z7674,Z1081⟩,⟨Z2003,(R (R Z5339 u26 26) u90 90),Z2003,Z2003⟩,⟨Z2666,Z6102,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),Z3750,Z7156,(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R (R Z4816 u78 78) u106 106),Z7827,(R u121 Z1274 121)⟩,⟨Z2212,Z5457,Z2212,Z2212⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z658,(R (R Z4009 u78 78) u106 106),Z7380,Z658⟩,⟨Z1564,(R (R Z5079 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2348,Z5679,Z2348,Z2348⟩,⟨(R u121 Z3036 121),Z6718,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3382,Z6861,(R u68 (R u65 Z63 65) 68)⟩,⟨Z952,Z4368,Z7540,Z952⟩,⟨(R u53 Z1874 53),(R Z5269 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2468 64),Z5815,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z291,Z3613,Z7066,Z291⟩,⟨Z1116,Z4721,Z7725,Z1116⟩,⟨Z2032,(R (R Z5371 u26 26) u90 90),Z2032,Z2032⟩,⟨(R (R Z2718 u114 114) u120 120),Z6156,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨Z517,Z3791,Z7198,Z517⟩,⟨Z1367,(R (R Z4853 u78 78) u114 114),Z1367,Z1367⟩,⟨Z2235,Z5493,Z2235,Z2235⟩,⟨(R u57 Z2916 57),Z6486,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z677,Z4181,Z7419,Z677⟩,⟨(R u1 Z1663 1),Z5108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2364,Z5707,Z2364,Z2364⟩,⟨Z3088,Z6741,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3430,Z6896,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),Z4502,(R Z7599 u95 95),(R u4 Z984 4)⟩,⟨Z1937,Z5297,Z1937,Z1937⟩,⟨Z2498,Z5846,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z341 4),Z3674,Z7102,(R u4 Z341 4)⟩,⟨Z1141,(R Z4772 u78 78),Z7756,Z1141⟩,⟨(R Z2080 u120 120),(R (R Z5390 u26 26) u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2743 117),Z6228,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R Z7259 u95 95),(R u4 Z560 4)⟩,⟨(R u96 Z1425 96),(R Z4875 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2273,Z5534,Z2273,Z2273⟩,⟨(R u121 Z2936 121),(R Z6585 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4252,Z7447,(R (R u79 Z756 79) u95 95)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5164,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2402,Z5730,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6774,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3500,Z6972,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R Z4558 u106 106),Z7649,(R u53 Z1027 53)⟩,⟨Z1968,(R (R Z5320 u26 26) u90 90),Z1968,Z1968⟩,⟨Z2583,Z5989,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z379 68),Z3718,Z7129,(R u68 Z379 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z4792 u26 26) u78 78) u90 90),(R Z7785 u95 95),(R Z1180 u95 95)⟩,⟨Z2151,(R (R Z5411 u26 26) u90 90),Z2151,Z2151⟩,⟨(R u53 Z2761 53),Z6312,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z3881,Z7333,Z599⟩,⟨Z1481,(R Z4897 u78 78),Z1481,Z1481⟩,⟨Z2310,Z5565,Z2310,Z2310⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6642,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4285 u26 26) u90 90),Z7469,(R u1 Z814 1)⟩,⟨Z1803,(R (R Z5200 u26 26) u90 90),Z1803,Z1803⟩,⟨Z2430,(R Z5759 u106 106),Z2430,Z2430⟩,⟨(R (R Z3259 u95 95) u128 128),Z6800,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33505 ok33505)
