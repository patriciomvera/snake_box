import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s33749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 16040583335) (lf 1143993478645710864) (lf 16040583335) (lf 16040583335)) (node (lf 44535388905489) (lf 9150503900445091135552) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347121) (lf 8560145024297365651492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9961593097067841052678) (lf 92369915953192) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11363716799950966112292) (lf 1144026463994478622) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16711950553) (lf 639585914816921608) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 828759092486406192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368227) (lf 107215269298240) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 9372062974519473537064) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 882809985133166652) (lf 3252619) (lf 3252619))) (node (node (lf 101716705222793) (lf 6715371526736136437776) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 9150449851752004452406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177933) (lf 6567833601843698991118) (lf 16175177933) (lf 16175177933)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 756694357259911184) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 1116985074618007582) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858284177) (lf 7600977402648716738632) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 792724797909237798) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398543) (lf 900827139401121836) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010591510958326464662) (lf 7379472340983537303592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1040479) (lf 738665109706276872) (lf 1040479) (lf 1040479)) (node (lf 2097396) (lf 7674701315354766327856) (lf 2097396) (lf 2097396))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8657575999) (lf 1116987273641410604) (lf 8657575999) (lf 8657575999)) (node (lf 1908841) (lf 90163980304396) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 1062977062656868412) (lf 3244303) (lf 3244303))) (node (node (lf 128654404575394) (lf 7600833256674315042832) (lf 128654404575394) (lf 128654404575394)) (node (lf 7969930299079227113608) (lf 1144014369366638646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584176538450182222) (lf 7674593222366639472676) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211601))) (node (node (node (lf 9740205152082650513412) (lf 1080953530431176720) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460881) (lf 918834384642424862) (lf 12953460881) (lf 12953460881)) (node (lf 8855378520966094717072) (lf 9372026963314640552008) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800691) (lf 8560226090190170095654) (lf 8523800691) (lf 8523800691))) (node (node (lf 114358941237384) (lf 864791194952532022) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023593) (lf 1080956277062320168) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 9445480638052814864392) (lf 1925349) (lf 1925349)) (node (lf 140204243271870) (lf 1071954575231516722) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 57727649128487) (lf 131954482479188) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922736) (lf 9371846803936382615596) (lf 140750441922736) (lf 140750441922736)) (node (lf 132506789388489) (lf 1044928579017981964) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457321) (lf 9445795929609149972560) (lf 3457321) (lf 3457321))) (node (node (lf 59927477755949) (lf 79170474819600) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323589) (lf 109956800512058) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 6789194542823244169252) (lf 62129856946257) (lf 62129856946257)) (lf 3408225))) (node (node (node (lf 2885804043) (lf 109964249595934) (lf 2885804043) (lf 2885804043)) (node (lf 3959840787) (lf 105558753935390) (lf 3959840787) (lf 3959840787)) (node (lf 974871) (lf 9150593980134220103758) (lf 974871) (lf 974871)) (node (lf 70926621024313) (lf 882798990016872490) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1777849) (lf 123156241842234) (lf 1777849) (lf 1777849)) (node (lf 11585104751533025091634) (lf 9371846801737359360040) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7315726437) (lf 9445534681248343408648) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969585) (lf 1071957873766400056) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 97318121824421) (lf 1144050655733727352) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 107756703416332) (lf 8255266859) (lf 8255266859)) (lf 3408183)) (node (node (lf 12819243179) (lf 8265042144118633463824) (lf 12819243179) (lf 12819243179)) (node (lf 130855844044942) (lf 1117015860944044090) (lf 130855844044942) (lf 130855844044942)) (node (lf 111225898279995991999184976) (lf 7010591500505180471332) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176731369638) (lf 9150666003643397701648) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192777) (lf 8855365002464456196160) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 8560172045895129923620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13892706439) (lf 918841537642201128) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930803) (lf 131948912214046) (lf 34638441930803) (lf 34638441930803)) (node (lf 2040025) (lf 855758700151930888) (lf 2040025) (lf 2040025)) (node (lf 136904835801273) (lf 8560118009296671146032) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3020234789) (lf 1080971125838446656) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117047) (lf 7527091331768779194412) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1098982770468175932) (lf 3178761) (lf 3178761))) (node (node (lf 6789194545579406164104) (lf 7527028265980833103888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 8265042165009354391606) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 936826793187835918) (lf 15906676909) (lf 15906676909)) (lf 3408201))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333661736) (lf 864785690750451742) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306159701) (lf 9445525690541763067942) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3288473613) (lf 927848737165393964) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 8264916056523206393896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8657838161) (lf 8560027915313891016712) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 7674728336952530599984) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707719) (lf 1008918477656555596) (lf 100616656707719) (lf 100616656707719)) (node (lf 8657575997) (lf 7600923344060025405484) (lf 8657575997) (lf 8657575997)) (node (lf 66528037642281) (lf 1044925280483049484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1099008059235991612) (lf 3490079) (lf 3490079))) (node (node (lf 26941055131661) (lf 9150359758868735950864) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 9150666024534118629430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194343) (lf 9445480653445977653284) (lf 16175194343) (lf 16175194343)) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 1144003925214478352) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390276241) (lf 1116992771199516702) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 1080976068271833164) (lf 696403) (lf 696403)) (node (lf 16712130791) (lf 6567833617236861780010) (lf 16712130791) (lf 16712130791))) (node (node (lf 114361021636744) (lf 107214598209590) (lf 114361021636744) (lf 114361021636744)) (node (lf 12416639145) (lf 7527136365566029725736) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 70927023808577) (lf 9002866889763781591090) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31339370061861) (lf 139646433132611) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 8855355984270085161004) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 801737494051029004) (lf 132506789159081) (lf 132506789159081)) (lf 3309867)) (node (node (lf 59926403915789) (lf 1143993478645497872) (lf 59926403915789) (lf 59926403915789)) (node (lf 15839371460) (lf 1144024264971190330) (lf 15839371460) (lf 15839371460)) (node (lf 62129856913457) (lf 8560081973902582349860) (lf 62129856913457) (lf 62129856913457)) (lf 3514795))) (node (node (node (lf 9887797105876965343236) (lf 10939432990) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16241811618) (lf 1144019866924613662) (lf 16241811618) (lf 16241811618)) (node (lf 1777815) (lf 1080987063388209236) (lf 1777815) (lf 1777815)) (node (lf 113643491687329514818043960) (lf 1071950177185005610) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228112399) (lf 136350381572154) (lf 4228112399) (lf 4228112399)) (node (lf 35738222026797) (lf 9371864816135868874792) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 855758700152324104) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 8560145035292481929272) (lf 17249018081) (lf 17249018081))) (node (node (lf 101716705222823) (lf 819734300642754576) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 9372062976718496792620) (lf 13893181639) (lf 13893181639)) (node (lf 1941613) (lf 130849266171916) (lf 1941613) (lf 1941613)) (lf 3522871)) (node (node (lf 11879637135) (lf 918813494458548240) (lf 11879637135) (lf 11879637135)) (node (lf 44535523156041) (lf 1144050653250650170) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 8781478931584518651940) (lf 132507192107241) (lf 132507192107241)) (lf 3244399)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 819747494782369822) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1116998268757901376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 8707908128071660404772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1140973581) (lf 1116985077504344104) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091763) (lf 1117015860944044062) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007699) (lf 6493893499862860808200) (lf 1007699) (lf 1007699)) (node (lf 9187586568371679461560) (lf 855780690384879664) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026915284316102818) (lf 1144021520621748288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1581121) (lf 8855256905078282829868) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 792711602964119564) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 1062957271447273532) (lf 3326217) (lf 3326217))) (node (node (lf 8560118009301034123400) (lf 8855193839290336739344) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013061) (lf 8265060179407863906358) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856929871) (lf 7674728318260832927758) (lf 62129856929871) (lf 62129856929871)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 878307490117713936) (lf 13356032135) (lf 13356032135)) (node (lf 91882494649641645356941328) (lf 94563637493790) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085556881) (lf 8855365006862502707272) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131093) (lf 8707691956389057855526) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957257) (lf 1008913530458210348) (lf 5435957257) (lf 5435957257)) (node (lf 3825655849) (lf 819747495050919976) (lf 3825655849) (lf 3825655849)) (node (lf 17181712600) (lf 9445471630853560107016) (lf 17181712600) (lf 17181712600)) (node (lf 115457138711704186097745982) (lf 9445777897618454413360) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8486322021408760414342) (lf 1117004870861127756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96718788228421268288241712) (lf 9150449846254446313516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205487820840) (lf 1153011673150554124) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 8560172060188781084734) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964965) (lf 7527091316375616405520) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 918839882200645690) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 765702100633337892) (lf 17114718443) (lf 17114718443)) (lf 3424599))) (node (node (node (lf 110512261111943) (lf 107213926793246) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751733905) (lf 5637619742) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544200349672429731908) (lf 9150593979034708475980) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783975) (lf 7674638261661448142890) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237127) (lf 1080971125167358006) (lf 1237127) (lf 1237127)) (node (lf 136902151184553) (lf 8855301938875533361192) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990891) (lf 7010555456314998652936) (lf 1990891) (lf 1990891)) (node (lf 70926621089889) (lf 8781587025672157134898) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 57728185999397) (lf 1117015863829921888) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 8855364991469339918380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855486620552901755048) (lf 1062946276330831884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244337)) (node (node (lf 130303739125925) (lf 864770298930003984) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 1080976068271767610) (lf 61028331806735) (lf 61028331806735)) (node (lf 70926084186217) (lf 6789203550022498926628) (lf 70926084186217) (lf 70926084186217)) (lf 3309923))) (node (node (node (lf 9887797121270329483268) (lf 131952334995486) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094058533) (lf 1008916274136809502) (lf 4094058533) (lf 4094058533)) (node (lf 135254427353238) (lf 1144046255204073556) (lf 135254427353238) (lf 135254427353238)) (node (lf 136905775554745) (lf 8560172049193664806954) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6510092319) (lf 900825489529700416) (lf 6510092319) (lf 6510092319)) (node (lf 1564735) (lf 1080956277062533160) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1062924286098374664) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 7674728341350577111096) (lf 17248821441) (lf 17248821441))) (node (node (lf 128105521160359) (lf 918813493921300496) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 1008906378532044854) (lf 13893165191) (lf 13893165191)) (node (lf 110016382146554406048989228) (lf 1062963868517138444) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3350935)) (node (node (lf 16040468623) (lf 9371864802941729341456) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 8265042170506912530496) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074449) (lf 882795691481989156) (lf 132507192074449) (lf 132507192074449)) (lf 3457393)))) (node (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605713) (lf 918826688060915742) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595533) (lf 9371954901322555981888) (lf 132505178595533) (lf 132505178595533)) (node (lf 1990771) (lf 9445795905419894161444) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 94561892663331) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505339063) (lf 1144050653250650142) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (node (lf 8523833451) (lf 1062946276330930224) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368103) (lf 1008916278633300040) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 900814488306401324) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 765702099425329164) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 1062963868517138492) (lf 3293453) (lf 3293453))) (node (node (lf 10994736881380184383522) (lf 774698304637599760) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 8265069186607118663734) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584177088541573222) (lf 6494001601647080685604) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3408207))) (node (node (node (lf 40134926016521) (lf 89619862028304) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 1144008871808172062) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 8855446071655795523656) (lf 132505178546321) (lf 132505178546321)) (node (lf 136355885498596) (lf 1044926379994873894) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 114908697059465) (lf 1116999921515298860) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 864783491727310888) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645)) (node (lf 140754603131118) (lf 9445561725935851864114) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 22542605918217) (lf 1117005970372755534) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 900814489111822380) (lf 141300197695665) (lf 141300197695665)) (node (lf 136905372803303) (lf 828755793682972684) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 9445669822222513602628) (lf 3211559) (lf 3211559))) (node (node (lf 33538393350181) (lf 9150404794865009737744) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162573) (lf 1080969471201902650) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 8707628904894762926116) (lf 17114718415) (lf 17114718415)) (lf 3391835))) (node (node (node (lf 13490266249) (lf 13086703646) (lf 13490266249) (lf 13490266249)) (node (lf 8855301943827363070096) (lf 139646432919582) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974937) (lf 9372062994310682837068) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 9445534699940041080874) (lf 2039929) (lf 2039929))) (node (node (lf 1515671) (lf 105564055535674) (lf 1515671) (lf 1515671)) (node (lf 34638710399019) (lf 900812290088566824) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990819) (lf 801715504489578504) (lf 1990819) (lf 1990819)) (node (lf 17249067257) (lf 882806686598266936) (lf 17249067257) (lf 17249067257))) (node (node (lf 57727649128457) (lf 1117024659922944112) (lf 57727649128457) (lf 57727649128457)) (node (lf 112163609419970) (lf 1080958476085788716) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925227) (lf 101159096745996) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 129754184655018) (lf 9371810759746200797200) (lf 129754184655018) (lf 129754184655018)) (node (lf 100949364644900102929432590) (lf 123151745450042) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084153425) (lf 8781451909986754379812) (lf 70926084153425) (lf 70926084153425)) (lf 3228009))) (node (node (node (lf 43432789794823) (lf 139648916504606) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852236857) (lf 112155823800350) (lf 7852236857) (lf 7852236857)) (node (lf 6510288969) (lf 9372063005305799114848) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283625) (lf 7010564485504485965872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 9150593959243499175976) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241477) (lf 7674701293364533772296) (lf 15638241477) (lf 15638241477)) (node (lf 141303419248833) (lf 9002947957855609290808) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 128104984289445) (lf 1080943082922557456) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 7600923349557583544374) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 8560027918612425900046) (lf 15906726093) (lf 15906726093)) (lf 3522881)) (node (node (lf 12819193999) (lf 9371873810140984098832) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412305) (lf 7600977398250670227520) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347177) (lf 1071946878650122276) (lf 141303419347177) (lf 141303419347177)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 16040386703) (lf 8855446040869469945872) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192781) (lf 9371864829330008408128) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 8707718976887310499876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956871) (lf 864783498371137576) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460931514418) (lf 1008919572671741982) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1843417) (lf 738665108095467528) (lf 1843417) (lf 1843417)) (node (lf 136905641107641) (lf 7010591507102250238000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 819749694074175532) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 936853181466918972) (lf 3293443) (lf 3293443))) (node (node (lf 128105521225897) (lf 756683906128085008) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 9371810780636921724982) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177901) (lf 792711603769704462) (lf 16175177901) (lf 16175177901)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 878294295977984016) (lf 2617368583) (lf 2617368583)) (node (lf 62125695639569) (lf 1144006672784883742) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353743) (lf 918844280784126024) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880243) (lf 7231916401692590342182) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 918828892922937388) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 7527046293573482151976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778271) (lf 7010501413119470108680) (lf 778271) (lf 778271)) (node (lf 2097388) (lf 8560145030894435418160) (lf 2097388) (lf 2097388))) (node (node (lf 12282306727) (lf 927853686511222860) (lf 12282306727) (lf 12282306727)) (node (lf 4362575929) (lf 1144008871808286764) (lf 4362575929) (lf 4362575929)) (node (lf 66527500754985) (lf 855774093314916364) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293455) (lf 1071984262045827132) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 774698306382430224) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 8855446061760190873654) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787)) (lf 3244369))) (node (node (node (lf 9740205152083120300038) (lf 1080971122617221136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16174817457) (lf 100061195714590) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906966672) (lf 8265069198701746569292) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800631) (lf 8707908129171172032550) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248256136) (lf 878307492667850806) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106115288719529) (lf 1116985074618155048) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 765686707470549000) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1098976173398392882) (lf 2105473) (lf 2105473))) (node (node (lf 31338833174537) (lf 136350381572180) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441873584) (lf 7600977387255553949740) (lf 140750441873584) (lf 140750441873584)) (node (lf 136904835899561) (lf 1062942977795899404) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 9445804936808404729936) (lf 3162411) (lf 3162411))) (node (node (lf 59926672416781) (lf 1008885487811117072) (lf 59926672416781) (lf 59926672416781)) (node (lf 129756332400836) (lf 1008916274136809530) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856946225) (lf 792723698397610020) (lf 62129856946225) (lf 62129856946225)) (lf 3440993))) (node (node (node (lf 24740152582155) (lf 112161125400606) (lf 24740152582155) (lf 24740152582155)) (node (lf 7718002739) (lf 1008911876090232862) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038938879508502) (lf 9371954909019137376334) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950943320) (lf 936842186350624810) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14564139145) (lf 123158389325882) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751533025091626) (lf 8265060171711282511912) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 7852597349) (lf 828737102253850632) (lf 7852597349) (lf 7852597349)) (node (lf 141304358969537) (lf 1098979471933276216) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 101716168335525) (lf 1144050657881211000) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 9371954890327439704108) (lf 5302198343) (lf 5302198343)) (node (lf 7181262891) (lf 114354578489356) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 11879669903) (lf 8855337954478412857360) (lf 11879669903) (lf 11879669903)) (node (lf 1071971074416623758) (lf 1144037459110920250) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225898279995991998988336) (lf 7674674287159932289060) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1071953479747289230) (lf 9372026932528314974224) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750363153) (lf 9371873836529263165504) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419117745) (lf 8560226089090658467876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113259362508934) (lf 1008898686447255592) (lf 113259362508934) (lf 113259362508934)) (node (lf 34638441930791) (lf 136347495596062) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 882780298318807048) (lf 761931) (lf 761931)) (node (lf 9445854497302812360920) (lf 8707691961886615994416) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88255274378863047984037892) (lf 1116998271643877440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 7600878308063751618604) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 8781695088973470040072) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1153025966801928252) (lf 3211529) (lf 3211529))) (node (node (lf 8560118009301034123428) (lf 7600815242275805528080) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906480301) (lf 1044913185855340558) (lf 15906480301) (lf 15906480301)) (lf 3424585))) (node (node (node (lf 10134610055) (lf 89619861815312) (lf 10134610055) (lf 10134610055)) (node (lf 11216124826914660876304) (lf 900814488306286622) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 9371864833728054919240) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131123) (lf 8560090982201348735014) (lf 8121131123) (lf 8121131123))) (node (node (lf 5435957261) (lf 1008900880973791267) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 8855211866882985787432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537232) (lf 8707601867903835865096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023726655) (lf 8560226095687728234544) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 127005875314855) (lf 1008918479804039244) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362543153) (lf 864785692092792876) (lf 4362543153) (lf 4362543153)) (node (lf 62129453998121) (lf 1062939679260966924) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293473) (lf 1153051255569743932) (lf 3293473) (lf 3293473))) (node (node (lf 59926672416811) (lf 9371720687753653223440) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 9372026953419035902006) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735759) (lf 6494019616045590200356) (lf 140203907735759) (lf 140203907735759)) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 1144021517400522768) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751766673) (lf 1144014369366392862) (lf 106114751766673) (lf 106114751766673)) (node (lf 942163) (lf 1117004865827668044) (lf 942163) (lf 942163)) (node (lf 16712130743) (lf 792726996932493354) (lf 16712130743) (lf 16712130743))) (node (node (lf 1234031381231878163) (lf 1008906383028650038) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 136901614297257) (lf 7600923341861002149928) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 70927023743073) (lf 9445588747533616136242) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 26940786647049) (lf 139651063988308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 9150503889449974857772) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 96761050169356) (lf 136904835670185) (lf 136904835670185)) (lf 3326251)) (node (node (lf 59927477723149) (lf 7379562399781945344016) (lf 59927477723149) (lf 59927477723149)) (node (lf 129756332400836) (lf 927853678659469370) (lf 129756332400836) (lf 129756332400836)) (node (lf 70926084202577) (lf 8707655926492527198244) (lf 70926084202577) (lf 70926084202577)) (lf 3162467))) (node (node (node (lf 81000834017446539126980612) (lf 13086916638) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094107699) (lf 918844280247222302) (lf 4094107699) (lf 4094107699)) (node (lf 2023623) (lf 1117015860944044116) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445145505848) (lf 1098971775351881770) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10551960982613777367054) (lf 136352529055802) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094124077) (lf 8265069178910537269288) (lf 4094124077) (lf 4094124077)) (node (lf 7315693637) (lf 882780298319200264) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 8707718987882426777656) (lf 17249018049) (lf 17249018049))) (node (node (lf 97318121824393) (lf 79168729759760) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 864791188308705334) (lf 15503794375) (lf 15503794375)) (node (lf 62129722466349) (lf 134148203708428) (lf 62129722466349) (lf 62129722466349)) (lf 3391803)) (node (node (lf 16040468647) (lf 8265060158517142978576) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412365) (lf 7527172407557188288576) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107217) (lf 9002839860469435924516) (lf 132507192107217) (lf 132507192107217)) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 92362869375006) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901350691461164236816) (lf 1144019866924777536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107209818288) (lf 8781695104366632828964) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 26939175854093) (lf 1116999921246863400) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 1144037459110920222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 639585917903945736) (lf 1007691) (lf 1007691)) (node (lf 9445854497302006923448) (lf 882802288551755824) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026915284316102818) (lf 918844288233209928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362592317) (lf 9150404810258172526636) (lf 4362592317) (lf 4362592317)) (node (lf 15638257863) (lf 78069352218636) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 1071964470836232252) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034107016) (lf 9150341744470226436112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 8855355989767643299894) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574823) (lf 8560226076996030562318) (lf 69826572574823) (lf 69826572574823)) (lf 3440973))) (node (node (node (lf 7305658333200028598407) (lf 900827137522073616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686313) (lf 1008900880973791262) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579089) (lf 1008916274136907848) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564565) (lf 855775192826740774) (lf 7852564565) (lf 7852564565))) (node (node (lf 44533509398537) (lf 1080958479508570156) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 7084369471799921393704) (lf 8120639543) (lf 8120639543)) (node (lf 17181712592) (lf 6494001586253917896712) (lf 17181712592) (lf 17181712592)) (node (lf 115457138711701987074490430) (lf 828760191998033970) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1384489) (lf 1144026468625399884) (lf 1384489) (lf 1384489)) (node (lf 106115691389105) (lf 9371810775139363586092) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807456308923179341512744) (lf 91263491948556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 8560226103384309628990) (lf 3309861) (lf 3309861))) (node (node (lf 33538124898317) (lf 819734302656217104) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 927847081589604410) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7010528450110397169700) (lf 140203773452495) (lf 140203773452495)) (lf 3473751))) (node (node (node (lf 11342585993) (lf 100066497314846) (lf 11342585993) (lf 11342585993)) (node (lf 132504104607913) (lf 123151745237022) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262711230546) (lf 9371954907919625748556) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114783927) (lf 8707655929791062081578) (lf 17114783927) (lf 17114783927))) (node (node (lf 1499287) (lf 1116992774085738550) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 9150449844055423057960) (lf 16711688377) (lf 16711688377)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315)) (node (lf 70926621089857) (lf 9002947954557074407474) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 57727112224777) (lf 1117015865977405536) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 9150512896649229615148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150634525732254580904) (lf 1098975073886666764) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309873)) (node (node (lf 130304007577765) (lf 8265006115321614434320) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1144026463994478650) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 801730897652367396) (lf 62129722695761) (lf 62129722695761)) (lf 3342691))) (node (node (node (lf 1171471) (lf 131954482479134) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 1080973869248479262) (lf 7852236851) (lf 7852236851)) (node (lf 6510288981) (lf 1144050653250650196) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300009) (lf 8707908131370195288106) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6510092305) (lf 900825483422752832) (lf 6510092305) (lf 6510092305)) (node (lf 35738356244535) (lf 1116985074618368040) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 1071931485487333384) (lf 6778560549) (lf 6778560549)) (node (lf 141303956250849) (lf 8560172056890246201400) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 128104447402121) (lf 927820693310259216) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 1144014369366425654) (lf 15503777927) (lf 15503777927)) (node (lf 13429720636300764741676) (lf 1062977062656868364) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3375425)) (node (node (lf 12819194023) (lf 927820693713305616) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434569) (lf 8855337980866691924032) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 936838887815741476) (lf 132507192074417) (lf 132507192074417)) (lf 3482023)))) (node (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 92364614205470) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858316945) (lf 9150666030031676768320) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 9445831934216913190948) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 94562496757804) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107859607) (lf 6715389554328785485864) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 6272631650169745866760) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 1071953475719888944) (lf 8523833403) (lf 8523833403))) (node (node (lf 10846928731713944436742) (lf 1008916280780783688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 70922862583865) (lf 94563637608492) (lf 70922862583865) (lf 70922862583865)) (node (lf 16577781927) (lf 792723697592205324) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 1071971067906097212) (lf 3326221) (lf 3326221))) (node (node (lf 10994736873683535806474) (lf 7084324422609508073488) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 8855364996966898057270) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503521126143666995278) (lf 6567788577942053109796) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3440975))) (node (node (node (lf 9740061023700435124228) (lf 107212048072720) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460905) (lf 100059450884126) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353681) (lf 9150593976835685220424) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 1062940778772791334) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 1144008874291871788) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362543145) (lf 900812289283145768) (lf 4362543145) (lf 4362543145)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647)) (node (lf 140754603131070) (lf 855781789896507442) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 57727112241189) (lf 123156241842260) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624272048) (lf 8265042159511796252716) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904835915977) (lf 93462515236876) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227943) (lf 8781695128555888640080) (lf 3227943) (lf 3227943))) (node (node (lf 26941055082509) (lf 9371765723749927010320) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1116998268757737530) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372026984762366017742) (lf 8781415881189735350308) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539291))) (node (node (node (lf 900812294115631238) (lf 105564055535646) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466419) (lf 900825483422728222) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 1008919572671791182) (lf 729111) (lf 729111)) (node (lf 70926621139049) (lf 828755793951522858) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 12416376969) (lf 107215269134394) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 8265042157312772997160) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 7674647250169005228040) (lf 1597603) (lf 1597603)) (node (lf 17249067249) (lf 936849882932019256) (lf 17249067249) (lf 17249067249))) (node (node (lf 57728185999369) (lf 1117024662070427760) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878649893058) (lf 1116987273641623596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449976939) (lf 855785088431357964) (lf 7449976939) (lf 7449976939)) (lf 3506485)) (node (node (lf 129753983303844) (lf 7527172381168909221904) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967695) (lf 131948912214074) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084153393) (lf 9002812838871671652388) (lf 70926084153393) (lf 70926084153393)) (lf 3309929))) (node (node (node (lf 9961376916589078724614) (lf 139651063988254) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7852204069) (lf 1008918473160097822) (lf 7852204069) (lf 7852204069)) (node (lf 8120967257) (lf 9372063014101892137072) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283609) (lf 7674647272159237783600) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 9371954888128416448552) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241445) (lf 8560145008904202862600) (lf 15638241445) (lf 15638241445)) (node (lf 9482770504547611443392) (lf 9445777902016500924472) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 101716168319113) (lf 1116971880478392336) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 864791189650931766) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 8707601871202370748430) (lf 15906726061) (lf 15906726061)) (lf 3547567)) (node (node (lf 16040583339) (lf 1008885487811330064) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434513) (lf 918839882737614912) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856721) (lf 1098968476816998436) (lf 132507057856721) (lf 132507057856721)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 16040583311) (lf 9150593946049359642640) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395921) (lf 927847081992372288) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 9002866882067200196644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 113809185431687) (lf 878307491728326696) (lf 113809185431687) (lf 113809185431687)) (node (lf 1387172460931514404) (lf 1080977167783411742) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 16711885001) (lf 792708304429219848) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 7231952435987167510576) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 7084369473998944649260) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1044939574134423612) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289417) (lf 7084306408210998558736) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 7527172402059630149686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057627309) (lf 828740400788733966) (lf 132507057627309) (lf 132507057627309)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 819749693805658142) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573265) (lf 8265060189303468556360) (lf 123709085573265) (lf 123709085573265)) (node (lf 135256306770098) (lf 7674638259462424887334) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 26939175837705) (lf 918841537910636588) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 7600833269868454576168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297)) (node (lf 1999084) (lf 8707718983484380266544) (lf 1999084) (lf 1999084))) (node (node (lf 11342766215) (lf 112161125466188) (lf 11342766215) (lf 11342766215)) (node (lf 4362575921) (lf 7379562415175108132908) (lf 4362575921) (lf 4362575921)) (node (lf 66527500738601) (lf 882795691481792524) (lf 66527500738601) (lf 66527500738601)) (node (lf 3358995) (lf 1153049056546455612) (lf 3358995) (lf 3358995))) (node (node (lf 26941055131685) (lf 8264916043329066860560) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9150593966940080570422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194347) (lf 8707610890496253411364) (lf 16175194347) (lf 16175194347)) (lf 3375445))) (node (node (node (lf 9740205152083120300036) (lf 1116982327450206224) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686353) (lf 1008906378532012062) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 8855365009061525962828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130803) (lf 8781695105466144456742) (lf 16712130803) (lf 16712130803))) (node (node (lf 114361021636750) (lf 900827140072210486) (lf 114361021636750) (lf 114361021636750)) (node (lf 12953526455) (lf 1144006672785031208) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 7231889363602151653384) (lf 1876163) (lf 1876163)) (node (lf 70927023808625) (lf 1153019369732145202) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 57728185999399) (lf 136352529055828) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 918828887621337132) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 1071950177184858124) (lf 136905372803273) (lf 136905372803273)) (lf 3195179)) (node (node (lf 33538124849165) (lf 1080943082922786832) (lf 33538124849165) (lf 33538124849165)) (node (lf 13960323268) (lf 1080973869248479290) (lf 13960323268) (lf 13960323268)) (node (lf 70926084202601) (lf 7010555471708161441828) (lf 70926084202601) (lf 70926084202601)) (lf 3473761))) (node (node (node (lf 42334217707533) (lf 112163272884254) (lf 42334217707533) (lf 42334217707533)) (node (lf 12215279778) (lf 1080969471201902622) (lf 12215279778) (lf 12215279778)) (node (lf 1777863) (lf 9150666037728258162766) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950943288) (lf 1044928579018129450) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605059720) (lf 131952334995514) (lf 118759605059720) (lf 118759605059720)) (node (lf 11585104751532957909034) (lf 8855355982071061905448) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904033) (lf 1153022668267028536) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 92919941079177) (lf 756683904920043536) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528711) (lf 9150666019036560490540) (lf 4899528711) (lf 4899528711)) (node (lf 16040960235) (lf 127550328635404) (lf 16040960235) (lf 16040960235)) (lf 3473719)) (node (node (lf 16040468651) (lf 9371846788543219826704) (lf 16040468651) (lf 16040468651)) (node (lf 130855776862350) (lf 1117024657037197370) (lf 130855776862350) (lf 130855776862350)) (node (lf 111225898279995991730552880) (lf 8560118002699601379364) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1071961176731369614) (lf 9372062961325334003728) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843385361) (lf 1008911876090396736) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014928) (lf 8707800041680603316260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 139646433132574) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007709) (lf 936823494652559368) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360888) (lf 9002839867066505691184) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125905692598437) (lf 1116999922857476160) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 819749695819005996) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 9445777875628221857800) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 936856480001851452) (lf 3227913) (lf 3227913))) (node (node (lf 8560081976655523119240) (lf 756683907872915472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855504637150434525356) (lf 1062927584633257998) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 107212047859728) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661712) (lf 918828887084204062) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912724066449) (lf 927851480038883400) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306045013) (lf 828753594928267302) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 44533509398541) (lf 1008900885470511148) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 9150359772062875484200) (lf 1515577) (lf 1515577)) (node (lf 140752589619408) (lf 8781388844198808289288) (lf 140752589619408) (lf 140752589619408)) (node (lf 115457138711704186634747998) (lf 8781587024572645507120) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282290311) (lf 1080976073842098252) (lf 12282290311) (lf 12282290311)) (node (lf 70922862534705) (lf 8265006130714777223212) (lf 70922862534705) (lf 70922862534705)) (node (lf 66527500509225) (lf 1071946878649925644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 1153052355081388092) (lf 3178789) (lf 3178789))) (node (node (lf 33538124898341) (lf 819734300911386640) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181279307) (lf 9372062982216054931510) (lf 7181279307) (lf 7181279307)) (node (lf 17114734831) (lf 6567806592340562624548) (lf 17114734831) (lf 17114734831)) (lf 3539285))) (node (node (node (lf 11342520455) (lf 107213658325022) (lf 11342520455) (lf 11342520455)) (node (lf 132504104607917) (lf 105557411708958) (lf 132504104607917) (lf 132504104607917)) (node (lf 679955) (lf 1144026463994544204) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 7010555475006696325162) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 864783493069537320) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 6567833598545164107784) (lf 1892547) (lf 1892547)) (node (lf 70927023743041) (lf 8560226096787239862322) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 57727649128485) (lf 1080987066810892384) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 855780690384781324) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178801)) (node (node (lf 97318390292645) (lf 7527136352371890192400) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 112155823800378) (lf 1695823) (lf 1695823)) (node (lf 70926084202545) (lf 9002803831672416895012) (lf 70926084202545) (lf 70926084202545)) (lf 3195235))) (node (node (node (lf 9887797121270329483274) (lf 123156241842206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825623077) (lf 927851479636181022) (lf 3825623077) (lf 3825623077)) (node (lf 1630359) (lf 1144037459110920276) (lf 1630359) (lf 1630359)) (node (lf 113643749955257345633878072) (lf 1153014971685634090) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4362330129) (lf 139648916504634) (lf 4362330129) (lf 4362330129)) (node (lf 4362575917) (lf 9150512894450206359592) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 936823494652952584) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 9002866893062316474424) (lf 17248952545) (lf 17248952545))) (node (node (lf 128104984289447) (lf 864770297587548176) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 918834384642457654) (lf 13490512007) (lf 13490512007)) (node (lf 13429734148749317144652) (lf 140746078781452) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3522875)) (node (node (lf 12819243151) (lf 8855355968876922372112) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434573) (lf 7600959383852160712768) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 9445561718239270469668) (lf 132507192107185) (lf 132507192107185)) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 26941055115281) (lf 864783491727163422) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858317001) (lf 8855446067257749012544) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464106941382832) (lf 9445777891021384646692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091751) (lf 1117024657037197342) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844770111562) (lf 7674485120582419595272) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9445854496202495295672) (lf 936845484885508144) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125355601207458) (lf 927851487487967304) (lf 125355601207458) (lf 125355601207458)) (node (lf 70922862583869) (lf 9371765739143089799212) (lf 70922862583869) (lf 70922862583869)) (node (lf 15638257831) (lf 1062927584632881164) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 1153029265336860732) (lf 3195149) (lf 3195149))) (node (node (lf 1400875) (lf 9371702673355143708688) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897103) (lf 8781695092272004923406) (lf 62129856897103) (lf 62129856897103)) (lf 3457357))) (node (node (node (lf 1122313) (lf 918841536031588368) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 1080958476085461022) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 1080973869248577608) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114419) (lf 882796790993616934) (lf 16712114419) (lf 16712114419))) (node (node (lf 5436219409) (lf 1080971124496269356) (lf 5436219409) (lf 5436219409)) (node (lf 35737953558569) (lf 8264961092519480180776) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752589619408) (lf 6567788562548890320904) (lf 140752589619408) (lf 140752589619408)) (node (lf 115457101795695841518534718) (lf 8781478939281100046386) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786663461) (lf 1008919579315667022) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 108807751488355205487591464) (lf 792726996127137804) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326245) (lf 9003056047545201262654) (lf 3326245) (lf 3326245))) (node (node (lf 59927477723179) (lf 8264961079325340647440) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162629) (lf 105558753935418) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 7674611236765148987428) (lf 17114718439) (lf 17114718439)) (lf 3490135))) (node (node (node (lf 13490069641) (lf 107214597963806) (lf 13490069641) (lf 13490069641)) (node (lf 132503030800529) (lf 131948912001054) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308436063486623812) (lf 9150666036628746534988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781943) (lf 9445525692740786323498) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 9371810772940340330536) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (node (lf 70926620958785) (lf 9445831941913494585394) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 31339370061833) (lf 1144037461594194016) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 9371873825534146887724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579047833768) (lf 1153018270220419084) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326257)) (node (node (lf 96768634470564) (lf 8855301925681393827856) (lf 96768634470564) (lf 96768634470564)) (node (lf 100948774286038799349235726) (lf 113255335444538) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 7010564478907416199204) (lf 62129722695729) (lf 62129722695729)) (lf 3178857))) (node (node (node (lf 43432789811215) (lf 136350381572126) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852154917) (lf 1117002666804314142) (lf 7852154917) (lf 7852154917)) (node (lf 5973385289) (lf 9150666047623862812768) (lf 5973385289) (lf 5973385289)) (node (lf 141303956299961) (lf 9445795908718429044778) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 158336117374992) (lf 900827140743299136) (lf 158336117374992) (lf 158336117374992)) (node (lf 35738356244511) (lf 1144006672785244200) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906709733) (lf 1098953083654209544) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250817) (lf 9445615772429915291704) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 101716705222821) (lf 79170474590224) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 7379562420672666271798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429734148748914294828) (lf 1153051255569743884) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3440961)) (node (node (lf 11476983951) (lf 8265069165716397735952) (lf 11476983951) (lf 11476983951)) (node (lf 44535523123217) (lf 9150485886046581620800) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363537) (lf 1044925280483246116) (lf 141303419363537) (lf 141303419363537)) (lf 3506545)))) (node (node (node (node (lf 1105927) (lf 123158389325859) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 1008898681950502942) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 9372026958916594040896) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395719213236274) (lf 765703200144965670) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3288473615) (lf 864785697394393132) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669479) (lf 774711498777133096) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 6493992579054663139336) (lf 794719) (lf 794719)) (node (lf 17248985325) (lf 1098975073886765104) (lf 17248985325) (lf 17248985325))) (node (node (lf 10847144912192706764834) (lf 1080973874818842696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362592305) (lf 1008900880973905964) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 801730896981164044) (lf 15503777959) (lf 15503777959)) (node (lf 3162383) (lf 1098992666072973372) (lf 3162383) (lf 3162383))) (node (node (lf 90068884532266470469812234) (lf 7379472327789397770256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 1008906378532257846) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584177088541573198) (lf 6789149506826970382372) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3457359))) (node (node (node (lf 9740205138888510980100) (lf 1008895936393117712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879653521) (lf 864791188308672542) (lf 11879653521) (lf 11879653521)) (node (lf 8855446076609906966728) (lf 9371954905720602493000) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523817079) (lf 1071947978161750054) (lf 8523817079) (lf 8523817079))) (node (node (lf 114910844559497) (lf 1144021519279570988) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120705081) (lf 918826688061063208) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140754603065534) (lf 882803388063383602) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 31339370061863) (lf 123158389325908) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231119024) (lf 8855337969871575646252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915945) (lf 855777391849848844) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 9003056057440805912656) (lf 3309863) (lf 3309863))) (node (node (lf 59926672416805) (lf 864770297587777552) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 1144019866924613690) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 9445498667844487168036) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 107215269134366) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 918839882200645662) (lf 3959873587) (lf 3959873587)) (node (lf 974919) (lf 1144027563506171982) (lf 974919) (lf 974919)) (node (lf 70926621122665) (lf 9445561721537805353002) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1515657) (lf 112161125400634) (lf 1515657) (lf 1515657)) (node (lf 34638576115755) (lf 8855337967672552390696) (lf 34638576115755) (lf 34638576115755)) (node (lf 8929278100447367282850) (lf 8560090965708674318344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067233) (lf 1044936275599523896) (lf 17249067233) (lf 17249067233))) (node (node (lf 89464347826477860678582308) (lf 1144046257687216240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125357748953282) (lf 1144008871808499756) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742763) (lf 1062950674377408524) (lf 7315742763) (lf 7315742763)) (lf 3522869)) (node (node (lf 129754184655012) (lf 7600959357463881646096) (lf 129754184655012) (lf 129754184655012)) (node (lf 130855844044998) (lf 139646433132602) (lf 130855844044998) (lf 130855844044998)) (node (lf 62129454063665) (lf 9445534696641506197540) (lf 62129454063665) (lf 62129454063665)) (lf 3342697))) (node (node (node (lf 9961593089371192508422) (lf 774711505823563816) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852236837) (lf 1080976068271767582) (lf 7852236837) (lf 7852236837)) (node (lf 8120901705) (lf 140746078969916) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283577) (lf 9002812845468741419056) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 9150666016837537234984) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 9003074058645175894072) (lf 3187075) (lf 3187075))) (node (node (lf 128105521160357) (lf 1143993478645268496) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 747675607495917582) (lf 16175177957) (lf 16175177957)) (lf 3195205)) (node (node (lf 16040419471) (lf 1080943082922999824) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856689) (lf 1153011673150750756) (lf 132507057856689) (lf 132507057856689)) (lf 3408249))))) (node (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 855780697633505422) (lf 9371954874934276915216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843418129) (lf 8265069192104676802624) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314353) (lf 9445588739837034741796) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892722831) (lf 900827139132686376) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 123151745450014) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 74770817318920) (lf 1777865) (lf 1777865)) (node (lf 141303956185273) (lf 7674674293757002055728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7379517379178834346028) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 9445669789237164769288) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1062953972912341052) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160329) (lf 7379454313390888255504) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 900819986669961270) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676941) (lf 882783596854083598) (lf 15906676941) (lf 15906676941)) (lf 3375433))) (node (node (node (lf 11208302727) (lf 878296495001272336) (lf 11208302727) (lf 11208302727)) (node (lf 11215908654132547092496) (lf 94561892663326) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178595473) (lf 8855355999663247949896) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 927836092177694764) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 774711500521963560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8657838169) (lf 7674584199774221926408) (lf 8657838169) (lf 8657838169)) (node (lf 17181868268) (lf 9002866888664269963312) (lf 17181868268) (lf 17181868268))) (node (node (lf 15503532199) (lf 112163272949836) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 7527136367765052981292) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642313) (lf 936838887815544844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1071986461069115452) (lf 3359007) (lf 3359007))) (node (node (lf 33538393350187) (lf 8855211853688846254096) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 9371954895824997842998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735783) (lf 8781397866791225835556) (lf 140203907735783) (lf 140203907735783)) (lf 3391829))) (node (node (node (lf 9731907719) (lf 1116999919636250640) (lf 9731907719) (lf 9731907719)) (node (lf 106114751766697) (lf 1080963973643681822) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855446076609772716176) (lf 1008918473160163404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114800375) (lf 9445777892120896274470) (lf 17114800375) (lf 17114800375))) (node (node (lf 936845489248256136) (lf 918841538581725238) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 136902151184567) (lf 7379562412976084877352) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)) (node (lf 70927023808609) (lf 7674701316454277955634) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727112241161) (lf 139646433132579) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 1153014971685486604) (lf 136905372803241) (lf 136905372803241)) (lf 3244331)) (node (node (lf 59927477723173) (lf 1116971880478621712) (lf 59927477723173) (lf 59927477723173)) (node (lf 15839396045) (lf 1117002666804314170) (lf 15839396045) (lf 15839396045)) (node (lf 62129856913489) (lf 7674638258362913259556) (lf 62129856913489) (lf 62129856913489)) (lf 3490145))) (node (node (node (lf 9887652990688889487364) (lf 113262784528414) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133053122240674) (lf 1116998268757737502) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023641) (lf 9372026966613175435342) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950812216) (lf 1062942977796046890) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080563215) (lf 131954482479162) (lf 2080563215) (lf 2080563215)) (node (lf 4362575931) (lf 9150503887250951602216) (lf 4362575931) (lf 4362575931)) (node (lf 7047258149) (lf 8707691939896383438856) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 7674701319752812838968) (lf 17249018097) (lf 17249018097))) (node (node (lf 128104447402149) (lf 774698303697960976) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 9372026947921477763116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 129749620326412) (lf 15906726059) (lf 15906726059)) (lf 3506487)) (node (node (lf 12819243175) (lf 7600977371862391160848) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 1144046255204073530) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 8707691955289546227748) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3162479)))) (node (node (node (node (lf 13020446854) (lf 3359103) (lf 13020446854) (lf 13020446854)) (node (lf 1071961176328683662) (lf 774711497837576222) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192721) (lf 1080969471202066496) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014896) (lf 9002947946860493013028) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9346855575561) (lf 1080971124227833896) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1080987063388209182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 1062924286097981448) (lf 680011) (lf 680011)) (node (lf 9445854497302812229816) (lf 9445561724836340236336) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 94569275629730) (lf 1144019869408149568) (lf 94569275629730) (lf 94569275629730)) (node (lf 139650863194294) (lf 8264961094718503436332) (lf 139650863194294) (lf 139650863194294)) (node (lf 16040927463) (lf 738668406630367244) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1044942872669356092) (lf 3293449) (lf 3293449))) (node (node (lf 8560118005452542083208) (lf 8264898028930557345808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 918834385179476022) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1152999578522845198) (lf 1957999) (lf 1957999)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333628944) (lf 927836086473162782) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353741) (lf 8265069196502723313736) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473609) (lf 1008900880973979692) (lf 3288473609) (lf 3288473609)) (node (lf 4362543159) (lf 9371720700947792756776) (lf 4362543159) (lf 4362543159)) (node (lf 15101264080) (lf 9002749773083725561864) (lf 15101264080) (lf 15101264080)) (node (lf 115457138711704186634616894) (lf 9445669811227397324848) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503646887) (lf 1117004868713644108) (lf 15503646887) (lf 15503646887)) (node (lf 8657575985) (lf 8855301941074556616748) (lf 8657575985) (lf 8657575985)) (node (lf 108807751488355205487820872) (lf 1098968476816801804) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 1153055653616320572) (lf 3195173) (lf 3195173))) (node (node (lf 24741897609229) (lf 7084369458605781860368) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 900825483422728250) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 6789167521225479897124) (lf 16175194319) (lf 16175194319)) (lf 3359063))) (node (node (node (lf 13490004103) (lf 94568939094046) (lf 13490004103) (lf 13490004103)) (node (lf 132503030833297) (lf 109955995090974) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 7231916403891613597738) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691241495) (lf 1080963977066709046) (lf 3691241495) (lf 3691241495)) (node (lf 12953526441) (lf 8265006128515753967656) (lf 12953526441) (lf 12953526441)) (node (lf 1892515) (lf 792708305234821128) (lf 1892515) (lf 1892515)) (node (lf 70927023611969) (lf 8707800049377184710706) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 31338833158153) (lf 1080987068958376032) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 8265069181109560524844) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052579048063144) (lf 1044931877552914444) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211569)) (node (node (lf 130304007577771) (lf 7600923328666862616592) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523106831) (lf 1008918473160097850) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856716849) (lf 9445525689442251440164) (lf 62129856716849) (lf 62129856716849)) (lf 3228003))) (node (node (node (lf 9887797121270128132100) (lf 123158389325854) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204083) (lf 109956800512030) (lf 7852204083) (lf 7852204083)) (node (lf 2023575) (lf 1117024657037197396) (lf 2023575) (lf 2023575)) (node (lf 141303956300021) (lf 8707718980185845383210) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6509813777) (lf 900825483422728227) (lf 6509813777) (lf 6509813777)) (node (lf 1423172670715281452) (lf 1008898681950863400) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7852564549) (lf 1044909887320457224) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 9445588750832151019576) (lf 17248952513) (lf 17248952513))) (node (node (lf 101716168335497) (lf 900799095143383056) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 100061195747382) (lf 15503843527) (lf 15503843527)) (node (lf 13429734148749317144620) (lf 1062953972912341004) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178813)) (node (node (lf 16040583345) (lf 9150503874056812068880) (lf 16040583345) (lf 16040583345)) (node (lf 44535523155985) (lf 900825484228100160) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363561) (lf 855774093315112996) (lf 141303419363561) (lf 141303419363561)) (lf 3441009)))) (node (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672361) (lf 900812289282998302) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 9150593972437638709312) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818463007429755056) (lf 9003074047650059616292) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1140973577) (lf 878301994438541356) (lf 1140973577) (lf 1140973577)) (node (lf 105015777091735) (lf 1144046255204073502) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 8559928836122088685576) (lf 6510321749) (lf 6510321749)) (node (lf 8523833459) (lf 1044931877553012784) (lf 8523833459) (lf 8523833459))) (node (node (lf 125355869642914) (lf 109964249694280) (lf 125355869642914) (lf 125355869642914)) (node (lf 35738356228145) (lf 864785690750566444) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577847527) (lf 747687700647411724) (lf 16577847527) (lf 16577847527)) (node (lf 3244301) (lf 1044949469739221052) (lf 3244301) (lf 3244301))) (node (node (lf 10994520700901422022666) (lf 6715389541134645952528) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 927841584434233398) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574799) (lf 6272640672762163413028) (lf 69826572574799) (lf 69826572574799)) (lf 3359055))) (node (node (node (lf 40134925950981) (lf 927848735286345744) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879686289) (lf 1116987273641295902) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1144024264971288648) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114405) (lf 936839987327369254) (lf 16712114405) (lf 16712114405))) (node (node (lf 97316511015049) (lf 1116987276527599660) (lf 97316511015049) (lf 97316511015049)) (node (lf 66524816023607) (lf 9150404808059149271080) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 747672308961034248) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 9002839868166017318962) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338833174565) (lf 1117005968225271886) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744817) (lf 7600959372857044434988) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751488355205353373736) (lf 801734195516096524) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407))) (node (node (lf 59926403964941) (lf 8855256889685120040976) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1008911876090232890) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8560054952304818077732) (lf 16040911055) (lf 16040911055)) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 10939219998) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607889) (lf 136347495383070) (lf 132504104607889) (lf 132504104607889)) (node (lf 729159) (lf 9372026965513663807564) (lf 729159) (lf 729159)) (node (lf 9372063017957968363702) (lf 801734196187250730) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237129) (lf 1144014371850010678) (lf 1237129) (lf 1237129)) (node (lf 1116998273120780456) (lf 7527172394363048755240) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990851) (lf 9445525674049088651272) (lf 1990851) (lf 1990851)) (node (lf 70926084087873) (lf 855785088431390776) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 1008900880974118956) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052578913616040) (lf 97860561813516) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375413)) (node (node (lf 1062946280693907620) (lf 9150449830861283524624) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 1008919572671742010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 8560090981101837107236) (lf 62129722499121) (lf 62129722499121)) (lf 3211625))) (node (node (node (lf 43432789794827) (lf 136352529055774) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094107685) (lf 1144024264971190302) (lf 4094107685) (lf 4094107685)) (node (lf 8120901717) (lf 9372026976508780085344) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456441) (lf 801737494722134064) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 918839888039215168) (lf 303139) (lf 303139)) (node (lf 69823350956091) (lf 8855446054063609479208) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443580645) (lf 1152996279987961864) (lf 16443580645) (lf 16443580645)) (node (lf 141303956119745) (lf 8560226100085774745656) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 97318121808009) (lf 1008885487810887696) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 738668408241160206) (lf 16175177963) (lf 16175177963)) (lf 3473729)) (node (node (lf 16040419495) (lf 8855364976076177129488) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192783) (lf 9371846814931498893376) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 1062939679261163556) (lf 132507191877809) (lf 132507191877809)) (lf 3391859)))) (node (node (node (node (lf 1006706695) (lf 107212047630352) (lf 1006706695) (lf 1006706695)) (node (lf 35737416572945) (lf 1080956277062172702) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595529) (lf 9372062987713613070400) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577896691) (lf 6789194543922755797030) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 878307491996762156) (lf 5435957263) (lf 5435957263)) (node (lf 135802505322675) (lf 7084324435803647606824) (lf 135802505322675) (lf 135802505322675)) (node (lf 778319) (lf 6567779555349635563528) (lf 778319) (lf 778319)) (node (lf 17181868268) (lf 1153018270220517424) (lf 17181868268) (lf 17181868268))) (node (node (lf 10847144904496058220550) (lf 1117002671837872200) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 70922862583857) (lf 1080958476085575724) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076870068535266164902) (lf 828752495148040204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 1153035862406725692) (lf 3211535) (lf 3211535))) (node (node (lf 10994736881380117200906) (lf 7527046280379342618640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 1080963973643927606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584177088541540430) (lf 747687702123823140) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3490127))) (node (node (node (lf 79791760605864921497911300) (lf 1008913528579162128) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686377) (lf 900819985864507422) (lf 16174686377) (lf 16174686377)) (node (lf 8265082710607389065360) (lf 9150666034429723279432) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 1153012772662378534) (lf 8121147447) (lf 8121147447))) (node (node (lf 96766755192968) (lf 100066497347638) (lf 96766755192968) (lf 96766755192968)) (node (lf 8120639529) (lf 1008898681950650408) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 8781397851398063046664) (lf 1892581) (lf 1892581)) (node (lf 1153061708850118846) (lf 1062947375842558002) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 26940786663433) (lf 131952334995540) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922744) (lf 9150485875051465343020) (lf 140750441922744) (lf 140750441922744)) (node (lf 136905372803301) (lf 936842186350477324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 9445777915210640457808) (lf 3326247) (lf 3326247))) (node (node (lf 33538393350157) (lf 918813493921529872) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 918844280247222330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 6567833613938326896676) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 2885787659) (lf 109962102112286) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 927847081589604382) (lf 7717969971) (lf 7717969971)) (node (lf 581655) (lf 8855446074954330406990) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 855777391849996330) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1777801) (lf 13086916666) (lf 1777801) (lf 1777801)) (node (lf 11584834534455804051498) (lf 9150485872852442087464) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1876069) (lf 9002812823478508863496) (lf 1876069) (lf 1876069)) (node (lf 17249067201) (lf 1062950674377441336) (lf 17249067201) (lf 17249067201))) (node (node (lf 89464347826477860678582280) (lf 1144046259834699888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125358017388738) (lf 8855446056262632734764) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449960491) (lf 104457765879820) (lf 7449960491) (lf 7449960491)) (lf 3359031)) (node (node (lf 11879669927) (lf 900799095949033488) (lf 11879669927) (lf 11879669927)) (node (lf 114363102445710) (lf 1080987063388209210) (lf 114363102445710) (lf 114363102445710)) (node (lf 70926083956785) (lf 828752495416639524) (lf 70926083956785) (lf 70926083956785)) (lf 3178861))) (node (node (node (lf 9961593097067841052682) (lf 878296496611885096) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1387141674337452068) (lf 1117004865827602462) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 15101272265) (lf 140746079068220) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 9445534703238575964208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351843) (lf 105564055699520) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 9372026945722454507560) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 9445831945212029468728) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 6346436645261274316816) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 8855301946572114755638) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 765690006005432334) (lf 132507057823949) (lf 132507057823949)) (lf 3227973)) (node (node (lf 12819161231) (lf 1116971880478834704) (lf 12819161231) (lf 12819161231)) (node (lf 62127843418185) (lf 8855355995265201438784) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347153) (lf 7674701308757696561188) (lf 141303419347153) (lf 141303419347153)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p33749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc2584fc3870e3f063d3880d0f113efe40688129f6f12047db4fbd8a1e1ae27ddc6470a7213742d186b89f7318d431b84dc8e531f243944fb78dd212c27dac7c70f9220127d9c8110ee5042e00d810a8e6f00fc39b88090e113ec628e851b08e100c6080851d00613ebe27a854e9f5b13d42c64fab812201a27c3c5fd09ea14540b6854e9f0b04147c34f838abe3de6030819a9a0f13f43504d03868e0eec1aa47818f7a1e0265cc13b19711bf62df86fc99fb0db40074cf980be01ba133c10504cd339602e809300cd099608282648d2b041434a4cdb899618e2669c4f70aa1331e2f48550806300c409846958c42099a346c68d08ce1a5264ac7510fb31fe43ec471590161c52646c8110ff51f963a387011eed1f2e04982268e8b1cdc404874d044d1d0e2e485308e771fe43f047058ede08ba37ec55b0a121bf208ac0ff02291bf62b784bd0fbe20243e5411589f604521afc50105df03fc08a429186920d7a131c03108e1097e2878550833b143c2a741178e2a202c3a741118a0a03f607f8110800f097c07f819d000e3e146724007833a03fc7d7819d01fa001c07f8d05022e336c67682911f6a331a08bc17d1a02138c0b18cb90a16067409980fd000e03fc131825d022e14042838d0319fa0d1c7da8cc70aba047425e873910161f320cec0fd000e03fc0ce8cc70dfa336c1778ce519da0a4616c8cf905220992177c6fd19b603fc17746fd81fa06740038cc705b633b20cec1a3026603f4003819d19a607446818ced191a1bf466d8fb104e609746728d0502c605f47d98cb91a02142c08e84e10baa1cfc2bac5750dff1c143f246fd81fa001c1738133033a334c07f8f8704ca3414143827919ca058c0be8cb91a02142c2ea873b04510c9e404873681fb03fc07c80fd1972336c12f816319ca0bbe67682791f0e3412087c0ff0346043a003c00704bd09a607f85070229097e0cc8d0501fe33b41398cdb04d204520ccc0ff0a0a0452003cd0719b6001c7d88ce4800f341c66d83271ef2001c0e8819d19a605f46808d030baa33b40b18cb90a1604cc12f811d0e6e1bf40cc425f833a334c0be8d011a06175467681631972142c099828d19f2066437e873703f2047c0118c9483331d347d54007864e05f468081631972142c6838cdb0266331c7d68f8304be1d1437f8739023e001c1778d0309c20662177ccc71f061d0c37e8d0719b60c9c0ce8cd319da09cc1778d049f0302a40354f79864e05f468081631972142c6838cdb01fe045c26f85010a0e14146818cfd1a0a0d1c30d81991ef2331a39dc751023a1c06380873a9ef303fc08b850719fa1404681819d19a632341e583bb1f023de20ccc1990aba1f4e3a584bd0e0a1f4a193c19d19a63edc1938cc69f6f068c7dac0ff022e13040d04fb3875e0eec7b38cfc9f6309ac6764faf8a0a045a683c0ff1a0e045c134c4c304d106662ae81989f570c941144f83833a3eac6694d079a0e03fc7c382651a0a0a1c7d68f8319c93eb67d68cc69a0f03fc0e88f870d491dbe39b88090e990c9e0d48c8c85df1dbc34e82ef064e341a7d6c133033a334c0b1817d19723404285811d0e721bfc3a28fab991a3ea602f81a9032d3e9e39c8fa590161d127d1c0ff022d3e8611f8243153d3e7e7c687129f3b0d24283835a9f371adc37d4f998692141c1ae4f9781fe13ec0884f8d90121d0a0cec19d1f1a339407f8f85822e14147c2419d81fe067467e83490a0e04540bc835d1f2b3e4c1a4800e9f270db424383a69f231f8c38cc7bd0e313dfe38b85738ff21dfa0cecc8d03a6340c1dd84eb19da0734663805f0aba03ec0d180ff1efe045426185730fbe1bf43a1819d05b63e427bfcc8d0032074c68183bb039a331c02f81a301fe05840bc8cb91a02142c7c986fd1efd3e4e6818c8d09d60d1c02f855d01f633b43a187cb033a12f416d86191f2309a466d4f8f80be06dc0374f8d82ea3e2e07f810e822703fc28381129f131f84398c7f90e613e1e31082689f0b34147c1c27919d93e0610885211146045c2808d0303fa17543088b489eff1c4c03747cf8e021f3c25e4f7d8ae21d0c40487de9ef332341088c950186024c4cf4f7781f6008c08f472790221c9a4eec9dd1ef23ddc1ff83e913ed27767be8f7713c60fb44ee4f7d9efa309c1f78c309efb101c1fd8c209ef704141344f79881a10041fa8c449eef279c4f683f313b53dd6010850b023d3dce556852b167d3dc60c8818909f615327b7c7ff10021dd27b4cf69142e29d42948a728f1b1fcc3c64f6d88fe10dc2574f6b801a140c1ae4f699ed228842938a1e9ed314ac2968a948aaf18142aac557097e1552379c141026a32a21d4c4810de612c21cbc0f901ee03ec6cb438b872e0e2c23843a3875211941d14f678692140c1af4f6581fe141c08b4f63890e03927b0c7c10a6f20343d345358a6e12dc29a43bf87560efa3cfc0ff0202063a383c7070f3d3d7e1b4841507bd3d761b483e29eb710a42564f59859a122407247a18e521f2440c441386f60d44209877d10161e827abc4f70a993d562bc858709b93d4e2bd858909b93d4615782f31e9f09741474f4d80b20e927a5c25d05ce0a0a7a4c5c70b823c827a3cf471e922a440768a049e9303c4079897a9e8f299c60b80ef13ad3d1607b810a9a4b349400b80131915349669280111949) (ReplayFast.packedGroup 6 0xef43cac7950f513de624b86311ef141a611e80bea09b114429b87c109551fd624d834f209a1142383c7070fe9412e03980c0a04b1e9c2275001890212ba7d4c4e71e893de62558f6108a53dd612a80c8897b1b448004009801212f27a5c69b0d5d0d9e1b384bc90231b744084d0382460aa2406c80d0cc5204632986ba901b11741c0480b87560f4a404c79707a5200609182a08fff165c1e947f989f20d6a3fbc7330e3201c23f9c369073d1fae06a87e7805211c2209c34708251f761578f4a8fa3084c812410b89e6042a3e6c0f91ef11f262758d028de704fc37947bd828e3dd23bdc0fb1f51046e07c811a823f03e408f412181f2048208ec0f90239066e07d819a832f03ec0cb419f81f6067a1a8c34706a10d4e1a3835286ab0d1c1aa4455889211521eac49f07a9113e224844e8957127425546af89421aba075c4a301d51ac625086b08d5b128435646b589421ad21ecc49f07b10f4e24f83d287af127c1eb476d8ef61db23aec77b0eb91c963e487248e1b1fe438647b590161ed23bec80b0ef91cbe405872e8f2b1fcc3ca47418fe61d023c2c8010f091eee40087fe8c3b203430e47b1901a1ec23c8c80d0f211d6640687588f6720443d940cb9022032a3b8c7710fd51ee63b887dc8f071dc43c143678f7a0d9a395c7bd0e551c8e3de87228e1f1ef438747b790121f9a38ec8090e3918763fb861c897b1f4425e47b58f9a12f224ac7bb09291ece3db84948f631ee424a44638f66118a3c2c7b108c51c963da846286cf1e141b340cb8e4a032a7ffc49d1ffd1ace25086b2a06f122481b4f8381f63e0a1aec34906b904c6080813086b30d241ac435b86920d6a1bac34b06e9068608181a0994f001c6534f5981a63d62507c47f20950c261848a0ea0cf19343124f5b88fe3d6a832c0550182418e041800ea0c311fc258505f88761bb42594ff38d1e1a3455586451fe541761b58470a0b7121437385450d15416680d86669f7b19447de50578aee406282ac5110aa5414e1b48470a0a3051c6cf477f8446179239dc73b0efd413e27d8550a09b3f041c0504b885212ba824cf6f06611e2e400878aa08f13747dc86450d15410e2be9042a08b163c10450438aee1372820c3e9168d40fe37684b0a07b19ac3fd880f9022128440786aea0771a7c34584f504bd40e634d84a10602190c35750378c960b3434945e18bc215a41e450358b561ae423580871fed40ce15c863f0cd511462248450a06314a42968b3ca05f0d8c1c247ef8bce1ffc40087eea05b1a4c2898470a0571b64814c6470d1d1c0e201840907ee2c9c5928f5f1651002600487bd0e05409e02a8439018d378e13e8de288a711242294cbf8cd6165c557caaf10051eae3e487aa995b342c656813b197d1e5e4088796a04b088410f89a6895b1bb42564fbb8d1618947dd43f58a5a11f401c836307ea0e127efc6db1f9316b435e4aaf8bca1fc63f987f0955b160434f4aab8c9214e43454aa98db22a9e32386ba9547107c7ae4aa18f4e199a54fc6ef04860cf2151c6270d4d0a86150846f0545283e329897f8dbe1aea43ec0551ec51d8e3b18aa9090621f48038a9e90fb1d8c554848309621b0c2578a0f1f922ab4076897f1eda10ec2188aa115562a8c23e85271f922ab455382bd0c62112424d866d08a61e9e29b87fc8ec721f45538497090e2a8450780f1153e2abc3b182c501de25fc251887f15563ffc3e0880d0f4e125c7e48aad0c623f7a43fc6ef04ae0d0a43eca0f01e22a7c3b182c501de25fc069887d10fe3fec0724aaf8ec63f2455686c30d8e2abc32983090d75408e15e90218c62199a80fc28f201b0b843b0876b901a1daa75ec449069e113a3afc8110ebd2a961a78ebc953b16c480c4763954a1d8c5548a9b8906401a3b1ca9b154a1d8c36f8a0f019e1a84313900d1f922ab431f847b153a0bfc1598f4f203b199c646cc8d0ebd1d8e8068a9b1f922ab45578a0f019e0c1454e869b1f96205440087631e9d406e7e887fa8f5f20443d78462a033193432884dca01b403455490178d86404a806c6c3154a3f2455686c70da22abc5558a0f01de25fc12b830b068112b621a847f09591de63bd8778954b403454d8fc9155a2a7c15b863f141e128c06780ed01e225fc5548483095e3db421d842515422aac552847d0a4e0d8c33587fb10221ebc2318449154d405640b879d8fe61e72809c483096140462c0900f88660f1a806cfc9155a2a7c36a86c915522abc805c48320093d3e31f82b31e9d402621d84b2a00f1bc425850058dba12c2801c47d2003149c3354fff88f210242554ffd8a2a15427fdc047001d3fe624084b09fef109c1f14ff58c961a3a7f9c53f09ba3fc62bb869e9fdf021c7af4fed886212ba7f5c27d1bb93fa61478fe790021d8a7f2c6490c8a13727d9cfb3101d3f8e20d83c48f8f1f243e34fe186da11c27ddc53f1f75331e28784f5198d3f7e553844908e6114a7eec25d1d893f6e2d885b509b93f5e37086470c6a18dc7eb4fd984ba3aea7ebc6b90b46169c26e4fc9941e3f245078a9f0dee1bac55482d306862a7c12080ef12fd3f260788fc88ed31dec3b44fd5890a15143494fbf9f7e1e9a37bc4810ded3f4e3df8fd19022203a7e7c5810d453f36250864305f61aba7e5c4a10c860c143574fc99f6e2aa27e3c369074d3f1612e82828def)) (q (ReplayFast.packedGroup 6 0xa0a87cc7310e2d43de2a48439074543ce87990f921ee392c0e28d34a1f306940dd81b91a7543de0d681af1a9543ce8798dc31a3606cc6d550f3a1e634640df8db0a1eb06b40d88e98a1e706a40d38d20a1e314147d1497fa12e25fc351861f166543be2c181dc818f021c06350ed8d663f4c25550eb8d8a2f7a874c49b08a50e361cd838d08e1439e289851108e1439624b84529f8b0bac7e250e387fe3f0a870c5050c71437e3d38452954b09741758aa4a15b13dc85650dd8d8e435a7f5c6d1152d386e0d681b91ca91eae3d58e1b1fd63b1270dc27304ea37f23d5ce1b0f563cba86dc63121ad203e40784aaa1b318f431f89baa1af125c84050d588ee434e318849b2101434624d86310c7e4202867c34f08a1433631e863f1741432e33390c99f6a12aa863c63d0c7e2e9a213c4270191065e0308196a18b108c25947ab84e23b523b4c76910351d6e3d5875aa18710bc25950c186023d3a7f4cfe9102942fe7d2874ea17b016416480d31ec542ee37f8570a17316b435f4fd5858e192c7ea480f901e1efa85bc581078542d62428545073d42ce21980c2a1630c1c19e4ff5858e3fd2835c47520d542be1599080a15b13d43534a9f860e2a7a5a6cb4d0d8e2d2a855c5af083310641f050a9880a102c59a4fd58dea3f52853c5ab07b942963628b62a12f1b7c3504b3389fa18e2598c6e320512cbe7bf83509657152c3494b058f061cd22a0c541202e2c12594c5470d192c9e27f835a964b149c23e863d09420eac1b1859707a61e6c3ce8385102e1244356437586ea11c2582c541090612c4595854116521bb459785411f6e2cc42419005166618f423b8b27093618c422985370ffa198c33385e10a4e0ab41598763164a2c1402c889ca0df01d4837479589360efc3ca844ea0ef113c82bc7a70cc52ca659584490a82120c50784af164a0f9c217841708ea2cbc594849f06c63edc8028b311666149c31e8597070a28a63cd881520ed0e163dd878b0f0a19ac1c280cd055a28a2402c72510093fc61a683c89f43140c1ad4b2d8566199a514c03501c9227e1b483dc913b034c07245e18a520afc336457f8b561ae22a0c57f0d8617842a08b2d1656125c239889d113e3fc422985370ffa28a40998fd716621b1c59985ad0d7218ec3298b05056619a42908ff31f42183a7f9c57d20ad3f5e24482d5133611bc072804d001d28a6595849708e61b0c7f884530a6e1ff4592876314522cc4363852d057e2ccc33485ad0c761ae2514ca290ec52c5e324847095570eac3d94a299656125c2398ff108a61e9484b889d113e2aac7eb8b330ebe28a47fd8f59160a0ac43218305019e0a3c12e8b169fe32cac44e889f0c4e18c45988aab89123fcc55582cd04ca3fc434f857d09ba191431250a38b0210cc30b4ce186c6202a4cdc4890a8e0b54349457f8bc215045928b2d1656125c2398ce1166240ec59390a308a614dc3e084ab07ce102c1f8899b0afe2ca2851c631165540ee24b847307fa0d3c8264ce1964a2cac24b847319c2189c31b84530a6e1f0425583f107fa2ca4593858106ba40ea670c4890dce227444f8ff3162e0b5406e82cd0ec63e2c582826504ba33846ee80390296266c1228e7e8aff3f8c1e3857f06b942867f1909386ba13fc1e34ff38dce3fca834c52d206540ee20c83c28bc315045928b2d16562cbc2049093165a2cbc2f086cb16661b0c2a0889d113e191c35c8489211e40ac16a903a8bc32cb42a08b25165e425c5958473092e3ffc3e0853708a20d3c593834d0f8a1fc43df879708123f8c5948363214217841ec852b00e61d8c0299068a143163c2cb8b33213f1b6484ec6470d7142661ec80990bc9150e2a184dca0b7152421c8255074634160c987038a0e0a422a0c703165a227444f90991a0a15027cac46f01c9150644e85410a922cac7ca8b27090e125c239905b074e0e8c598836106d20d341488b2908a215f41f583ab0f4a42243cb86c307a6163c3064f9588563e5284dc79d0f891506595849708e61d8c84d8f8b0a82341621c90968a832c9c2438b2b092e11cc82d8b31057e18c422987a50a6e1e5c3fe8d050a421504334866d052218ec22e863d0d860e8459983690d722ca42c78e0f87d6202a682cb27090e0e9c1d183691ece2ca41f58d051c1e054c79e505b8a8a0e9c1d1846b1ece416a84dc763165622742158f950a4215145988631057e114c29b87fd0cd219b431d863d0d862ccc2d686b89f2b3e541d147038e062caa84cc04f001d1c0e5968703212f28a4077899aa12b0344007506586d2110a381cb2f0e064194849cb310da24222846c2ff1e9d42262398f78a0cb2cbc243889d113e419484486c30d962ccc323908d21231ae4847c5b50b623ee2844d06500aa3d645828b2f0e06121c24b847309561efc3e08fd10a6e114c313908d21122cca846c6d90c8e1a7c34586b909ea422e2b2858ca11340e458b5065913a227c8324703913a227c1fb87031652421e042800ea0cb10b483250858f3a205c3594fc3869e126c7e18450a10718c422950819542114a83fc3d3202a1ab283ec8130a6e114a7f0c47f095d00ae0158fe0a0f70e9483cc46b0d2541de1e9907589261ab27e0cfc1089d41ce34d863d0d8e1aba838c36907bd41be1b183d48faf14c43da87d6a0db03540074f619ec2113a835c34f08a2) (ReplayFast.packedGroup 6 0xd2c2a48f4c849b09341a1502b85a20d0a6f4c6532055248e1f38de9216e245649183eb07fa2452491c92307e2244a85bc349216d48761a4834b00aa121c1d0521ba4361b543678962a43724343638910a16b0d242c083c8a14f0d2c8534cd5993233546e481391c4d37a61a4834b2169035e6f486cb0dae137490986c301ae137436586c32422258c169834310f60904077884aa42f12241a5864b2057034c23840d7921a244484e864706961224238885d019a240424b847315520bc406c80d72056189c22987a503de08142dc8727017e23f40758075106148560e7858c9bd3137490989530d8637a448286cd12ae191c554909d120a0d2c7bd88e305ce122423880d3119a09740f7832f1ced37a690a8de909b9452e12e914a9bd33dec9098953242e0ccc90c8307119937666ec921b1bd209c4770521b84da09ac6fc521991c6097411a88b105d63acc158823b1119485e3618eb585a60cfa6eccdd91d6a09dc76042479f46091c177521589ba484c4a982d30d860d0a909c6d30da21b144ab890524230c2c4bf493391f20d3c4804921926624841a7894aa41f1b8484e520d88e612aa3f9c41f0fe5150e29e8542a4173f4c81c5209860a0c0c58152078b52169426e52058d8a2a3a901c0ef1331466610081908f7b008c8cc40f981f21ef2900c1030342134c00751ff83f202fa3c8c47d0f2147f627d817f01f9477e0b991dea3f71c3c39951f98aa247de264858ca34b06a48d251f5830a182412c51ef8a2a47ba8f9c02723e3146409851ef8bf23eba8f6c39d00b547ae7cf8f82a3d30c1c19d51e78a2a04c28dbc6a1236e1a928f2c97d05ea27228f1d1c514d147861818b6aa3bf14540138130a3bb15740cd51db873a02fa8ecc6c718c9475e2ad8570a3ab023c00f803aa3a711e45f751d185fa0bec17b8a3aa39f1c6403351cd86062b52511c2f71445472e182830114994726074807aa38f00848dc51c585fe2ef28e1c28b02394706030819aa37f157c0cd51bd8b92142429951bb804646e2562c2fd1589465e0029196a373143408f519f80c2467a8dbc5830df546d6011850b023d46ce3868750a363047c8d7c533235b1ee439f50bfa17e089a67dc4890d25328e6518151029e33ea651ce0102b6328a8d5c01906a23dfc03451a980263d128d3c4ed23463e242b847958a121e528d2c05f233d1e5627387952347005c7a251a1872a3e728cfc55f045642fe85f819aa337008c8cd519d8456045c035519b8a16466611591978ede047a8cac05f0335464e2418feca323249c492800ea31f18f436286aca31b090419d518b88de1ae410086ba986330c461383f11889461e2019186a3130fb41f98c24a30f0fdc2048c2098630fac1fe8c30a30b0f741f291838172111a8c0c4f509fa1a2a8bfc47907e212aa37ec4e10df945f61fb859722fa1ab422c845d0956426c1e9517d902e20643ce87c707a6115c255517b8b2e1ffc3219084a2f311e4204880ea2ef352c6e181c91d3145d627c839906b545ce2b3850103a216328b8c5290a4e2b6a8a8c1d12289406e31e901aa0631fc43e24cb389fe140c353479187fa1e4264ec379184d326664e814d0282056464c4c9d993a054c09d8cb2993b454464e4d559b9e07146aa4d539b9a07146a94f739ee637d46b281bb1d2d3dce7b98d4f037234a27b9c1c5037e3722715c5870d4533763b190311ee62d9265accdd02a604ec65a4cdd9c5604e466e4d1d9a3a45c472b81c51a6d45c60d681af1aad34766d68dd3036634728b7d16f1be606bc6b1516f836606b46934d3f9cc634fc0e28db4a2db03a47b4515ba2da456c69d81b11a41456e0db915aa2db359c6fb81af1ccd45ae8b581b3038a36e28b5cd43035a34aa16ccdd505b236b28b4c13b0282370a8b3c5e91f5d39364a98527123537167268dc5035a3a428b2d16322ca24742018912a2cb10241fe892ca2c7253c48d83f3126945866ac86611ad9457e6b681af1cd925fe36f8aa912fd4576856854ea2b707246d8515984ba2c828abc8cf0da2232a8aac7ad0eba0a12864d0c90cd5454e713828d1d4545460a38d98a29f05dc7c5514d97c209745d242dfa11a0bfc16f514b856237428a4c0ef14ad36fe6df8d1d034a35226dfc1af035236fa8a3cd371c9206ec6d651458a0203f216fc7610ed60b7a8a1d0f91e893d2e31e8f4aa2831264255513f8932100c255513d8c2e0f6c307513b820203fc0c651398856160430b449389260f4a89bcf530d4544d6093851ea037199c80d86aca267012404180bea26313d40c6512fa0321afa896c049001d44ae21680c8953b1aec54e86bc8f2b14cc3c9c7b90e691e461a78363092e1e541df87930f221e2c3e083810cba12aa894c69b101d449e234846d074944961b8808507bd448e2688638a2430bac76250f780ae43da86ec63d21b9447e0678768a23b1bbc7e74769a0721da48604b05960a0d4288dc439019144660d28e769f8b0bfc067908d0ece1ca4075475b88a61d6c7e251178b161a8a88ac533007e444e38787daa2230f6c221510f87560f5a886ca030d8a281a885c5830d451ffe1ff83ab06c61ffa806c25d05fe40348464805900a19aa884c58f0d71441e2d6860ea20b11fc21b84b4a20710c4259508d819e4232880c4d10b1943fe3139096a1fb1bc425950fb8a4e19b2141c4530eb6))) (q (q (ReplayFast.packedGroup 6 0x282a951c2b321a94a861fe89e2a53f0c1c8c6529d8c4e425c54b529b81aa012c93c5299860644a294bc6311d794a563f88776a46f149c1c251d18c62494a5b9c2f905ea2dca52cd1d1246e2962884c63b22114a4e3e882190ec54a46110821b0ec520461868810a51f2a8483b82b30a4e2dfa83bc47d09360d3c3189076a51b1b7435d524387560d8c921444d9b961134729528b8c7e18f45c15289869611c2943c56b0bc544ee26384cf0a9a44ea812c47720494a167d784f523ed4a0e54480f118d14a060f581e70d8149fe63680f1151949f66368b9d24ba2f6293dcc6d24662f6293cc083025a49aa93bc1e103be0aa293ac93d01e221aa82ac5ad24c61b6c82a5155a2aa43a2939c0d10065449e26384cf0522153c8934427848a109a938d14501fa141434f526f95b62bec31e8aa0a4db041408082a69d1f3a3c191832b1d3d3a3e74783251dc93a0e741832306320cac7484e83a4da3a0c1928ed6a4db0c741898e80a4d70db40194f3580aa3cd4914523785ea48da934c3a70742499e27c8290a0ab185430984f520a9499649d893d001d498e2d686db0d71497e92f80ed24c303cc543525f92ea03c44fd502188ee40824fac40708060fb44fa525da4661a6c173825d1f83204c3b582e09013112424d87b088af165c65f85e508ae20243f64cbf8c7a32fa022cfc10701010e02180010089199633284590cd9496e1ff85271f8549662d7889ea4af1fec7e89232a4ab18f480ac5970d6640548875253893611dc9294aaf955e1782929c527069e4096812866ca03b18fc80e908ca1f731045d58c710c7e2a825c6c631093611dc22990d30a6e18fc3fe90fb171949460698053249f0b240724d03861a194c06982c91a0549364298855001d492e546924981da2802550c47d09360d3c3188aa0a48f27f40768a88a24713048915245810e41c62109070a48718f434d859720fd490625183ab06c60e043c387970f5e039c1ea523f85d2086c198441d88fe1074257523d810e16e41f15215848a485291dc2e90661433e24d90cea473133c080810309aa16ec104523785e60bdc52552358b061a9290ac057223544ce11e9132a34f07248d3519b8282466a86ec47b21b90b7e12e82dea1c711d487144bd88f212f27e1c4751f851fd623a87f4a3eb159c90a51cb817a47d28c4c2fb239543d60d491949863461c618461d87ee4622226c1a521e9032e22680ca8897112c30e52338d9248ca906c4972419459e281835c8217143c8b340f781ee042a3e4c0190f9148ce34d82f7245d48c62cb84930d6148be31e86aea45b3ffc20487c50fe2179a550caa1089d48ae1a584890c8e11c28bec69b22f9489605f915380ae10f22ffc4d7098a17fc31c86eb1dfb09041a14e179c2e3bf413c827d1bcd3bf676f8f2904f637da70bcefd1c2e09dc7944f35899a13142a98c990a9d39f602985508bff13142ff81a31f46134c0d08e45848243ca2ffc4d30bfe454c0d08f350482135c1a584cd212e162c2c186a10de21bac722833b03f607e41f280c5017e015421e45ff848213147d182ef1e6a0b3c029834306760324361830b07ce17fc37886eb05e239f4411886b211221da8a9c24103aa3de641188509e6b131412581d903ba0bbc167805323fe0cea6d3c34b084a021c1ef4d0b86920d2c26684c508fe10dc1cf83a100ae153a454c8a9117a165c45a4cad9a1632b40a381531b4d365616986470dc633ea598c42d2439252e2938d94928b0b4c2448b30904f0d241e44823904e208c46a48df80b248a246ac4d7098a18e43524823a4561bbc36f86f10d86209c26b84cd245a208c722833b05e239f479a88df11d6258c4a2869b08e6125c4078643060e235246fc2f12112252c46f863d0d361abc40a8fe7211a0c1c4644f3586920f9c90e83c5018a021c48a4e7d8692254c4ab893d11c618f423b86310d361abc40988150a6e1eec8748663125632ec21683c4904748b491586ef0dbe1bc43618827244a208c19d82f11cfa254c4ab893d11c618f423b86310d361abc40a87bb1fce198c2f0908d1976223485e88cc9cfb0d24077883b108e11dc7bc83e708060f1441a4823a4561bc43779225245a1a7436f8827099a131416782c5066a153c73e80ef1076211c4258823105218c429483051e6939f600684cd0262135c133883f12a624f444688cd0c6214a411191531cf948b6915869d0dbe1bc4361882706720cdc12084d71ef648b44a98957127a238c31883031e123b241358eeca45b03bc41d8847109620b423b86310c7a0c0c7848ec904d6435a915c8271c99487e0bb80fc9c9b135c26286390d413916070921e9b2b165c03a8d949c270a543794d0b9a16391409c8e1299ab134c26b84db099a13144a78953119a255c47180d70ed132ee726894e993310e490e46f3993233543798da3029632ea914c3490696121c1d25227a24e3d8a69fd16f1a7d209e375882724330b4c1a146718ce211c2413c6eb0d4613141238fb70dd60b4c90b86a10c4e486412080ef09ae3dec7db84d309b61334262883b105a20a4239849704ba114c29b87c1104e162c2c18835244a100c06b920c904f00349008d1d104d486626b8f7b24322332912c84301de253a911c24b068542de21990b6a443041c8ad81c722d5487e1a582c501b2195c2385119a232374a7a6c4870692) (ReplayFast.packedGroup 6 0xebc6368c3d093618c41a78aa124a649bc2279025218e31dc02987ad0a420b2412a875d03260d640838e85064a0a1282dc8d513a6306446a8c0d0c7a416c357907717e2435499bc2ad05664cdc43e50778a4e41da82dcc0d0c7a0ebc99d8bf100aa435415682bf20b62b3a99dc63d154241dc15682b3057e14845be8acf04aa014c99cc12303214cde0698b7ca4df0ddc24d834f24de14b481253358f764082999c7fb20414cc631e83030d364bd49178813102a1dac3dd866304f209bc170532f8e021c5a996c21b250d4cae3798762a52f126c94b5329847a1552993c407202b01d480a480d889e1ea429b878d0ffa2032992c5290cc94c8e2c79314a0df10041d5906ea643084405f531f869633f298ec47f20094c6e3fd9002a63313fc27a839ea62f1c5438553158ca60c3436050b98ca60c3485c43d38b920f4a989c6530d714c460d28dfca61f1b94804530d8c7e0adc333454d89ea1532985c3ab10114c2607c80210e6d47a617a91e8a0db41b400752a98db64aa49315307a4c61b6c7f9869ea60b10847ae52ed8db6442a96cc30d1fbd42be8579020a0db41b40948049010a0dc401952d580ae0e9a964c79d0f514a269448bb705fa2f8a944c2f5060630628f4c2f916e144ee60682f517b142be23080eaa0fb03241ed80be9e7b4aec29682f517e1235654d88d49def449c84a8ef724513c767d881309def1314266854e8caf133426b865725113b9e26384cf0a99328e26284cd0a991fae069926d25121fac00748d59dce235490890c725b24a8c77b8343047608d47c58ca29def0ab462d869b245e20547f390d5211a2e72774c24306853b9e46a8ed3858a3356183833e9947335415f8ee51bda09f41388eff1f0a3ae246ac6df11aa0b1486382cf055a0c4437786af1e7a14a49518c5b25ea116c23b92ec98b743545ec48d58dbe316c77390c711aa0cdc18886ef0d5e099479e92d91946208c77b83af0cb23d8c0689127001d328e18886af0a5219642aa8ed31dd2092c78e8f8b19453b9e11d88d49da70ebc22392c91e063b9c1358ec698b7235419b80d30c9e040411d8c5b1ec6009c9824cd595f62bbc55f8477093641f262dc0d30c9e316c152846701ca009c8c6805a98b7034c3278f7b09ae04b498548d598b61bbc18886af11aa47a436f90c71e3a3b4c0278cd49e7b2afc55a80cf22753b4e32c91710aaa3b4a78ec5ff008e42ba77bc04f2612499423b849b08a61e9429b8fd10ffa178457d8f4b157d3b4e1d7844725923b4c78b8ef703323cf262dc8d506221bbc35786df075e19648f4826518b63d8c8b885551e3a4b3e06480bf24ab021c21e513b95f61da455a4f3d84ee382a78ec44725923b367668f1704d63bda769c3af088e4b2478b8f3d04f23bda46ac6df23d2431c46a804d19ab208c85748d58dde1b7c8f48c5b1ec6235262dd0c70cb203340688cd5215d235636f833b23d2099417883af06221bbc357865922762354411800f2266111c9648c5b259e3b4c1358f1c91ab44ec34e92d511aa14140078639024a4c1a857c00f261249944658477093642ba62dc00f212a0494072846524e601cc04489f50c6231b492a8c5aa617041400753098c624992983c4cb1ee14c16411800ea60711dc8404fe9819e3fa2980c0d305514bfe3fe85e0a547431c63692a3174d193e15482a10c9e3dea88dc05522354bf64ef89c10a4e4bd297dcfd10d6534161ca83931a094be65ed8c350a5a4bd297bc6f106854bd631e869b060640f28aecfbd22b94bce26084c90a9d4bc62b585e6a5df0e742aa52ed8ed22e72975c4f503254ba632a864f1ea54b9e26384d50b194b96899800ea5c702fc970c0731f8944062619100a5bf159c0d04deb84e237aa96ec0ff0206075296dcfd1245d4b6696c830305fe2e9a96ccbe3060a2dc296bc6df0d454b560c981890a2a3d5a969c52915b14b461c987f8a59f16f41d7844725923be2966c23523d14b2e03a83d4a5930ffc20389e0a58f11dc23e8c32a58b0fac8a052c38a023e8a960c3e7019139567368e55037236f295fc37107c94af604383e0a5772f0c2968abea57314b424d834f20494ade044800ea56b11ec24c86311ec14ace1818f4aa56301cc83852af84860d02956c5ab0d724aa67f986a2a4b3107c92c46af8d5e303c3578c15255218c423d849917e63d8460752ab81de2752954c6af182a29946078487075e03bc4ea805521120f9c1f5926906d23022832c3a520ca0e8a952c4ff05212cb631f8b2ca03b18f480e50d1804e016a7b0c3fd069e3d84255493f87c20f941b484468d5f24fc16280d30d5e2a3c544908907fa1014539887d12f11abe18490d118ee31a431e847717be18c4181869b0d5e204c94ec53721d143461628309093211ec077929f138a282c4fe907d860618f434d863120fa1aba80ec3fd101d24fe1d7893f151e291c23d82b314aa40748a083e707fa10141f58a7312f22a14243805506d249a280ec63f0f7e1f0c7e887bb20724a74333493f927e2e8c31f82b317be42343af87fb204231a249fc82301de484449f4b8b8566407249fc47b254a24fc1568b8b175643446384b8b88f618f486992a6927f0ebc5c5848710fa015423680d124d2003c1f39089127d2e2e5c58c41207631c25c5cb8b20764a9e5cf911f17b52e2e5c5911f17894a964db89c5223e)) (q (ReplayFast.packedGroup 6 0x9fc24184af07ce3db420e90bd057a15fc076898d13e62b844fe457f84fe402c1e9924888470c148f043d38afe203446a83d32516316c3f7842305664a3c5ba4abba66a20523f7c8d504fe203462d857f07a64a2c7b6841d08461fbc5cc843505662de48f09326886b0acc5c1442391aa20342bf83d3251643521e9c57f04fe120c25788d501a610d415680e5006a0f4c21b925108762aea1e9c27f01a6120c21a82ad01ca00d42bf849b08ee235462d83d308462aec0268d4f24b618c422987a51fa24acc5d74d4f91aa15fc4838909001d2aee336925b1719108e2bf880d11aa108c4ec43d398b609fc24184350afe203425783e711aa107485e8abb171a353c1e982bf1309353e15f8aca971b0afc5684abb857e2b52336c2bf158d10d621a863d21a917862948527158d0f4e2cb863d08ee4c9c1818ab90c620f4a21ac57f101a09fc24184af11aa18c421189d9086e494421d8bf723a22aea211c631101a23542bf847704fe120c25783e7084630743bb8bf7217a2b542f0929d0ff9108e21a842317ee302c1a7906f259219b2570c3ab044214a422b480781da26da2bfc2bd0c6215fc31e849b260515fe13f880d090612bc403843b086e15fc5c690fa900f18c4406857f093611dc07690d9210115fe318865904fe404c4068483095e201c21d843724a2155c24d847707ce3bd477b8777093611dc57082210a5215fc812856b07762d0411b8d4e9deb126c23b8ef718824ae457f48078c6203b477a827f101a126c23b8483095e0f9c3bb88071dee2792403c0ed1dea203424d8477217a201c77bc63d2101201e23b899504421784403877913920bd417383309deb203462d849b08ee03b4505863d0c62420262dc27f178b1bb48094b99856626ba55dcbf325722b42557c363100915fe11085290afd2036805827e8eef126c1a785270eed1fbe1598b7e850b2aec2948bc484ff09fc07682848cdb11dc24d844e8aff1fbc33643d38a52088c557428591aa303446a857f176e11dc1428b8b16f90a1646a83d3050a2edc85e865308ee23542bf827f159e20345cc92ed0d5e101c11185e10a52200c3f893230bc92e66046854105d60854550869d0db61abc12c856b1d312a86329830d0d75203640692ed0d4a1abc2b484070446178429487ee901b02342a082eb0212085495182591d390f4e46a857f176e306494483d28aff18c460643d38d3648bc409853711aa303423b90e8850b2354142827f17e2100423e8bb7181a126c1a786310eee113c29387a5182a1d7c3cb86db211a41bc5be8c070ca615fa142c8d518322fc423e8bb725121a6c91788130a6e4a5c606427f84fe0a144da88d513a60adc31f8c5a850b09fc14290bd138609fc4c789fb0c6223544e982bd093611dc17a82e708a645543d685370ef21ff4198814d0cc90a1613f88d513a62784142898f058227ec31892b8850b0a1413f89e111aa274c4fd83d3136a18fc15b8aa087a70b244e982bd07a51dde23e880c87a727844fd834f075e18c48e88a030db63bd47d08efe84ff0a1413f8055090e23541d7865907a61ddc16b887d08da49a421c8ef68eef09fc1e9923b057a01541d7877708ee126c31890d308a6118429b87fd0cca1484937893b0936114c3d687790f4a1c9c17a82e701d60cc4039932092772afc2f08bde8eef194c069827f090e24ec98f847087a748ec15e827f00aa121c1d790bd19fa1ddc23b849b0c62434c229863b08ba18fc3d287ad0a6e2e643cb87790ffa19941d591e924c62dc45d182e707da0f4c1984777927a24ec972427fa58e48ec15e827f0eee3cf431890d30c7e2e2495c8ab49e7b0af49638c33173a2bbc31f82f9019e14b433587fb0ebe3d3c5ec477784fe48ec15e92c711aa1ddc24d863108a61eb429b87790ffa19948b8907725da3cf283bcaf7257230e279ec631057a41dc95d92b91e7a0b9c59d821306611dde13f923b057a0ebc1ac88d50cb230cc577852d0eee4bb489d8bd90aaa31a41738f0f1aca0ffc11083bb0bce4a5419847778ca61dda13fd23b057a4b1c0298d0304fe434c31d863f24c649f213fcb9d04fe2d5c12492e317b109fe5ec82ed019e0be415e8f4f04ba0b7c3b0875f0eb21dcc13f81a5066141de15e8adb23a24b6457b4777857a30cc5ab8bd915de0424296821320ee1dd43bb87bb0fe2199431392a318d20ffc97852a38db61ae49388dcf0bda1a7a93ecb8923a22e8a91dc8d524764cdc606849b08ee18c422985370ffa01541d790d50cca18fc2908b7d217a2b3c2948c1524df10e436d83a305223d9c2be869ea4a71d7c999523b91aa48ec15982bf16fa340c567523b97e20ebc606835921aa126c318834f23a218fc8128c1516fa14b436d8acf05923bd283bc2f52475416e127911a99fb0da42109268850b416c1428a070c7a0af462dd0d513f51d76109898e850b0af4142875d0c7a0bf467e90d518d20af486a8c5b24f60b9c40d927d0ef242f4198822115dd33f602a8487057a0ebc64c843921aa49a449d8cfc8ebb0a146368477093618c43ae8c772546114c85e853725fe2bea3aec3af12aa255c1428055090e10e467e9268850b0af4142863d0eba4354619475d850a18f496382bd15421d74634852726622f623aec75d173a033c3b48bd88ebb2f6499885210a5a2bbc029825505924ce2142d2c7057a) (q (ReplayFast.packedGroup 6 0x84e7de854d1eae1a7a004c2bd01e22aec109893b08fa0ddc32c877715de149c00491930df64a242c882e7266231b43188c330fde2e9c10882c91d1d16468c98f751791002603b847d17ae120c92884af084a00249988b9518663132004c47d094600245e6859117952f5e62992f5179d2bbe078807715de464c5ef8c77246618f440a933525052bbe6708c4f18ae2f44241925d24a22e4a3bbc0f11576084c49d8377201630ac7ba87770a4e32cc5e482e71a062f5c5ce8aef161d2f2658e82ed04362f245ec4cb39a0647a23bbc0f117be340c3bb4c2b80ee313c5e78d0317222f5e31f908d191a400a5c5c48324a12bbe318821b0fdd2b16094803295770af455d80f120be40445624abb81e2084c82f8aef00ee2e2c55d8bce971710cc57a4aef8426095416486db1d1d2b1603b8b8b179d1dbe115876f02352af63b8873e88af0bd45624213842624ec5eb82bd01e211f41bb8077157a0bd4577845723261c1c97a8ae895df0ddc8058af715c6149c7ba8763252230ac577445788fa2bdc2938456957b2afc8c98abc97af084c82f80f100ee40445714bd3857a32ca22bcabf25ea2bea109c21308ae03c4160893b0a5a11f403b8bd30c7a0bf497a866b0ff63f443598bd72326120c5e884af0b2e10945e54bd381e201dc1608efb232633845e98c5705ce3bdc6264efb81e201dc160893b18ee4a245eb82e71dee49fa670c2f505fa01dc5e94213a0be115c160893b0a5a11f4078928900ee084c67092f518da18c417387ee99c3417c5ec8bcf0c6210cc67087ef05da2c72109d05f058208441098efb16c64bd458e4efba46a160c56cc19903b91dd631e903c88af3bec49d837701e2402c160807708ae47a45eb877704420b9c61b83310c621dd43dd8ad88eef2e8c6198c6888af03c403b893b06ee402c296865308ae1ddc5eb4f758b161a9479ed16707911dde32c82e70eed2f5e160852d08fa2f3c5ef822117b218c440687ef0ffa0bb429b8b1d0b163fc422a445781e20bc417a831d01d21b045ef85b90b1e2f5c1b183f308ad3bee36d82c1127614b41bb86591e7a3bec96c82d69e7b1b6c7de85530afa13dc34f4eff8f7615fa615c2e9179318c43f74bbf9eaa1a925c2c41b214124ee49d84831dfe3db48059193094a49445e48077177e30ac92e8b849dff24ec7b6905f2016464c2528077177e308c56b8707185611dc16092f49deb1fec24692da986718fc929908c87ab02fc064807307ce0f5249dcc3300aa03c403b82bd12764a2477a8bcf17c62f64216912b19c218f41088b1d20420bb48244ef581e24a2403b82e7157610b489580c1042201cc19887730eea1c9c7e887bb01d649ec23090209577314c623863d157648ca49dc0f100ee0af402a893b05ea0b9c77a8b8b085a44ac060821100e60cc47e287730eea2e7439387bb215d2e2e6238b9116db11dc3188b8a81cf10e4931846f16da039a77ac2bd00aa42f477a8eff085a44ac63880c09dff2b8c6278c471def18c461b4ef5890e015421c8ef512524c7c9344ce18b160f1a638c1f1262924ee03b8055179e10b45ec80c108ee18c4039893b16e247a4067930d0ff61c9c075493b8cb22f643188477085a015424390bd1dea24ec3fe853708aa0d341e583a30742144c7d74b7385fa2dca619c0f117864b1c61982bd0c6233846388c3c99c33384619863105ce0af417a8ef5187230dc56d80531a0608f405f92e117113bd612286db0b5a160421986129a9f40c42f24bc985ea0bf45e44ce180ee3092659c63118e318f482c923298bb4014233928c98b704fc8e34c37844214a43f74c3580ae08f48954c2d88723dd25eec529044217925eac36924792f0606a9278974332cc1484aad8db62ab25cbc087170f16bc7fb4b7986c60fa41c1402d805a04c25b6c46b08ce152496a4b258a4e14b45684af580a63dd2406c2bf10192bc613483c895c310cc0644ad9a58e2e748348c32955f424c1e249499f2215c24a3c4c5001d00260048b6c885f10bc25747d18fa24a4c948899091ab0fa4670480d8a5a19923f7d0490cc91dde1868d030aaa3c12383c707184e14b457247078a52149c56b462f882e12ba315c483095d165623d90ca8b23112431f80cf155d15fe318866488af179438383d887a7060c2aa427f8872185a130c3ff0eed039e16b887c80ef00241e9827f090623545da900b207e304c607863d060601dc5f780cb88fa01e6293933080ef3db420e89d1264e301201bc2bf264900261e9827f090612bc1f38c5b00120af48058079219a01dc21280cb01ce00dc067908d0ed21d7c98d8c36806f2f7401b8bc081cf2e845c38b25172d032e9538c7080ef09fc1e982bd00f2402c62d807680f309fc20e8f6d090612bc1e980092016316c1f390cd248e01e406780ed24961da44e0407997422e5c4d982fd2029002615e827f2016120c2bf8c5b07a60024928807795c2491a004c27f2016120c2bf8c5b07a612bc1f3880d0fde2b84212845700ee2bd4110800880ef11f497a8037964a2f52004c47d15ea31744a3894917ba0eac1b182f505ce0cc43b987750f2e1eec3c583d510161994817807901ce01dc2c885950c5e18ac01b800904c2032a22bc7ef185a2b6461b83ab0442115a570c0ed1402277c23e92fc901b402c6388af1186a11f497c47ef8a4e4b4a2bfcc5b07a6) (ReplayFast.packedGroup 6 0x40c468d81cb22ed40c60e090309b97372c69581bf1bed0dd67d88374a1b71b743504aab893e126455550d786221b2401b507587b20f5c22e9074a1a70b1443e50cf802213841dd90cd86fa0d42865c1d1258542c60468b9b17e2103460a50af85a633ea850c0f10a814266318906e96e7034c32582cd24d929665b98a58a12711cc872466d88e619b2842c47b258d420623a90ce870b11f41c2507987f6426283bc6cb22f141be23b90d688270054209506d8d9645f2834c53b0d1541662329078a0af0b1c858504993ae1b5c504503da07a1b3c36b8a0aa07b276436589d4a06b16141e445f98c0a17e41e5503383b20d7c0ea503183863482812c6490d25405627d8fa29fe314ec3494fa1a1e24b0c3524f958d6611749184f578cee11c277dcc1f0d96306a700c36f07bd2f2e7af81f101cd1e863d08bcb17e51e8620487a0981711cc605453f8a7e1a326bcc627260d1e7e23d879e97ab10845ea4c358b16076a619c48720a5302e31390e497372e6c4e5840f17e52f2626284d70c712e6e205840913a924ee043841b07c1220e2c586a4900718c4596479f892e420a336c497089d0ae620783f917350a060929272842f086410f876282bb11ac01940e7882a227a063c245220d00de01b800901ce19b402980c72326037456782bf0a5a0ddc32c8f75127615047c585bd021215546f240c7806e19b407380092022014c4418377008e2e145e58c35001d00de01b800901ce0ae48c98903120a301201bc00901ce464c15c8c0d0c6211243368c0b182a149c1bb8acf057e031c01b8b7d0ff61ff440180d31fa21d643a08f75176e3bec2a082eb0ca6042410b828102ba096c08c830d05550ae63cf82b9181619b40048bc9186a422447f8c0497930f9c20480c100e62f223cfc2b90cb2302c336837705921e7c0738009170a2f2c61a8c048573302c336837701ce002432c8555164a30cc16b8f750a823e2c5c28bcb202a380415c81091bc92f2e2048bca9867002461983e71af238068448acc9af30024073866d18162c947ab80bf06ee19642aa9193046e15047c581091c2a35e437d80e9061a38027abcc3307ce0024605888320c630d68448900986719b40738377155d302e0738433048a0322402cd011c1604e472040c78cda149c31f80cf08fa039c8c9800909460ae4402836106c6301c20d83dd07be07c40634c05847a2f6683180be9783149c9164af597b2204a514d05708a519b6073919300122bd43368b7d181a0acc6198bb68cdb2bd40738a29166219b40048c3517812f265bf8fc517712f0632c82d711062dde84a887c95eb28a4073919300122ddc4818af496ef28a485e80e70cda00244418af580aa2cc45e0800e910723fc4418c2d120d28a6004866d17e62fbc073919317e242245c287a187ee2fb2336d01101cf0024251866d01ce11f43d08bfd17f6120c805905f095e11246018bff07ce109431e8bf906c6165c91b8a288fdf18c413040e78cda00240738f6d00ee2faa3d0c0770cdb002423d866d206619b425280e708f600241fe8499256a12ac5bd87bf0ebe4092336c4a501ce002433688f911ee2fec3d08c030fde2b2484483f120da2fe23f7c631057e43723d0d08908120fc45ff8b9517f119b623d8499094a039c1fe8009256a19b4609863d181519b625280e700124ad41438f570cda340c566466da56a303c293847b09320ff425587c30f7623fc4808377094a20343138ffb0d4a15a49168211259d039e00480e70fdd10d62cb90851015109e3d080ea81cf039c00484270cda10d46018b7717f60acc31890dc886b126432c866d15ea0024945847b1792100c25587c30f7610d494c8c0505664052602c47b09561f0c3dd9021176910d69458c13086a408257ac05508722bd424382d701ca11b4934466d88f60024069887d055a19b46018bfb0c7a436a336c49900aa121c069887d055a11ec0048cfd0cda18f486a8c0507d6302e94c8bb48cdb304c60583eb2111109e0048bf70cda109c5ba80cf0ed22eba336c63d00122fac23d80530cda3e82213c00917d612645f784271fe23e52213c009084e19b484483e715e9109e318863d093216541f5842717d9039e00480e70fdd2bbe11b854081cf0024073804700aa23c447a800e81cf11ec0048aef17d6039c8188ff120672ddc31f82b321b62fea818c00901ce2ffc5648bfb185b11ec24b863121be00da073c65925b2039a577c009185a2bbc7f8849908f600245e4840309561efc3af9015211240968468bb4a02b42245bd4ff1a17a2fcc615908917dd2bbe61684990012196457782d71f2a21f40688659224e3cd40074aef985a126400480d31f2a21f41568009179211ec24c840309561f143f887c30f761efc3cb9089090e002456685290cd62bbc67e845d0a8230141d5823707a93e5623d8ac717e62fbc615863109563ed401b4c2d88f600247ca92d9185a2dd4159863f1f43434c5f74f958cb23e5414382d71dee498a7cac0090cb24b640738b749eaf4b645bd4efb98324a247a58bb69def119c7ca4ce18a5240ca659c403253111461a6845098db1b6c7e74c2b8812100c5f54bd98ed60b8a5ebd0b712112f2e1f88c088f3f3b9c3cf4bc98d5e2ffa5cac6db20692bbe10b92f09577108c8e28b829277002460a90110fdf01dc5fe4777869e24aa2c8c1f903a9))))) (q (q (q (ReplayFast.packedGroup 6 0xc6633389ff06321b0c80d89d10612280436289fd060e090c80d834113a10c664ff89750cce270480d89d1197e11ec162883914024acc40c87c7063227a454f9141080627f241cd01b06122742333c9751366406c4e88667153627ea333c9c105fe406c4e889a313fe423431f82b308f61d7c7f387fb102a20e481c866721fe280241cc83b10721b4436389fd255228024d1c9c1203627444f98a010d36268c5528fc09347406c4e882d313820bac4d192798dd6497e11a83429f8309747e09038a1233fcc2f686b8a037497c80b8fd792ea12947db8cbf93fe0c6403b89e893e72514371883b1072191c84849df861a2aa24c6c1ed040a1852331c6e71fad0c6693c8a01131a27fc80d89a324fe27f433189d10436497c31e86cd141e120c4ef84af08fa149c1f3841713e6165c65f85e506324bec3f6498d9f6e49ec331c83b1072198c4c689ff0dd60b4c88386a70c8a19247aa498da4fe27f493c8a01153627ec365901b08f627044d182eb12ea1a6c998900d0a52149c4c64663a4f228044e0869b24fe27f454d89fb0d96406c4d186271f423e144ba82eb06063d8c4ff847b266240343318529131b26cc4ef90bd13193d8e3758ec51bfa09b41698ee49deb03440278f628cc711ec31e86cb0a4e3ed477a8662a4ff1604352901b24fe268a941cf2b1bfa06c4736527f8b0243c43518dcb0c160f1a80dc58b20360f241e3888324fb10ac8b3501ba4f228044fe927d13fe1b142c5883b107227041e483c711061a6c8b384290c4e0e541c8841513f627cc23d859720360ab48c2527da22e1bac374927ba4be274293cd2792422274293cc97501e2402c4fd526f89ea1a323f2c7e50f991afe32386bea38315748e0526d876a0dec1a845c183461632208c5c107a21042934c4690536497291acc0918be1b3c633520f8992154277dcefb241e48d436886c5183149760188131005e11c292dc5fd1f5d494e28681350f7945ae0e891fca2b7456c8b581cb036a3462925c5c323ad470e7498df1026a38d283ac5c123ad0e6e344839b0aa9407e00a91c3007d2b9e0308f8300fa1c8c3a44ac38e7e1d2c510c11f000a066a448c7a521010f5e5108ae707ae2be40788ad3112248445804891a0ea224436186cb15fa21fc88582ad058a1d8c55b8ac315e7190c06782eb15bf1a6c449c25d203d22464488adf253e224a56fc2c511272adc81c8ac2912341d4579881510323f9c3e3920d24962adc067864311220ab4147825d1585224657984971126224443f8afd1ffe2ddc56f524b81a60b1443e887f15be102457e5075860a2adc162929e95db3f443cb859720ea03a47ca43d789062b9c805903f09622a6c58084af15fa1b0c56983e7084a2bb4510859705fa0f5a573c99315ce492c5694ae795362be40778a2087af494c57383d70f3a205c358869b15850f5e1d583d711aa01d456f8f6d1325494e5078adf06c62b0c34d86b1102e1e741ec80752326264a925c0ed144149262fe8554a48f27344b880f113d538a609c814b1c5148f62409065088d48ee67b837d1e2948de1b583a48903121424084468efb006c397877d01ee15ac1a84efb9df648dc36686d718f148de63a86cf18f548d69078c1d0d8e3052907c6c90da61b5463b4efb9df6305a21ac3ed086947ee1dd91a6a3d300c409885150749471624c90c8a36746cc02151c3a3f603da864c47b219145f61af81d91f153ed623d85271ffe3ed4331517781ca0094007494781fe251c1774eb1a2ee3ac42e38eaea2ef173c2e48f3ea297033c17f80eaa063007c008808f007d3b8e27280f91d9b0d443be87389d6f16441af81f903b1372e8188dca9bd704f48e14ddb9bd6376c76182771d6d37ae6f58dfb04da3b8a6f5c26b1bd52a96361913b05a612248a584d509a646147fd86c305a60d0c8b88637091245f48a584d509a6461412385650af2132431a8aa520263dec6ec85cb0b8a003c027920f088e3b328a5d1710c6e18d455286c30912404c8a591e901ad452e36182d3067e0c2c08286c305a60cfc1a190132296238411a8307047622b4465888b05d609741588eb2a2972a9416986c3068609048a551718d861a828a5c6cb10f203bc4244aa58d861a847c2917d0c6e1b0c16983432026471426484d509a615ec2bc856522960d6c9079177206e2d7c6278c3918d22f7c5528ba2a2970b4c1a18489230a453c19f901300b245c4183914aa30b4254072517180aa0c1c8b8517785a60d0c19f81e10c6e404c90790af206e11ac77b92c3230a3fec007843f1862013469f9177246303bc4d3520f847615428e2c6c3091247148f4c649215e133c8f0c4cd001e03448735171a2e245da8a5d14b16bd45de52a9177146945c607789c522e2269a8e8c843129e03bc43951c58d86404c8e88fb9129a0b4c1a18871048247128e8c82310e547160778840a2fb1b0c351514b97be2bdc5d18109229545e6175825d0212374a8bbd177143d45c68b88a1f01de26428b8d17701de45c44db5177948e45c608482eb0562377a89dc2d31dd13a8e2aa8cdd04b23a8a83ac7971fa241d229fc6490c8a13747dc853e8b5716ac9075127890212d2883c4890d1d43ee0a691a2a1d3017403550e58046047a6f2cdc11bca05046ce5031a06243940dc81bb1acd43968188d51038a45da818c1c7039206f46a54dcb9b96) (ReplayFast.packedGroup 6 0x19a429286d70dc628d407885248dc716b4292909f259d14962928b6114662c7445888ad0cb62c3c17f80cf1e9e1d843ac92110a821b4c3ee8d7916bd19a690885408cb71b0c5504525916222b484f908f0a4916c600a90cc8a4b191c07a86c3220d148e717814d1c3d129e4f98cb6889714dc849415f8c8e1b8a07ac0f505a61504361815f06ca402c2258489059a427c32385b50b62148c345869f09ea129c7ed826520cd129e26b84a68a4718dc31a8fb9094f035c45a444b91661b5c45643658c8e498a0afc6c302be3fe407a415f82be15041b286cf01e228e21b2c15f0a8203d41568b63059a2c3c172ca3305be2c72129c0dd1ece0e920afc2d301eb094c3b18fd9202e03d40af8b61161e22bc45585250a46197432d84a716c62c7434d83011466033c12e90c11f8a1d847f3876b0896205417286b50abe1f4c7c1415f8cd2057c4d4827f81de28da0afc6691642057c7ec9017094e4b54852825701ea148436190a3169a12645b4849d04a61d8c156915904fe2cfc23c83010d3602343218a37019e2d6c14784490ec21d9c7f3876b0f621ca4392881505ca0eac8a5836515ce1ad2334c6c7094e03d412987630a5a2d0480b90a502be14847ec86c3048609fc4d580ef25a509fe89c827f0afa10e48a2848700aa0a447c991e90de5129e908815f9fb2094c16b40f59fb2094c07a82d6823303bc4d440f5a02e484485286c304860d041788243202e48447ec92d504a60ab407a8b6116d228dc59091590c86033c34d828f0ec21d9c7f3876b0e522054172914b0d6a065403984a901de129c2c789a904164044813803116962cfc7fb8b5b069e2d4c224924081eb094c7ec82f1202e484496a83110ec60ab431f92d3019e19a45b18b1d0d363d3c12e8fc50ec21d947f380730ed61d0440a82e50d6a06542c78f8304161d2408c872b01ea027404b815e8cd318fc363847b164642343af87fb0cd218c45ae52d5a5aa2c3a7ecc2c51fb14b4e51c86c714653f667ec85410da61b543619013259242e45af4fd98d860b142a0901325a5094e80b825295bf0bcc7ec42df8c86033c17c82e715bd094e16f82530a824b6c55492e116c21b4c7ef8b5ea5c34b6c16f8aa904a61504967c6d5259d4b6e129854105aa4b22129c2df0d860b444bf90a504a60d0296acb130d8e2c52852d0a516d22d843658b64a14b4b5436890a4a5ab2d7c3638b66a0834b541f89040a5ab2cec1f58b3485bf0b54361901725aa0b3c2a092c90da61b541868b5f116222b45878a33163a08fc2d6926305ce3f147f982df00e6183c0ca817104154b5696982cf0a814b4e5b092cf81e228da964d2c916d21b545b152c98d921b3c5b052c7803e0df401f91130a6932761db8c9c9eef008c7bb92bb80f61c8c39e52b98aca17b42c651af828e142c1be801509d63b8c07c856b235d46c609d850b004646c239dc16d1ff915b639d856ca54f07bc35c4fad8bfa3eb28d6c50b23594a8e00883b7219944ae1db89daa213014c5cf49f195020c4407880ed18a627c482f8fbb18ad41ee242907a9657121432582cb16553eee3698036948f291c8404f758dde442a669c6d300ed2ea63258489206e334c3474b9f89122e7a1eac36307560f525d1c25100a602fa5cfc2d501c92e4e3238fba96ff0be417f8bb89623127470791090f09291e3d2879711a91b8e18586e2919f423c84f4807948e201c5d188cf1ee9201e52388cf16fe3edc5d490130d86002440349b7890a414a467c8cf136e291c54d80ef1745234672583371cd9233e5cf8a471726233c4688ffb22562ea45888077202e2e8a895c2d3091246125cfc8cf11a2291c5cf82d309122eae7fd9184973f464c5d18b1181e203bc4db8b1116fe12945d48b930d5e1b1c9088baa9623233c468800f148e3fec8c98b9f174644ac55783e7162212245d492a301c2422436186c7067e0c2c5d552a396fe1b5401b4b11919e23447fd91931746291c8c28b1117520b4c7bac0f116fd2c4646788d11ff6003c8c282ad22562abc1f3919317462e7c31890dd21122eac36186d51eea1a8c715857916fe2c447d181a112fe0ccc879512b81a210b4243931f1dea44ac1e383a708e2439c0c186771f5d0a86082810105414a7e36286c715ed433627290cca53b028c0334a218a1a157c5105297864e3e347bb84bb0f990e3e232846d21ce06141c78550a52b060c2a85293a52636840a38804a527041c0a98804a35b047c8d685309a4b00546925291857a18f4364863126054a3e87981d50a814a2e91589108eff14a43bf527f8de20cfa7cfcf9f033549ee06982a921a2039287fca5504ba291a861c0771835406e4b6807713993ed607688769eff3dfc0374c85812e02446424c2986fa46aa3f3c0d10fcd1c1e38383d718aa14ac6144e078262036c7d84dab877646aa688c1b71b5532fe06d80be992332440518d10940318f481046ed8dda430a4ffca9b0a8127f64fe8f491e2e16fc78c49fd9e363c8c2e98f2693f73b946fe81371c7d27ce0a781431b3d27a671b81371be5274613e8dd0938309cc6ed426f938209bc13d8dd29383377c13a8eb2936705e47cb49a389da07248d149758d9618f47da483b858e192c15246679dde3c2c13b82ef1c0d0c6680d89d106321bac18c901b13a2199c41cc0d30c960b1c88383071f0a0a92371c6e30d75)) (q (ReplayFast.packedGroup 6 0x2412152c0cd1f6e0d1415283bf920a20c41dec0ef10b90dd602c854b24510a967db8375119a0c1c1524375819a00341de8375054b0b4c26b80d30c960a921dec00d060e0dd641480ef249903367db8345106e245426984d709b61334262890512021124239849706ea23d490e8055166232641f3922911f224242a583ab01ae2214836920d251624443df87c3019a034c55486d90ebe1e5c58888c305e2117445c4375920a0fc4480849709a6135c26d84cd098a0dd436180d717ae23e449983ab077e1e3c3d283bd0cda15a415143bf920211243cb88d50b1e427c488869b15550dd61f88901092e45fc3df8375207623e21bac4d309ae2f5c4138f7b0b164b0c2a081a110ba2bb4945891101a62aa484f86d9118607bc12e8dbf1cb10d167db88fd10ce20dc1ba834512ae0d2c2448de9119a135c13384d309b61334262836515521b6484f894f03de035c157825d1d7239fc16a822111190d161d5881d05ea127c1a284d309ae136c26684c50d3603b441f893d0892126c40487b3092a1e243cc88130f1e1e943b6893901ae0ca44a782e105c6326448d8363069e0fa423a88d5089e0ef41df83810c3606dc37e4939a072485c466437590ce23f44958375129e42dc491c0ed107d0dd643388fd09a6135c26d84cd098a035c90b8267119a0dd491582af04ba03b455486d9213e20fc75c820503de32fa1bac8cd09ae136c26284d3099a035c17a837512ad0ad615a8221066123f64338fb710dd219e41b80f111fa21ac49c887310ce248c7e9920c927321ac47e848909ae0d2c00683f7241a1efc7e8893510f637a436c8267249a0b9c7ee493585ee1ac2491c00d06ca21ec81c9217249923f636786d710f60d944394867906e0f9c1f883f91246247490e88428d631a6c2cb86b087870d241e14837971623f44338d79126a404c36180ed106e00247db89389af32e2c47e80f110cd33560bf81149717208c433491585a617fa2cfc3e7243a24522b7c55b09da15bc7c491a88b3b167425d859e96f30bd45f34b5395fe1b4457d4b4d8d5617141908c1c96971dc43a54b158c96194c37d4b0981620dfc02149ff8aba43d24a5ce871d2a09ac7bd8e7a9173097445bc2b1051d22ce0e989b2914b41e4817482583321a2a3e8cccf0f0f027464945579bba09dc75c4463a3fa27ea1eac36308920d3c3d784630f0e1e741ea44d5994204fc6cf44358212374220ec473101d0dd634d82e71f810be62dc909e853f0dd47db829f094a03d417c8a25162600dc378910300ee2c2217cc37520be3edc20e829f01ea10d426a8b651536402c24191930a822da42578b4b05f210948bd8b5289ab03d454d8036886b27fc7db8a370c7e417c51a841d01ea0adc80187fb1fa21e5c82f8a351f6e28dc20e900b090628e42578493084a28ba1bac41d06ee3edc14f80f51536402c2418541207e12bc21a80ed146e289451c837508fa0adc17d87750d36289a21ac3e7094a03d44d48967132e26ac86c89a7056e400c21a87fb082e2bb44d042f985f20bf458a429f853e204426a8a9b0a82204407a8a39001203b44d544d59f6e2da2249c36307e6165c249918e853f03d454d84830a823edc20e903f053e28dc51a82bd0c7a400c3fd8fd12466289a14fc483207e3edc54d854105fa0a7c412841d06ee337431590130aae1d8c2a080d30906039426a8047004e3e2c12c87d11c4e3724451c1371d11209620e837719ba18ac809855707ce034c24180f501ba3e2c451803723260d6441248a38ec6150412c87d11c263a8a412cb5b16960d3c3fa8f3106c20a6614c847089ab10741bb8cdd01a6120c07a80e5006a016c01b919316ca2d6c8718b4a853f120c06982c901ca01340918b8b207e10747db862b094a03d43278b4d0caa0a7c7d084d5082e209400788b900ee2292412c0f511451356354808b104a003c26a88b6904b134c2dd88a889ab0ddc35484d51dce22cc45388250b76252a451c8b700ee228a454c8a91bb12d3606982c90fd60392591c6310c7e0acc83748bd858a227237cc4830df212c245ac38510291b8e7e887970b2e0fec7ca443581ea267c03b89a8883b2a6c37188b520163db42a08a0f094a3edc45e80ed145a289c2528a0f0a823edc45e8fb7146e150451c8483095e0f9c20e80f50c7a48cc17b8815102e3f9c3f88a2f0b2e10d43bf845f0ec642f48608a24917b267c4d48cd312cd22d637188bd201622d245ec4ad1f6e2d9245ac5410dc612b407a8b1f16b22d9c455d233102a1eec448c2bd14011b8e4ff8a2b06223edc59f80f5001203b44ce43d596f200d41ea452587561ecc4484375946a28dc2938a2a81eb405c07a42e5820203fc0c5426384c60dd2022c475069e0fa41b1804484ff42a44cf83fd133903d613f848905ca149407a86e3154a150436788bd11762eaa371c27f05ca149455285410d9e03cc4d5427f8a4a4b242a082e5214a03d413f887f0dc509fe17288ab0d8e09fa455c2e50a4a03bc51c47b1873a111a172c2e50a4a1ec417280f50d863ba2172c54111562c3c2928b63055e0b92455c525116222b407a86c311561504964864b220e034c7c288af854e04b400748ab81ea1b0c66a47d39f0a0a9a3d8caa521491d9e06880e48ecb192429c86928eb31d7c7a8474188961d82395c05d25391b8e4d586c713510a967bd82a48a4b) (q (ReplayFast.packedGroup 6 0x253a227c3450dca113c1c18345018e2cc423d86d500aa167c9148521057a11743e187bb0cca19ac318863f119111768a0866c889f0d1406380cd089e1b921eac0c7068a11742568c9907a91176063834519321b92227c48724a23cd21ecc52111bd0ef62438de8870703341a2844f019a0d140638f6d1f6a211a1bac4d309ae136c26684c501ae0f644ad40c786ea031c1a28383077a1b4c1ecc6d5129d0ef61ba80c7077a0d141c183d9123a253c4a092b512590f661ba80c7077a459421e8345070642140668ca307b211742c7845f0692149c79b86f50dda44fc1a787c30f764c5425e88c88ddb00348c8920d262a1f0c46387bb097b18fc15b84bc88bb03343769165087a421465188370692003422e85271e6e3cec35b8f3305e61bd437e9191118e48343e287f11a062f7444446fda27e426c46a46f58eee24f222ec0cd0dda459421e8ca3106e246c48b8913241a125c3df87c50f2e1fc4707910f17ba4cb422e8073110e228411986f51d563cec86486b7062e3cca37ac91b122e48343e287f1265a22845ee888704661bd42ea8ead0d6e3a841798d0311891bd637a85e28ddb459421e8ca3106e3cfc65d85270a52245c4898887241a1efc3e287970fe21bb4996910f114201cc1198eaf0deb089406288328ddb3cfc26984c50b7e3ac47a082330b190f668b2843d106e0d2426984cd0b761bec7a18f390b2e24821dec34506ea49d41a2837507060f6448d86d507790f661ba834507060f6424b8345018e0dd41c183d90daa03c44398527104e15a42c5922d043621421ecc375019a031c651834509a6135c26d84cd098a32ec4a780d710de00248b18837001a20fc045844500ea364a1c1c0cd089d0dd680584a5018e0d14066837510e6256c4af86c900ee24b48c980ed10850dd68058345019a20dc1ba891f12c621dc1b183f30d9a24d42cb88170f3a0f643ff80751262464c423437589a6031c266900b0b7603346518345106e1b4c1c1886110f60fcc29392330b2e490c40a88171e7621943c5879d0fe210c41ba881e87070d1480583831f7620dc29383f306c61b4c24f848301da212c7eb92330c7a112445a4383894a334c489919301da20ca063cbc5068a03340638383123e117e48d83bd90c203bc004883287070e0c22f80c7068a033437683bd256a002443546ed87061b941a2445f87060d1422f90b501e620d2372c0f101e6207a356ce6d1d3e06ac795445fa16e117a336d20d124d117e078886487070e0c49590b7068a0f56336883e870703344a98837018e0d141a483af07d20f5441f843f08be1b941c1837d0d5a026411f8ea88d5b0d24006808b1b210e0e41b80cd12a620fc1f483ab06c60e0c965886e870711f43cd878b0d5a0e0a372c93d093618c402246ad869e24f222fc83f12a61334262800d0aa6223402d852d007234021eac953001221ba063c345019a113c41b80cd068a117c06386d50d9220fc48d886f12ae11f496c9263119a18ec06790b71256095424f800d07aa499222fc45f0daa19b6076886e818f0d140668837099a13140068553018e023402d808b08be1b5448d888d10de14b401c8075192d117e4a980ef10ed031e1a280cd018e113e4a983bd81e221da063c0cd098a13342a986c3068a134c00686d50d9220fc44689570b5a031c12292d90b06451482a813103421bcc05c820a868b0d1441880cd121a217422780ef120a402c1de845e889f21741a28831202e113a1a2c345120a402c066890d068a2414488885d006e1b0c362900912110d16066890d068a486c3364345819a0d1441b890d0d5a242425286e48d5b243426684c51e6a23d42a988850a5a0d2426984c5216e23e49768541034203f448089331c121e440d78e70868b0334486883706920d1441886ad120a1bb487b88f50cda486c85b88f90dea1e9484089008deb42dc47c866d0d860d2487b88f506c61d7c3cb8e0f0b1e4c4c461908d10b91bb6066834510621ab4484890d0dcb484c33646ad921a404c361866d806e21721a2c34508be402c1a280cd08be20dc4808909121a484c48283fb241a1efc3938d031186217403a914a88bf20dc48483fb019a2434488869b0d8a165c8c788190f8e117c482920d1201117e4848837019a243448886c50b2e1a6c8c788150f16205c3ce87f106ea23d440c872907f619b422f885d060601d4075466d9016283c47c437587f611f4293836311490d16066890d106e0d141ba885d202e0ef625280770dda23e21bac90d122218f4482847b24360fe4488837511f2126494c885c86eb24441ba8f4d09a606841fc88f5077a125c48043bd8d36203c8bf82f106021efc4618fd1047e048c82286ac86eb0d2481a4345877a24143729012854b11cc7b04247a442456a066c34505a6033437a8ee8819b134c26683451f6e0334152866d0dfa25142dd82d309ae0a1c13384c504ba0f0c12383748787376c3c489d104dd0dd6006808b09ae13147d182ef02ce0dd4105844503a20f0c8b291d112963b442e18ece8f13376c13c826e8dfb0b4c26b828704ce131433c8343154a091c2abc25d0aae3d8a336c3450cda11bc37590ae8cdb0d1424482d301ca134c6ca84cd054a12542dd84d7050e099c26286eb068608d411d921f1152208c26b828704ce45e442644958dea44ea1a2c0cd1f6e0d141df444f81de) (ReplayFast.packedGroup 6 0x373a729c34b07ba031a728c17b06853556952839e9a87097475c4b4f9abe35340dc8d22968707f40624475893611d259bd041169e2d0c1fe8b36970f0d2c5c380c691fb1c1408e48db91b635540dc81bf1a61236e6b68dfd03763a7a24fc5af018e481a0e0c49f261506ae46d81ab038206a447e41c18356399c0df8d42835707040e181ab1a75390631891549c5f1e6c153453f89121d947dc853f220d20ee2448ff501a63e1441d4e2781a6048c32748d59fca1a3a226c8d50899389623d84aa9a3747f4878868c9a232c6c1818a30889b113468d81c91a21346e68d81b11a692ba62028ae89c3f14e47dc4e1382ce3e5a3ffc3ab0ffd383e89181a09c1708d419d4de989f6153a066c0cd0961179e20785e69bcb187c3604ddda0c211026edc34507ad37663688b6c965b11ec5964abf957e26442018988957f103c2028ae49307260c0778abe9ba33b5c6f78dd104f63e147844dd19dae37bc1368eba8f5b1eb457e8af90d9625fc58047ad92fe0d123b6c4bf099244ba35ac76d0f59109e1ee83df0b1e01cc21386b49b93099c34a8623220d2b8612b8ae09b73105c259444d91aa11323bfc1c90efd36d66da8db91b6606dc6914db9839206c469e4db59ade380c0d78e6e9b4f16fc8eb4da389d600641a8493392661c2a6d0c4e702a63d126cec021027200fa6ccc4bf23ed36560a38d789b27017c09c81af1185364661c834f18d1189631a86249af300449844d5189f605e42a84d2b818e2a742dd4d2583ea02fa685cf7b04dd34067858d011d89341608081030411340616e8e6c997f2dcc4654bd797ae32da095c12b05512bbe0ca81af15de4a3a65dc5291e49328e06990d29933023c65b4c9783aa43cc07a4c59804646b261bcab504ba2afa5ebcbd71c7130b6762826d1bf93096280913097bb333c0a38e9697af054c6cf4bc1814a01c25c5c093045525264a48070822f045c1154b538e3202a403845718b86156c1dd8570966305048da474382824cbc8da465f8a12138c0ab865f0e850476286811c9623157c8df85c90a121d2c3b88598960b1c6494e4af3a39e1d22555c55f03361d2438c8f8094531e0c38d807093e30c9c62d474598b604fc3a249d182fa0452020c70f00812706273813b0a1614ca4b1c5cf0455256e01f894b800a019a4a2c4f50bf6154249cc1ef0d7522361be888c926b007c04c803e8237008c08d49338e2a01a2495c50d23762af42cd4921800600ea48fc3d1123746ec39e872300f924561bd83b7131215244ed48fd834e359a475c02118b604fc39e870f0075236e46d88eb1a6a06d46a548eb839606dc72548db9aa2394c0d98e9891ab23540dd81c3035236e246ac8d51a5606946a148d5835606f468c43c38786300a464c40b081e309a23ac4751d79231e24380591f8d2316462840708062782462c9db081e30921e1c9f118b109be1e1826f1bb50f0e4e083c29187157c8e38fa7033522e600880a7007d22d636e84b29153042457b48a58bee4442451c46f24d1228636d9090911b0054771477d89e61df2443c2ff15e522163688c2c904f1b4c413478f80361e3a433c01123a9011624d804485bf0abc16f4281809a0a02426c3111f75212e275926c908706ec87d42a589320a9241fc1ab238120de01a8d249067369c0634831a14e031a2c8c0b70b2120a623b8a28904f0b0461b481d8db64ab2405c6d11781200e68283588fff126c83547d788ee200a211c2fd08451e6e18391de8f33192428a8cfa8f230b1419d478f89e62c1407b478989da3d123bfc77f21f2268a3bfc0170772025403547778962111237ec6fd0eee371c0a08e0a8eef04ec09a8eaa8dfb3904712814d1b41148e29186fd1bca04f40a28dc88a471ddc291814902a2389a3bbcd9d1b32055c6d146fd826a04ec45146f587d627da376c4ed23511b8e1a28afc8cdb3d1425b90e48cd701ec38e87128b3f1d3c11444bd8db61af2227c0771255033623386b8818f113c41184bd0d86113c0668037018e236c22780ed105912f606384bd2026238a25ec0c7097a236c078844e897b208c22744af8f362054249444f818e2162066c0cd089e031c47140cd9f6e0332256c7bf2419117e27287d688bb12141d2444f819a113c063882d01de2162227c0c7089e245446d444f81e221621c1c0f11219033647580c7819a0e0c0638876877b43cc99540c79046031a1c1c0c71046031c41b83bd0df221bc1c1887b08ba1bbc227445d87f20fac40f90b710c9113e43586f910de125c23b869b0c7a1b1c40782f1255d0fd626b84c50c72425a1ecce631ca206e46da43d582fa0bba1dec0c71536031c41b886f10e60f5442683f70da211ec1a5800d10d648343e187c50f761e2c3f88ce1249a0b142ff881f0efe0fd42cb8861077a21ea1eac83710de21cc1fb86d108f6031c066800d059e21ac2ff920d103e022c3e187bb0f160f544308ca3088a149c81780971b250f56435800d217a200c9264383a422031a1a2d29f16a5031e0668345018e0e0c1ea844f08ba21bc1a2845f019a031c1c183d5089e117441b847f20c212bc36183e7095a21cc43d822505ee165c37187ed0efe17941ec884c895b4c74063445f819a0d14063838307aa113c22e845f10dd1176076845c88bf342c40f445d88ba334c22f8d0b141e20d222fc83f166224aa22ec8431a16)))) (q (q (ReplayFast.packedGroup 6 0x30dc55d4cbb843600b41218e9f12ee30de0548d6c98673144635834f18752aee5028a9f80ee27aa457c30f15763c2a413d0c317fd1dd63ab81ef25b915ae8af8dfc88b706bc6b6426183d638fa10dd01304c2116c10d856b25123c2c18780d316e6485c3258b8f059a18d47bd88ae8ad7086c2448a6314a62a4c17b8f0b061e034c3258b8f206e1dd431b90e7153e3d6210dcc33251218847858c79182e314463a8be112a2254c7a3882716c215ac10d8c6b1e563a7c0e0823d03de07b46308af9250a4c14792852b187530ce531886f10da294c5478a9315220bdc919881b0ef230cc4138a33043648fc74f82c1047a2872619ca8f12ee0894553c2bd0661209e11b8bd88eeb29ec5478977080e3c7c2238c330885098680582610912427c32386a30d42460431a8aa70eae1a544708fdd1195098622d86a30d4213f4130910121164c4c1338ec5197618848a6426184c21a8c35084fd0c423d1c4a88953046e3fec3ee8a9d040a02fa310c077006e3e22130c6a30af61a8427e862714c621bc4368a8f14f62a443ee90190d760bc44138a1d04c2294c43686a30d4213f452287570c423f72130d0bd150e0984538445b88b60b4c54d8f950d1e0cfc1a1823b03ce37249388ec513f630da22dc45b24222a6c3ba807718a62f3c34d8303201a3c2c1838b908eeb31e45f083031e160c1c6e68ba488b7484454d845b05a63e5419f83430476079c50e927113f5116e54d8a7b151e2a4422d8a330ad63cac8808d990eea0d0c1628cbb94a629141338fdc8eeb2a4411d925b1976287222dca9b1526294c34d823506820d0c1788307055a0b3c5228a1d0ed214a422d87749f2b0b4c92f4f8993d603b45fe4f819e563dde5938f149edf0bdc4b54f6182da38fa5bccf6f1ec22de460e4f6f94ca2a5c17b8a549ec30bf41818bb89e9f07ac4fd4f4d80ee31d27a1c1f91e151ac627091ac83831a6c0e088130d612c4e81c8b13256628927a0cd591bbe06bc72d4ec19ab2377c0e48ede9d7f04fc6d44ba98f322ea22cbcdf704da3afa257cbf3069e2ffa1c2cdf91ad206bc734424d8dde093214ec63d0b2e0e141b1829c870b18f42508527095e0d8c1c2465599aa33da19ac335066e3a02095c6550255170e34e8ec10b863afa79fc55f1e77008479cc50d023e2af42cc47ed964e07723cbc5f50185124e1f9852709250ad63698ce11ede0ad2249c5970bca1fb43cb8fd109253cd6286859a9b9b1a6c79a47eb81ba1faa5ccc2bd1731369e3258dcc9b4713846d3477f80ba1dfa452c0bb1149033636e80cc9b43004c6d0484b8776368a312c6450c49210e00a884a8b4f139c42145a3a13e168c2d385ab018e3ee2449c2ff1125094e07082529e6b0c047e047eb81be1faa799c0611eed3cc627391b094f300d4949400986220022450c6cf17d120c6450860310610a9e1a58a788253035409482a697b33fec5ec4f09861e29647854ee98d56357a773d0670ead3b8e1ef80c68a7314e430a4ed1818e418a767c34f1e293a761968ed688bf14241a3845e9cfb14d472ad113008538be78b8df3027638da2a2c545090a1fca6b9c0d1008e0392639c4f50e75313629583868feb0d8c1f487f498973c2c18b8ee4972739fc74f47dd8d7215ec80c4759859a031c24486e10d0209945c94263871a098a3abc5b9018e3f6a22cc25d0fba0a0c3ab845b08b21d62553c30d154d3126242868a988f04d46f94c23890e015467e4bfb927e110a5e6c31901de2942213c69b0606109a41dc50f0d251a3e06982c509123d6432586eb215e1a3c7c28e2f10752e3e166864b220d2d167d98fcc953f015473e4927858a2a7a492c927124a1b1c6084a7987ca031a493c6cf124b304c36a8c7280f32fec53c8e55188e12445a28b8f179a35cc6268e55188e249c492802d1946312461186cb08f23fec7ac807918952d1672a8c470922033c5e68d73189a0c0c34d8e55188e00b462486cb0ed23f0462582eb05a61bac9118b44892303bc18c429d89220a7272aca9b17f535ce9088bfb97f635cc53c4dcd81a60b3493b4d739ae603c46234d739f6e312c6b98c4d01da0c640788c47261e21346244d7386221b2401b80ed0631123e2478d731bea072c6944d73838e07246b2448f9ae638440e28f20853b123c83f429b853a0a6c13146b186061ac26e3d0511941354e09d8e2c9a5f33dc6fe81531e49336e7dc86a6931b0f5c4c68ad3159e1b1c56a498d8daa1b2457d487f977a2edc3638bba805b095c767802d0bf6032406e887e805b1bbc43f82cf058a3b3c2c19145005a263407a82650f552636767858310fe0b3c12b91450aee068487943bd877a26340dc81bb1ad526366a98e9c877b37ec6e681bf1a5d00b6767887f0afa0b4c66d802d0dde3b3c2f583bc87b30f646e381ad1ca90ef612b8341131a0312016cecf0b0615dc0d086ef04ae185443f82c51d9e160c1679145077a00b40988047017d0ef610580b90779371e6e38df29d9f1bbc3514dbf9b7e451a75ed2c321e21a9a75dc1410e0a46d275cc0210a164452758c4e30cba3162751c015258d325664a822e9d43330c7348e8998b63872743cc871ad2316c6994e6f82ce39ba73fce7f1cda06fc6a34e7f8352069c6b64e6f8a2a00b272cc7230ea5371e1ec81a71b8d395673181a51d29386e72a8e1b26223a7a70dce1b034e) (ReplayFast.packedGroup 6 0xa8c2de8d6d1e560eec27580291d3e070c00c81dd0eba15d604680710aea1c6a3aecf2b07763a7c0e180a9133d0a8e2eb8f1f1ada3cac1dd84eb00523a7c0e18019043e086c2528447011a02e40388d8f0e2e01742b991ab0f9211e424b920d0f8214dc151845284ff143c13f45d79ada3cac1dd84eb00523a7c0e18019043e086c25280ad0bae118c0388f2d0e2e15cc42583791e4a143c3ae8cd51ada3a7c79581c303ba16bc59b475d9692077413fc17f209d087e160827f1e3e33dc0148e9f1ada1d74795821f0b7a261e2fd85eb1e4a17dc796421f9ada00a474f8cf704fe1d747958f1f043e0044052821b094a10f41e6898722e639b473f805f00ce1c4c7c6871d237e3cb41ed8d8f003e01f24c3cd6d19ee004474f8dfd11b6052c2798f450e661c6467280871b1d1e6e6b680111d3e02946fe88db029613cc8a180708ebb3c7c00880a5043612940e184eb077601c438b87130e3615cc38e86ff0b6215c47928f2d0be210f41e683db1b1e007c02e807c84ff087c01492c0843f00a474f8d6d19ee029410d84a5043e09fc78f84470bf617ac2de8f251e5a05642fb8f151f3a37f446d835586aa169a2fbc159014a4694736801106fa13948de8eb90fb638fc387903103ea363a13fce9f1ada029413f8f768adb3ecc20192a084ff0dec895421f9ada33dc0148e9f014a086c79581c31f6a16f410f8f1f04fe3c547ce8dfd02961bb41aac72f0e9e08aa13fc21b19ee3ed40e18011014a0d341dd84eb13b601c491d871b1e4a1bfc2f885711e59087e6b68e9f1e56070c05283b904fe276c0ee837b0eb900a66b683550ada17f4301873b1e4a3c7c5938f151292023410f8d6d06aa15b43018f1f1c8217f4792873b0bda086c00c894906f2139404a83f906a2363c610878303c600a438d8e6d1bfa06bc037456d86aa16f410f8d6d04361294795856d1e3e02f430485f7087e3c94796855b005237f43cd82c0805305dc02d8029004a0f923cdcd6d23f60544306c0dd1dc915b679583e71c8215b4046824f016e363c02e879b1e4a18340f58e3f12923c547ce8dfd02761dfa4a4c37912911e6e2f9917523fa3cb478a8dfd003213ac0e484628adb3904795856d1e4a02ac4ed8379058115b672085f322ea3cb478a801909d602ac23181a3039247f46fe446380e23e4483a4355843e35b410d84a507fa3c7c6188e4106aa23247958fb30e7602dc6138dfd164e3c5427991ab06f23c940c284f5198e0e3c1f143fd817a111a1aac21f1ada0d5479285d3193a0b021aac21b077223247d980b71b1e01740c291751e2a0064275806923561c5c204857315ca29f41aa80f101d212bc785824b06661e6c231421f9ada087c1fe8f2b048a15b24a4c3b709ca46aa2b6ccf70c063c7c05385fd1e4a0dfc4ed83b71e2a3e74697823f130d0ff62de8cf707fa3c7c30485f70ada3cb22b7c4e1077630a22b6cf2519ee15b478a8f9d1bfa34bc0e4856e8adb156c27083bb0ada433a1fec0a707720ff44ed824f04aa2cd456b81c9036e37f473681df1c7e051c4d98f2487fb0ee405385bd00220dfc1bd8f251e2a17cc7ce8f2d1bfa156c0e484ed1291087e67b8d6d0436129410f83fd1e4a278c78f8447017602346c7801f1eee309c67b837d15b9309e0e98ebc95bb33dc6b68dfd1f02407c0d181af25be39b24f1cd6d043e1cec1fe8f2519ee39041bf80a70022309c03485c70e2e3cb4398857325463c547ce84ff1bfa422c0d18da08e77017c02e8dc91cd90ff667b80110436129427a91f50e7639b471f805f00420ff478f8447087a02ec04683cd1b1e01f438f87150e56068c0d78d991aa237f21fec4f523ea39b467b821b014e380420183fd076e278c78a8f9d1bfa3e040d78add04922cf2700ccf7014e13d439d8e3f004247d4736805f002201a438b870d1eee33dc1bd803c843f33dc6b6821b1e563ed4046821f1e3e02ec6c78e011f760eec1604fbb9e4a017467b801100d21c5c2b9870d0b623c547ce8d2f10cd380610d8cf71f6a02ec6c784a5087a0f3470083bb25a23c52700c05d19ee007c046801100d21c4c38e807c843f3cac1dc821f1e4a174c1bf8c26843f086c61883e71e56087c0e481b71bfa39b46a881e31c01087e1dc821b1f6a023400880710e2e1cc42b988431e2a3e7427c8dfd0e7613b410f91a29f6b12942238f1f014e0ee47d9c9ed0812276a7d3c0911b1d3e561dc83bb1e3e3e261ca8f149b273cb46c98e3e9f0333dc6fe8d2f027213d439d8e3e9e1319dc92e4ecf83fa363a08dc28b02353a3e28a904e8ebb3e7478a4217842e1d744d24e4187720edc7c04dc983c6363a65dcbfd181a0d3c5f84c37a33638fa619c4e5237930b66c780911ad92aee0d182588c3b187461783ff1885266e1ff89ea915f2ff420389d2843f04e471f421b84362aec10f462198a601dc63c421fa026087c31088af0c962e3c166899b1f0a06646168ee4915f3c244578a628c430d9410fc21f0c423d1c122911b18660b061ac8f14843f32ec5318a931522294c78482f72466206c3bc82c11d3e3a3c61b8a6312ee087c1648a1c8583084411f83310582287265dccbb0c4225444a992a8997721bc43692a8986f29ec5438c3714e20d647674c3781a62a1c23b8a7b217a21f450e82ad20b628cc0848e409577086c89d9013043632ec1218e9f005a)) (q (ReplayFast.packedGroup 6 0xe36008872b262e24d21c5cdfd1ada33dc00884ff06ee0ecc1c580a71e3e0e341c984e71e490ece6fe8cf7034606bc95c8e6d1e5a159c0f191f51f5a363c2de8f251a5e139c2849031222614ca1c5cd6d0e7637f400880670e2e1c4c398870d1f1a3684792838b1b1e07a46ce8e3e871717f48fa8e6d1bfa35b48188f8302720e2a0cec0511e2a00a41bb8d6d1e5606741ca91751f2a3c7c79285d307660ee474f8617015a27b402b8268877305dc13443b39e4a3cac78f85d31ada37f40e483b91c7e0ecc0ee861716910ece1d9821e877304ec4e0879313450ece0e4801709c202543bf846302760e2e1308f2c833b3cac0288f15005235b4381819c86a7068c7b2419d99ee00441bb8dfd0392067474f80a502961bb4151c7330e321c3c4ad419d9bfa072467b801106ee086c252819d1e3e0e4c7928d2f1b421ccc38c872b1b1e229479685bf0f2906766fe81c909da33dc00880a70772118c0388f2d0e2e1cc47a281331a5e04e47a784f90be606742878e3f114619dc1c54051805235b4151857115ba3a7c2b18f2b0eba00a415183770ae22b746b68e9f0ac63cac3c0839d1e4a13941f38019068e086c25280511cda03ec02f85af09320ecc6c780b914523cb42e4855f0a1246fc58887470fb215cc3e791bd0a5e0d4c32081570c5216521d9c4e500be16bc1d98499003231f463f8ce50e2e1c4c2b98f8d06a6066c90685610f65014628080ff22e6074420f80fd018e014400747819d3e35b478f80ad0f02068c5c991fd22e63c9430a894903fa01746c74781876e02b400c89db00e212e427287131e4a3e348b58575a32a39b22b1c3771f2a13ac42581c30aea1e044ed85af01261f8c78f805f1b1e158c7364add8ae20a8c56e8f2b15e71404572c1d3243d2b762b882a300520ddc6b68f9515ba3c7c1ce8f2515ca068c8a74ae590961e043f184eb043612942d78da300ba3cb44528d8e95bb2b740d181b723fa39b479281e31b1e261e02e898695bb212c3c087e309d616bc83a805f00ba2b5e79687db9d9e39b22b8c2a31ada00640148377043612946fe84f30ae23cac3ed8e9f11b6276c78f839d1e4a169c0a687330e6a1c643dc8ce5237a363c79680b9145317ac88849db803202b41db8b2f00e11f6e6b68029054615c47958dfd0fb606bc3e48e6c930f02544a447db9ada00a415185711e561cec6fe84f300320ddc10d84a50b5e0edc78f839d1e4a1f2473687db1e5a261c6c78c2d15e63e0a4c3c987027607a471f49878abe03dc3968f8d03351f6e45281eb1b1e38fc09d92970e5a03da3e4c1cf25bd16be00c8f7f06a115c66fe801906ee3e5442581c90f021e0c3f1871b00e201bc02f805d1cda363c2b180ab1e3d158e1ce81fd1e4a368c79642a3869a00a41bb8d6d19ee0a8c74f80a50ae215d47958563172645cc2de89870b5e0e8a2b1cd6d00520ddc1518e9f19ee029400c85631e4a056427287c90e2e33940338d8f000a017c01f8e6d0e2207f43dc91bd1e591f260ac87d90e1a46f401f89351e5a1e3e0108d8f040638fa2b1cd6d00520a8c74f837719ee15c43c783e7014a15d47958019043631f463f85fb22e639b402f80670e2e1c4c2b98f8d232a12e42b0856306a20d4c24c920d0f671ecc3df478f86ee33dc05285751e5600641a68f1f07460edc03887170e2615cc7c683510972465473691730b5f15248a845758032070c1dd8a29109515c66b68e9f014a00646fe88db029603dc80f8733000a473a151c2a3184e0a8c67b8d6d003200a41bb8f2b09d60eec42587810f061f6c38d87110582068c0db8e6d03be38fc4d98f25028e142c81885331b1e16fc0fe8f2c8583028c03842a399ee35b400c802906ee37f427982a31e561cec1608f1f0c060e340d78e6d03c647d40ef8d8f09ea38fc0478f251a5e35e21c6c73b071a3c946d08b050e650e36301873b0436129427a91f51cda15c403387170e6246a40998139029e38fc7728f870a2a228c33b838c8ae3023404784431b1e0f6c0f48d928583029c1db91aa854737f467b80190776212c0e4878f0f0604e438d8e3f0e56087e0f48d8e80530b0410f80291d3e35b415185710b5e15d43aec1a3258515d62de85751e3e17ec2f58f251e5a1d7438987191f1a1d4c05487c91b1e00944ed89e38172016a4edc13304551f262808f831cda08ac0e8813301f91d76284801919ca363c01280b900b604cc0b28e3f0152019c8cb822a8aeb006472085750e2e1c4c2b98f8d0eba3c94272837906a11d762f4916b1e5a175e736805f237d16be2b885bd054635b400c821f00523a7c6fe88db0aa61ccc39787190e9e15d478f85fb1e4a0534054822a8aa737f407b85a70266052409a8f251dca38fc27a91df0a2a154c14986810f5515c61518d6d0032087c0148e9f043612942b891731cda39fc02f85af1e3e111c21e808d01720f340338d8f0e261c6438e875300fe1a84078819902661f2a2d7c05f003202b42ba89490e263c947c6827f237e3cb22b8cd6d00323a7c10d84a51bfa236c2b887330e3233946c7857523063c7a2bac0ad1c8201c22b8c0f70b4e04cc09a8f251c7e13d47fe42a39ada006410f80291d3e3cac0e184eb0776175c78f82a30b7a1d742ba8f2b09d63a7c0e180190436129421f87c91b1e339438d86ff0ae216bc79647c9804a44f40bf805a8ebb) (q (ReplayFast.packedGroup 6 0x70c78f8e9f00520ebc6b68017015a01c438b87310e0207f46c781f71c7e04d43364117823a045c0d192c311b5045e0e18f1f1d3e3cb401483af022e39b46b680ad00be05248df4117822e432c08e4149896e1d2208bc1c31e3e3a7c01483af1bfa15846fe81c31e3e3a7c79685cf022e363c050814924a638fa0a4c1c31e3e3a7c6fe81171b1e028479685cf071a477c116841f041a052414a8ee4845b3cb474f8d8f03863c7c1e880a10b9e00a41d781f31e1635b402e806d0e261c6438e87b70ea601fc2ce82fd0459045e0e18f1f1d3e3cb42e78029075e0bec71f81351ada005c056811700e10bee7968e9f00520ebc0fa8e6d1ada005c17d441ba3764cbc03441c3838604743ae811d038614041c680291ada0f0478a80191d3e0ebc2318f2d0bd615942b68f2509ca1384736805f00de16bc38b83770e02106c71f8b311b1e02e41ed90130889106e07f802702ca146402d8201083634aa270c38d0386118c796856d1e4a047428080291ada0f0478a80191d3e07440fe80fd1b1e059467287431c7d118e08e81c3005235b41e08f1500323a7c1d782fb219639b217dc05f1555070e08e802911b637f46b683c11e2a006474f83af05f63c940e185a685f7047401488db1ada0f0478a8019071a3a7c1d7839d0aa6070e5a98732823b3a7c01483af1e56171c79285d509c2047478f8d6d038602b42318f2d05f638fc0a0850b233613a43ed446389c2368c23187e3000612de38c806c85f73cac74f82031b1e07dc73686ad096d06f61348f14823b3cac2e38f2509c23a7c2ea81bd071a00a41d78d6d0386158c08e8f2d05f638fc0a0850b09d239b40fe8d8f0867024c8cd42fb804e05948f8805b206e10cc66e81f703b104767958029071a06f42e38d6d0ac63a7c0e18f250baa0ebc2ad85091b461f7c3f186ff064e3e343db87190eaa174c71f81411662288408e85990452363c73682fb1e85174e01483af004e05942b8805b1b1e023402e806c8ac70e3474f85631f11171e0de85b199aa0e322b8c02513c515b61ce827e8ac33c94297cd6d015a005c3fb85a689d3157485d8ac2896f15747be883e837b3cac74f8dfd00520ebc6b681dd037a38fc2748f250baa05348d3855b0aba3cb40fb8e6c837b005c74f81bd09da00a41d781350f121cb439987351f1a1c6437f89ff096d13a61c68dfd1d3e06f40b987630292183225bcce524962b5a1c6ce9f00520ebc67b84b709d20e342978f1f016635b473f85611e4a05641bf856d1b1e07d46bc8e3e8adb004402e89332061158667b80291d3e12dc274838d034614bc78f8d6d002239fc05983af1c2638fc010813f0ac23cb40fe8d8f00ba01a438b870d0075158609f8021005235b400880b3075e173c62d87390e7a0c9c38a870f0e9a01a445c822f00ba0dec6c78f1503f2044c0be8c4a8a5f068c28080ff00520ebc1e08f151ada39fc00a80a50ace14bc79685eb03fa363c00f805d00d21c5c38985730e3a16c4792850f00fa0f340fd8d2a8a5f00a46b680a507823c5400a852f1e4a384c4758e3e871b13a425b8cf71d3e00a41d785611e3e02cc6b6801100e21c5c38987010e1a3e342b685711e4a05641bf88b9071a1e3a2b8c029096e13a474f8cf70ac235b400883af1e3e02cc03887170e021c4c7c6856d0ae239b48ca84bb0b8e38fc010813f023d171e2f4850f0aca140407f820302ce331c2cacf5f0aeb0804695457189d200a425b8e9f19ee15846b68011075e3c7c05980710e2e1c043898f8d0ada1c740e881fd1b1e030c0fb801f00ba38fc14f813f134a0e341f8807c8adb35b467b8e9f1e5a316c71f85d71e5a3a7c67b8f1f016607440fa8d8f01860f841e889a08ac300a41d783c11e2a35b400a80a500e21c5c38987010ae61c347c685b11e4a15b471f8021027e316c79685611cda465425d811e8adb35b41e08f15075e14540b3894506ee0d4425c919522a239b2274c4b719ee3a7c7958d6d0386004401483af014a01c438d86ff0e261c5c380870d1f1a27fc73683af038613a47968561814a00440fe8d8f003e07dc71f813f007513a69258c5b1b4613a471f8f251e5e059c0cc44b799ee3a7c01483af1bfa004c0a585611ada236c3cd80a51e2a01c41e087170e261c6478f87310e023e343a991a9096e12e42b68f2d0aea07f40fb8d8f21ca38fa2b6c0a512c5158667b8e9f1bfa052c0098029075e3cac0de87890e661c645e08d6c8a5f17242fb44f180b600947d344eb89d636aa13fc5f104fd107e74f8e6d1c36467a1fec5fb0f610ee600a84e5126a444c8de43b38c120e741fe43558ada0a8e20288c884371bd44f6419d98b62af479a419b813208aa028c77d0e7100a66b6802906ee014478a819d09fe0a8c1ca91751e3e3c9410d90cb1cda017c5728e9f015a17741c58b9304561d443a687d91f1a066c25c84bb0a65086e0288f15054645d47928029072a3c7c0ce84ff06ee35b46fe821b0346236c0d792b91cda3cb40f185c71b1e077c7988e3e8437014478a82a322ea3c946b68029072a3c7c1a4821b07663a7c056814d0bba0d521d9c4e71ada005c39d83b30e2e1cc47a2813b1c7e0404013800e8767019c202806e85470a8c02887031e290e2e099835e854735b467b801100a23c540ce802906ee37f41c58e9f11b602940a582a31bfa3d142788f671e5d) (ReplayFast.packedGroup 6 0x37ea2aec90912be1b3c4a7407182fa0d0a036d21b12ae24143648952800701b400180708aa7033c449452f802200fa279d15d1df513c60cc86a6800f321c056800689db11941f244e9814a33ca270c31f1d3913567dc8fe50d26119428f44b98e0246e225bc159027e38e2231ca0314121b1c505441f998633cc65b82290ea21d3438083cb9f1a28821dcc3b919de055476e43b982b2055c671438d815e1e1a1a8c5150d123c2217dc6ab183909860f983408297052c65081591be9052e0a6814b19dd08b626a814b026a32da10fc377088102d605a8f18838712a460a41bd82de0d0a08ec5090a1a38e208bc32d0b3d02661bb835a80df0df41dc4029816602646c4401b822e01bc0de801b15e6074c67b89b31e4a00a40a382608053045c03781bd0036074c4d98f2515e633dc01483af1ada1cec00881eb1c7e008408e83c11e3e029c1bf8069262e00fa08ec029075e045c0de801b03a62bcc67b89b31e4a35b439d8f152476139405191aa803701bc08b81bd00520ebc6fe811d0266070c67b81eb1c7e04ec7928cc706ee0e6478a838d003613cc1a88e6d0f061c6c6b681af05f5070e6fe813904c104766fe81bd00de045c01483af023a33dc1c68e6d1ada005c0d782fb0e2e1cc47a280f709ce3c5479281850732331a08ecdfd00520ebc009811d1c7e087c78f838d1cda35b40d782fb0e2e1c340e1421f9bfa06f401483af07823c546b684f3071a39b40d782fb21f246a20dec029045a087c09981bd04d20f2a0dec06f022e06f467b821f026600a47958d6d075e02f40f881e51b1e39b402e81b723ba1d2438c8f8f00da00647c484f0843f045c0378f2b043e3c946b681eb1c7e142c0f58e3f03e2363c0f28e6d0aba06dc3f241bd843e3c940de8e3f005235b400883af083e363c02e808f00d21c5c38080f8883f045c0f8806e837b045c0378f2b043e3c946b6822d02c2080c0ef8d8f1cda0184047856f0379087e795806f022e00a42f9850f1ada087c1168d51083e045c037813303ca39b428785f31aa20ddc01483af00223e3c38b8573109606f2116c0291ada3cac1d78dfd03920e34736805f045a0bea1c6c11703ca01ba10fc029022e01bc08e8e3f1ada143c2f98f2b043e37f46a881e51cda0e3420fccf70ada0e641e5438d80520ebc0108011071a1c5c7c7438d86ee15cc386884b11723c541c98f1e843f00a408b806f1ada3cac1d781c913461ccc38c82fb03ca39b20e1c021016200ea08ec06f03d6045a037c11700520ebc796806f023a2bcc67b81c31e4a087c71f81471ada1cec008888d238e3c5439c83c10e2a3c7c0538068843f070c792811700de04745798cf703a600a41d78161022635b478a923b0e7613948d5808f043d070e08b806f1166047608b8dfd038604746c781e322bd04766fe838d1e4a047471f813b1e5a045c01483af23761ce438a8d6d0e76005c7d5411d9bfa070c08e915e871b070c6fe838d22bd106e279801b027200841bd8ecd23710e36014811700de37f40e1838d1c7e17f479683af03c6363c0118d6d0e76005c04880690e2e1c4c380871d237601f409989fb02720f341e88cf71e3e02f41ce839b0eed0e360ef915e8583007c04d807c838737f40e18e6d1e5a157c08b8029075e0b020e1cdfd03863c942738f2d022e078c6c7811d1c7e04ec8dd87390e5e468c6b641c39bfa3cb408b8029075e070c1c642c19ada1cec16041c3822e37f420d841f03be06140e18762883f37f420d811703c6363c7968cf7002635b439587170e02107c09c81df1c7d107e3b191bb1ec1106e0378f2d022e00a41d781a3039e0e366b68e6d0e76157c160cf9f05f501be08b806f071a068c8a782c0871b01bc0d18f2d1e560e3420d8e6d036e35b220dccf7022e00a41d781df1c7e107c79281471ada00442318d8f011e017420d446383c6045a20fc9b3022d0e3603782c19e5637f40a4c1c91ad901be7968f2b022e00a41d781491e4a368c3ef8f8d058201bc67b838d1cda46fc02f8d6c871b05dc0e68f8a80df3cb401483af1b461f8c38c87df064e01bc07c8e3e80df045c01483af03be39b46b6805f002201ba160cf2d00520ebc6d187e30e3237f41608e6d1ada0bee00b8cf8858300a41d78da30fc21cc46fe811d1c7e04ec4d18d6c82933cac0a48655022e35b401483af00220b040bc81cd1f2d05267958029075e37f46b6801702920b06736805f00de08b63898f8d23b905266fe8029022e3cac0a48cf71ada005c1d781df03c6363c02e806f0e2e1cc44d181c381ba27ea0a4cdfd09da3cb408b80131ada052471f81e9023a363c73691eb0e5505260098029075e04e48d487330e320b0208ec1df022f3a7c1c6811d03863c7c08b81490a0208b479285dd05f6068c07e813302ca05ec71f8d6d1cfe02b40fe8d8f16620c9c3a6822f03f6312a17dce9f03863c7c1168f250bba052408b811d071a00a41d78d6d015a0bec736805f00da1c4c38c8f8d0ea61dec11581330282055c71f8ee5004e47c410082931a010bee28081d103fa03f46c78165186d08b62d8814991b637f474f81491e4a070c78f8029075e14ba0a4cdfd11b63a7c014838d023a045c1168e3f026a070c78f83af029239b46b68017015a01c438b87130e623e347a284b921e908b62f4850f09ea15940808173198e080c2ca4149822e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317c1e8867706661e5233bc33f03da0e6e0558d1281170fe48ec8c66805719dc25383330f2a3ebc2889249046a083c07a928501ce34fc1cd802b01151f7623186cb0da228323cac5cb0952118c63b80ab1dd11cc633b87310b9612a450188a9016232823c9d10d14091df60718243192d038e0718c968dff03b450e46559c3e1a822e9ce95188e38da2d7c5af1c4245a474b422d8ba608b471041c38b121f72071c1c30dfe1d2c0718655016e129c46d85f28cab07b435e8efb0e961a8c12c858b0caa1e4c3ca877d11651e4e1908f028cab1a8c2c5857b07ce394c32a85f70f261ddc45c47938d9a101c62947779df61cec3c38401187214ec399cfb90d4117de36b873283871bfc07181c30e9617dc45c41c3846e02ec07a8385038634fa2fbc1ed0d7a3bec3a586a304b2162c2fb87770efb23243ca47778e6203743a145f787ce394c2fb8777081e22ba3bbcc150e6710143c346ff81c607b435185fd0c0608e412280f5118a16047ef898d0dfe208469f85810e662b8c20083ef15b62bac24292a50fe51cce3678ae88dff2b3c4c28ac915aa101478186ab1e35106637f8d7c81c710643a580e31afa35dc3998137192603746c2474b8b361dec3a3c77d0e8e1b4c36b8af88e8f2bdc36a8afc8b371ddc2cd86d70d9a2bea2cdcaf70d9e2bfa071c8b901c608dc07a84190d4620c449a80bd1a7e0e141e885cb11d648d2071c0e308320a9c35182590b361bd404886558b1219522cdc6a3083209640d180e3054e13d432a8747071e252404a859b0b9635a21c7c4f5071e1e4a2cdc0950bba35a469d850d07a2157c7c18b4b0b351d1e35182a704b213d433686558b3a1b5c366883d0fba281a2ceca0310821672071c41901c617cc4528655017a38bc0e1c5cb0385195615386a30dea02442fbc2590b121fa2071c93901c602446b440e38d46106449c808d04b213d407185cb0bee0e3c3c989488bef256c2fb8139011e34822fbc6a312b61434011872d0346083c66185f70abe1d1c3a587010ee204841438655079a1684354830e8cab023449d40e3811a13d432a838f01c61e4e1ce879281c70f8c07189498122358a32ac08d0e5a256c4a486551a41256e64c8d329293068c2868139198617dc2af874b0ee2166c1e6893b8b16110a49cc6a309ea106415387e9127237e47348aef1ad124e63518419054e13d43f48237106203d40718d3f239624d625388db91b623ae3bd915c91b73bec464c6810d41038e2e580e2906313d449d930523f11fa612c882f13a616763ee903c883308e407a841909cf35fc6bb81af1a25106612286a30c0617f42de88c5083220842738e3d1e4637e478d8f31081610042c08ae289cf16f42ce8e371be6398c78b80230abe139c8d686c91e7116762de83d10b3a2bac8558aa315c6100456d459d87a21b3c36a840b0b3a1fa43ec87010a6a46ec71c48219042263c3678831132910662de8acf130a106471b8df31cc63c5c01184e7235a1b1c78d855f1e71106620283f91592106456548c58d4617f445cc45d116703742f948a59c7a3c8c09d8df881c70f4460440db804e036c16280e31e390ee61dc8e971d02056c667414b8296370c66781531d2d224e0b883428167333c6c18e811d263a5c3308ea2805300a40598cce8fb7059c1ce90d08e5b1f6c39648258912209241fc0350cd91fde0fe860e88df156c79c415d88de0572382c70518b51f460c38342871b0e343e847e38e0a321c62d8d688f671ecc66740b381663a521c6c38d012e360a3f0c377088d1f7e0588f188fb71edc6b1808f1b111ede053809b1a251b8e568879b0dc51ece0518d4a8f632f740a0813f19dd174e11685d31b8514be010852e8cdb19b46898097190d1eb606b888e8f370c2c3d64795894e0ecc22e4345868a2c043658af88f270f9422246f58dea34ca3c7cc55189e1b1c62b47898c8e24e484e478798ae2ffc3678c4e8f03300c5fe86c718011dfe4eb89d90d8e274a3becad1159e1b44569477ba13e07bc554477795a22b3c3658ad48edb07ac0f386be836f330c67881b7190d1d4e26b8757054d1d0e4f48eda8e631cc4676473b929a241c367895c8e6b103446244a78e6a129c71647358e6a04e44f98dde8e6b328409b8ce28cef38f46fc813919e5117622e86771dba04dc6fa47339aee04e46be47319be604e471b472d99da321c04a8c928bef17dc679471b8e363c3c1bf8cea8e370de41bd8cee8e2f177437a80950dff362c09d8d768deb348409d8d64836306c479046ed81ba33ea356c09f248d19de33b845c8d131a246fa8ca102b6377a344c689029e054467746899dba054c6714677828a04ec6ef466d8122028c6494655811e32822f9c5f317ad19066c68d13039235da30bc1c91abd183698981e70eda04c20d8cdf5036239922f9c5f30276051c65045f799863e0c64945f39bea33bc09c8e3888bb38e46cf81511c5910fe1f2845d087d17c678c8df30392358a2eecd33012a35f22ebc1fb153917560fb8e2122d231622e9c139199d02ce04d8d82800f02cc00345c781ae15722d8c3431df516be2d78135028237d22d7cd9f029a38e218fc31f16fe29922d3cf650791167e7878d87233638d22cccacf01de28522cad199067915be1028340816702cc0528d628ac707ec1a04029805233b40508c928ac3367c6bb8df51d62) (ReplayFast.packedGroup 6 0x45c1ce843d017215440c3c51307c9045e2fb85d3076e1e1a07bc08b096e1a8c20f858b22ea00ac0e781a30ace0ff472985f7073616842e98df31d2a3c342cd80f7030e1cbc08b8eda8b431e1c2028776883f107c35144b7896e0b42288cd4b1a6604d4690441fa5be00aa045c5110116107c46483428b3b135c2e345118116144420f822d0b3623240c445598ace040c2c687f30b8e3d52288c41f096f00ac3518567020617ec72986548117107c35184f50056159c08185fd03c60a9c3f984dd0a8614ec289808b096e0f941208444896f1a8c015824103c6073c07a87310e5a1b8a045c02b02061a8c2b385fd083e1fcc0f182a70a86022c2cd441f80560b441c5841f096e19dc1c681f9068112de8ff8340883f0e2c16886a30056159c0e781e31f5a08ec20f8555085a20c220fc72d018219da1c5c6a301ce00aa168c02b1df61a8c073c58325bd01c650686cf140900ae01586a300e22bcc1c580e6814b107c052407181ce01c449a82d1096e08ec0c844b780e2039c49a82d1005605e41a14209854e1cca0cec6450f5a3f92073c19d00e21a8c015850101fe427c0738209041645f40bd868d0c6a43c42bd84d5099a171a105c5831d79082603880e7213e0674420820b0b3606441658209213e0c3a1a2c0070bee0e6a105c7b1068a3882073c071213e067401586a3096e082c288858b126a05fc2a5853d01ce4954015819d00e2427c25b8511126a05fc2a5853d0192039e351858b0a02039c22384d7000e17dc2ce4511833a12dc1058071213e1a8c01580ff01ea47f43f988a5026605f42a5853d01ce023404380c71eaa1c0c21e85f7087a1e1c10784e90ab206a41968e5a89d33a4c1db8e94841f10f46b08d6318623642073c50101fe13a410780d70af2111c07344e981fe0e6c2ae80071eaa111a25bc0710d4600ac2a38820833b00ac61386a280e300ac3f48071033a0e2e7288934833b067401588410d463af41bac6b90ca2193428080ff0af6070c197c0d706ea24220cec02b00e221043f486a30a0224e477d40a59d36171474b4071814a01c43f4819d0d520cbc20f8345041622bc35c86a90d4600ac28080ff010e031c0e19019116603d2052c7e9033a1e4c03887e9033a1aa4197841f068a21043cd88af09d2029466188db19dd0cbe7108e4b1d36333c74b87b10b8a3cfa0cec07110821fa477d8311033a023419783450ab20e2c20fc5cd0bb63c8a1c5c345118a1f8a1a2c7b1096d0cbe77d8e210f620cbc6ed419d90823bec03887e90d4600ac0ce832f859e0642038c8410fd200ac1c5832f00e24572197c02b0fd221041a2838b0a22107c04680ff0d461d1c0be8fbd1ee21dc421080c7065e070c07a85599172173473481a91ad11446099915c883f0e2c1a2808d10821fa43518e211d36333c6a5915d0266471c39e870f0a5e0ddc2a685110d710e2e42087e900563bec1c580711bb50e2e351838b00550d1620f802b068a05f43f48342883f16c4354802b068a05f409988410fd21a8c28080ff0d723ef432685a1083e173406b8e691ad23b84274855900be06a419690be883f1e6c45780a51986338c0d4832d083d1dc635c846b08ce03fc72983a103863d922d0ce211c963a6c66787950a1a471c2af820f01ae1cfc74a85790ee2110c1e685a089d313a46b445b180561fa4420834502fa16c21a2c8410fd21a8c015915d033b19dc77d800706220d1433b87b3042a088c07a858b08860f34054819c92730d0c0bd82ee926b00ac46fc35f0d4512de25b8cb691b7017c0d48b10918b08c420f87510e02231471e80f91e4523168d28e88917308bc3a887011d0e06a4750419d9ad234cc69d8c870abe0672003c007199e352c0538e94916706a42ac8e1d1cd23cec66148af9ad234cc69d8f3f190d1e563ca8e20914b49c40154841907a00aa3f1cd4b0fc634ca41ec6a30b064b0a410c58322891fa601587e90d46074c11e91448fd31fa4015882102f208ec3518af303a603fc77d86bd0d7207b4233846b0c9a19441538f5507ca3d945fd906513ba1cb478b8f1b0b8a1e6a418c66d0ced208611f87e98d4600ac3eec1d3228900ae0158c968f2b392c74d8f3f199d1e4e18582088cef1f743c945f781ce083e2e585df1d35039e74a85cd1e3500ae015823d041e07b435e820f03da00ac11980f504761e543518efb0fe60e1407186ab01ce34fc2fb85790642243c60e89110a8619da2fbd2e70886111c044854b11be003a073c5cb0736307463b85f708160fe462080e72469083e3f4877b041d0e6e81e8a02841f1e5401582330fd208ec3f980f5070a083c351839b1a7e208481b830e904308ec15381850a7a19b45fd903d107a3d521cdc4a90736172c50147f38c6a1a823f4c02b04761e5477d86b90c9a1a8c59986a08737027c1cd479b93aa282436a8a028f2b08fc015c02b192d1b8e4c886e3131d1df67f986b88e8713f493746778b8a118e6fa8d65035e3992071cdef1cbe06bc6af402b81c600ac2318aa50ced1b8e36589948cef0c443cd8345868a1b8a231c24301c500ae64b80e30482038c015846305a61172231c02b1192038c3be802b01161a8c19f84630e8612a411a80f5070a172c501809f0ced118e0f6838e81172324253402b91721df435180e322ba00ac9779249046a03d494283851a7e039c2e584630116)) (q (ReplayFast.packedGroup 6 0x4b7455485b90eea18d42b6427fa3b6331a107c5b90b6a08140fe805780ae325a073c0e7000e042c01586a30b7216d43bd823d03e207940f7823303761aec02b80f508ce11ac329864d01c6138c1078d3f0e5a17740c08f4106360a2c15c8b7c841f031c221844507823d541d28105030234747a0828922ae234a104c5b9018e040c2eb418b87161cca095cc311872313c1f48c5e81cf042c003802b0d4616e42da812b031606ec104844301ce02841028056841316d42dc85650b0e082402b8d2b0206325a104c58b03f614420ddc79b03761b4482441bb93a61b4c502418b8056001c2dc80c70b6a1a8c2b2818b04121aec02b864d192e040c0fe8d2b1ea642b427e80f50ac606ea104c2050189062e01580070b6a16e435185650316325c08181fb1a56161c8a98c24831700ac00385b90b6a1a8c02b82052586162c912412b8056001c2dc80c70b6a1a8c2b28aa903f613a464b410ba422001a073cc9703fa028202bc56501fe140469540078736042c16a80e707fa09fc00383b30736042c351802b0aca1d0c0c8818b0d1a0b9402b86351f32346c865856f0346162c28b869308d2107c2b1878709be023409985b70456083c3a6874f0e2a0824102812b09aa0c7c40342098b3e0edc1048d88883f039c1fe86a304fe0ecc085819103160e6c3468d1b0b1600ac2b2874305ca18d42b7800700ae16dc21e43fd87660e6c815810a84ff0ecc1cd810b2056039c351802b0aca143c085839b09ea0ecc1fe817f192e040c13f43fd81ce1a8c01580070aca143c2dd83b320f909fe3f9841e800f0ecc1cd810b20560ecc1cd810b01ce1a8c015856505a209fc0fe8c9701fe1404003817b02fe1a3431a856f0a2e33ea003c565000e0f6c88885bb088a0f042878485246d09fe07382d107660e6c351802b0aca0e34050827f0b12162c96e83fd0902110c2db859d208d09fe1d980e705a202841c6839b02161a8c015827f02f6156696f8c9684ff1d0c13f8d1b031509fe287854b04fe156464b45439f7223521d9c02b03e20e6c08580e7005608ec11e823305a2150c1d981810cd90ece3f980f505a207bc0f286a30aca1d0c95c83b30b2203fc579856f0e5a16dc22245918d461d0c168856501c63d0418d90b11a7e11142db856f0e76243c36589028adf171c399454381ce042c11d823d05a2138e0c2866c883f171c2a1439b883e0e6c0738efb0ade00aa20fc39b01ce3bec08584e31ca2039c77d839b083d138e1cd80e7071a02fc33b439b81ce3bec11d810a83a33c5c676837d1e19042e085839b00561a8c271850101fa07448be44e383fa325a085c6a306be039c08584e30b35158e2b185df0bb23a5a085c10b07361064351456d818e10f47f28c488ac73a542ed8f16845b461c30e410b845a0e6c08580e70d4600ac2b284f50a1e331c2dd8fef0842422c1c592dd0e6508b6351835f045a138e1cd841f883e00aa0cec19d0d1618d43d68fb8883f158c64b422d8736039c351859b0832039c168839b005608b41c6856d014108b6351802b0aca039c28785bb198e3d7c168859b073608b41fe80a0873700ac0f8810b154a0e6a1d9c48517960ecc34943df998606bc65043b38c9216ea1cdc39b01ce00ac35187dd0766166c190c5f3017a1bd47178237095203d40f281ef01c60c8460a85d9078739940d78df48767166c12c82d103a60f0a1cdc0e70d4600ac2b284f50a1e331c0f885bb17960da495c8235046e0b4433683b307bd042e351802b0216039c6ed839b08330d7c2d7439b9df609046ed810b0cee07c41cd83c38832024437a4209803243a41db8e63252e38da050c0a104120f0a1dec2ef0b5d06ee7b990f30b5e107c1de81bb0cba138c2ea8d828ac339940d48d648a234b0c64b44e981fe1cca26fc4e91a9513567818d5f076e3c0225bc1cf069e249465d40e78d46082c073441f8b5e107c7b9438f834a39821c5c34b1dc5039e35180e7071502860508d128717022c01541878aca1cca045c6a30bda325a015c08b242200ac35190cb011600ac35e81f901160e3c351802b071604cc153856702061ae40e1901901ea42b427e81871ee50e2e1c5838f0116427c27985af0e8d061e0c3865d07790f0e6c180951d2903de081877d097a07e4153408b8d4600ac86583c301ee0e3c04582cf031503de045838b071e02941e186a3005616bc0818567111e376c16980f6830f3dcc05284df09fa0ef40c381bb1c4231646c141bb837615821e1c38b0d4600ac081856701160e3c052855d1df603dc16a83c28143352c0508d62883f061c1de43c38d46166c8a885ae87372bcc336438f80561f2435140f78e8603da168c39b207a274c3668a06839f1e041e186c90d9e31420c3cd331d62344a08bc985132a1b3c4c740f789aa1a32045c6a30056432c04540718efe01c436486d5140d022e04580f7039e1f4420f86a30b16107c351808b01ee0e2c0e782d1022e0e7421e80b9030e2512168c08b22ea1a8c1c580f7039e0ff42fb92191bb61e3c28885d3076e470a0e7c0f7048200ac07b81e11d6a00ac35181cf0716022c0c281e30ace3eb41c7855507320f12104c0ad0126362208bc3410b22031207bc08b0d4600ac2b3810305a203dc08b853d096e02e410444b78a7a394c399411781ee022c25b86a3083e162c8ba802b039e13d42cd91c30a22) (q (ReplayFast.packedGroup 6 0xdd20b7c071033a06ea0a6c0070142237c0a640a1800e052c014805702021a8c0c3816502de062c2c08583033a03d40de833d00e2073c032833d01423dcc5a78d4b0bd6458410c82b91ad106f60f98c968317001c0c381650296062c77d8c9703ee07cc35e418b800e06f40c3c007029600a402b81010d46061c0c5819d071a01c20cec5ad054e1df20c5c5830b020b3c1c680f50b7a04cc2ca833d0c2a07cc401818a830f052c02b831b0296015c908838d0ced052e35180070052061c0a5835f033a0a9c64b856701ba0836080879900550676013903723e1052e0148187033a083413f838d054e015c00381010d46160c3be8117228a052a13fc20d030e001c3518821029908360ce8057041a0e340ce8029014a061c02b899105a60ee20cec187000e07dc1c741878d46001c0808029030e09fc153816f024e05940ce427f82ca07dc64b419d8056159c64b41878d46001c08080570052049c0ce81870c2a0a9c2be85810aee411c2328485164e10fa0c3c19d000e049c08086a30bd60e2c0c3419da056015c0ce820da13e09fa0cec007040240ac02b8aa904fd042e1d780688053042c351802909ea17f42bb858301fa068464b410b80521a8c003851500ae04047d7810b03d60a9c0ce82590af61cca0cec0070d4600a428a8faf033a20e48ef419d800e042c0f5851500521a8c27a8551046a015c08082a71f5e1fcc7aa8bfb1eba49c407a81df0e5a34fc1c285cb02e7086c501410b8d4600a400385151f5e13d42a8805702e6067484e810b05a1067628a8faf09ea154424281010aca0a241008d2b0b3a3f9482988a3052905ce00386a3005214547d7905702e6479c00685151f5e0ff41ef89d1192d05ce8f3800d0a2a3ebc27a8551090a04042b28fe524b900a602b800702021a8c0b68173033a08342f485fb0a8e0a9c014877d00e108360ce800702e605b402b820d05f60c6e1c681ba85f7001c0b9816d00ae427413fc38d05a108360ce80070d4613d428a81010aca0c7a0cec00702da224a098c0072422462c0989313213e1ae43a384f308ce052c0138f1c8263484400386a30aca08041448aa90d7642b43a3865323e6052a02bc131048a015a045d0370419015e02b819d24e2022a130c577005506768858130829b098464b413184fe001c098814d03ce1af20a6c14d026209fc02b800703ce077c11b80f5033a49c41c280e3169a118a0cec14d1df62324098827f00ae001c351814d033a3bea14ac1010a2a15442428542833b1d0c0f381df046e03d40ce80fd1e820e1423180e30b8a0c6c17d419d846e03d40ef81e70e8614542a892711e820e14071831b0d5630742e58d3f017a3d6477a91e6829b0904098c3bd04fe015c00386a302621af40f98c97213e0dd47c54131877a09fc1538057000e04043518efb0b360f8c46480a50262159c8a8814b0fe60834097864b09ba3d548c0819d090a0f9421e814c841b009c2448e068263001c02b827f077a3bec1f188c9192e083414a80bf004e04c428d882487c70ef402b8efb04fe0a9c00381010d461d0c1fe868d0332325c2b38fe519f505360a683e302550ff63a182a7020214542a884850a8615ec2b38e13192d0ef600382610779053674a8df3029a3c5a1efc567020214543998fae877b015c1c7c3210d4509fe02b80070d4609fc2f681f706430d7c64b427f800e07ac00381f70a321a8c2b28101192e140413f831f85123bec2ce873284ff001c100834080af08f402b40f787be321a02bc05704fe001a059cdf1071e3a4a02bc31f000e015c0b2808b8ab21a8a02bc6a300ae022c18f834301ea2e1c2de8133011a030c85985fb0872064c7ce80b3031603dc35185671f3a001c080812703e600ac27083b31e263c3c76c8f010cc20ae63558c1e831702cc2b0818b057219841968c9506410ece65d84b707372fdc3638bf48643139429a853106fa1424679418b8316358218fd10b00ad0ae67708d59234a396a0c5cf13234a3982045c00703ee015c04580570d46001c2f581650185015e0c58057000e1af40f982b905cb058c64b42b98d46001c0c580570d72146c08082a70c9a3d540e1846b08ce1af404681f307ca325c099800702ce05947b280a5074a02cc095843d19da3c346c48f1700de3c6a144c519020216e42ba405780ae062a107c4af181d015e00385190d4616e40fb820100ad0676232846b2301062e003812702021a8c0c58c970ace07dc0f982a7033a3bec107802b04ff05bc05f420f82e602fa0cec2cf0679062e00380e782ca02fa015cfb90d19001e003802b0b5a039a085c0a1073a0e32073c00701ce042c01586a303161f740ce82590e9616e4475877b03e2162c22181bb0e2e38ba0cec6a30056042c073818b0fba067427983210e8d06760c5877b000d062e073810b0d460ae4003802b0d46083c351802b000e2aa40c5850103f6325a0c5c6a30056001c073828904fe422c96e818b033a02842b183bd1321067600380e70d4600ac2b28443090216cc1de819c831700ac351800701ce0a2484592dd0aca143c0c5802b0d46001c073828904fe16e4221427f8d4600ac003820f018a039c08586a304fe0ae627984190e8d09fe07380070d4600ac144820f04fd0a262c3858b24e2082464b427f8d4600ac13f8d07211509fe351802b000e039c13f85650b12) (ReplayFast.packedGroup 6 0x32ca21fc43f019e1da423d8089049a13543e183190a7b1eec3eb45238b161a941e383c903ba07648b383950726148c0cc443fa42213844e4431b887e2822151c2a3063514d624184018a2e003a18dc31b1872100462745318112382a296c08924bd148e0f981908a3b0994137451b8a7a409228bc04d0ecd144634681990a450d16242834489e719242428ff089c7119423680e481130b4c1678088868305ec05f8c05010e031a044c0890496138c279834089c71b7c044824b25ba138a287c6211525138e16280e101b2195c5ec44dfa1d62f8a25ec61f08e112de24c849700f111662bd8f531fca41a219ec33d140910fe35789ec81133dd411a92110a2202220c5c4030a1d022618882d3059e0b1454d84b704ca0ab40c5841f04ba037421f8c75140a254457c8c5112a6088c00784071cf6333422180970112360221fc41f04ba431c19e8459087e3f1404b809d1999116620e8a7b21aa2a1a20fc807148a2e9c5d28b910d8a01da20ed11f0c410cf633b822d953e25da0c5c31105a60b3c1628a9b096e0ab41168807067a116423d818b081e42240778a42831725a44dd818b130108b612e84bd045a107c0778a9914fe2a54545869b0c860c042018499083912f625e84df083f03bc20f44df8c7e2c8c2708a89143601e42078529238912f633b8b23063108b633b8a0d045a25ec32183011fd112de25e8bdf096e13a225ec21509be138c25e8ab1110a2dba288c2cf0b162b64352450f893244a2279c0dd06a113a65f08a5300ee2f3a271c6af17a113865b6849089bf45244e34423880a108a26ac9c5227e26fa25ecb23179912de5f086c517c512be34d86430aa5120600382651d890a16099828488d7001c76244678d3a0d0209ac13508ce38a475f413588ce32c409a8cc088cf335c7148dce88bf0f040ee4459949203bc4dc443f9522481454943fd818e021c1fe42858a5a0a1220fc41f1fd62a62211c40f14f9107e36386cb1529106606e80c887fb13143a9428181120a021f1d08720e10f7e35a9092866b0cd4772428186e20a021dec03918990ee624485a30c8e16ac81487590d150ece21e80c8871f17845928bf2871b3ffc204852b1a9d0e2e33a868708e200c465a8dd71b36051c64f4375895642243df8fd104590d4675b80be868b192482e433d900e1b2c3688bac842b085436586d117d10c86204852721910c7e7ce87ec845b2834052c9c7207226e2045c0a5011505c60b88350825708b4095431b811a1cd217dc0110e5501be0ac806e81ab035456242e585ce1162171c0a712290ae60a38eb8852b0b2471342898dce14fa13fc649205909861738ade84b3050462c4219a1e64b7c6e5421597ce1b1c5f240078d86001a106c9070da2242a105c89b11321f3a101c0ed140507fe078897883a311cc8e941bd81de20ba0cec40b080a2faa0c9c13b198102ce52c80b2831714a499841878d360b8a0b7c483113902a60548c85192102a6057809d01523202014c029183d05ae0d083c909820d720a5c14b015202bc644414d942a473455c414b9a9a028c6684131a036275a093c69b15e902ce05991e31705045e04589d881b7275c31883188117022c4b640b38846462451e40a585fa3dba050d23310361de4553408b860626f2015c0d3249d00a653480771805006e00d8007800e00a40f48007005200ac35181f50641015e38d81d0805700a400381f50142001c01481f505ca00a4003820303fe022c02b802b024e07d464b8133000e059c3518501016616f40038101097a16042c1857700da01c40e780f509ba019430c87031a7635946b08d6922c203ec2af845e80af001c01481f505ca001c01481f5192e1a8c105800702ce1a340148203014a07fc35f808b0056049c08086a30aba18d47aa80570689022e003808b005100ae003802903ea0b9401540b38d7a3bea015c007005207d40508087018e07fc08086a300562a7428092ea8057001c01481f5014200ac0458efb016620f40c940b3800e00a404581f5014200ac3518efb0b0603d42c0812303fe39bc2a487f901663a0c1d940a182ca325a015c02b000e00a40fa82e48057001c01481ff04061afc0458087018e049c08086a3014202940c98261005615e42bd8f650f0e2de483d843d09a9028609181f51cde325a045c1ff0681015e401923c8053001c05081eb0202045c0b582a7004e18343518af301b6077c0f38057005205bc77d86030472160407a81cf00ca3bec6b180e3070a0fbc20284010d5604c45518c62805302843518117000e05ac0f582a70052052c2bb808b0419052e0508007022e05ac06d81eb054e00a402b81010d4609642c585890af6052c0a68485208e14746aa414d800e015c050811702d643420a5c1eb17f504c661d8c3d0d922fc208bc0db000e02840f581df03ce00a402b81010d4604c4301823f04721cb407a816f0eda045c0a5872d08c634fc07b80e3070a054c1bf86ab1aee27941e88aa313f1052e2be80fc8263036c00380a103d6079c02b86bd0cda0b4206dc007014208ec09881e701b60cfa098d211014208d407a823b0486001c0f581df03ce00a402b86a3228a03dc23180e3070a1714355883f1415028635180070202015c0a5814d02de028409885810b06067407a898d039e08540328d4a8263001c3518efb0262140407e857b0512)))) (q (q (ReplayFast.packedGroup 6 0x89c1058a2b1faa28dc12b829f0f8214dc19dc79f01950a7e4b3884f10a2032c07a920d080a0fe45168a2f058a034c24391771ebd095e113820b194628aa113c29f044e095c016880684af032c23984970892127407a864304ae00b458f90390602206489483cf1469095e10580cb08e6125c07a83bd09561efc7e89039163e095c19d43bd84160f9c0168b3d163e2d441b48a350717190c1de433ba2362c62113c0cb044e032c24b84730716190c07a830122520a7c19d83f9093a112481c881912ce0f3e39480cf01d60f3c392433b8196125c239864301ea0c0489483e704160cec4d0899d06d2259c1dec0cf084d0cee06580ef067628ba1d8c3f108a50cee06580ef041628ac92c8a34853f032c14f833b053e082c5838a251606032c239849701ea48241d884ab25321efc230872715da03ac9588b0a8763015444b889501960f9c1fb80c1210e2c2a14fc29f0196089c06580f516462c84190c6eb05a63bf214fc6430416032c239849701ea40e41808813103244a429b872907ce103c20183f706420a7c06388a7145e452c0398ffb01810a7e0658473092e0a7c59a8a2d2562452a190c0f520722064394899f134226747af80732296259a14fc4511fc5082e190820b0196125c07a829f1ffe1efc7e8838b2072089e11389988717032c19dc99701de2892190c20b053e0c84183838b0ec60b3c19d438b92ce032c24b80f51ffe1f143f887c30f16102423982230a560ef42f3834d069e15a41e48a2c86430a7c065849701ea3ffc3df820b1fa210241bb8473064203bc9599299135218ec183848905a60ec493d4321a406032a113c0ef144d082e10580cb092e03d414f8fff0f7e3f44120822706420c1c3c8432181ea2c4c59042278f8214dc06580f50dd60d0c16782c724e20c6c60587aa8417032c24b80f5053e18f419082ad231a032c24b80f5053e3ffc3e187bb0c7a25d4314862d0c4e0234204831108e60bc483b912921da1a642c986a5060e082c2b48b030ea2202c6708226853f0a7c016838b019603bc1c58927132e120406580f509c22662240c49513510e2e1c5802d12cd0e2e1c58495146d0e2e065849701ea11cc20584ab124e289429e87c2853f28d41c58b6501ea032c81d8b4906ee125c1f890930a6e03bc3e089a722fe0a7a1f8c2d30c4e1bac3478ebd0a390e2e06584a5062203d43578b4906ee032c07a908908160fc44d3829f970a2d42065c29f146614c44d288ad116203d4248838b16c201dc01b8b471ff62c745708b6d16be2c3c65183091676032c5b1438b8a62269445688b107163fec7ac438b8a62269445688b11ff62c3c2448531134a22b44588b1d0a7e099412e8541055e0b9c7598481180a03647c5838b0ec514c62a185310a81150e51980f50a7e2d8458e8543161e0c242488b6306063d2c31e88150f76408415f83b10ec5150e58e80f5019e1da49088b628a7f2c7407a82d30d1e1bac1328ebd0aae2c3a298c0ed146514b66f0827d1dd9049e18181271e951246248829f16ad124651880f50a5a2d742488b0d019e0c1432180f10a822c6c81c80ef102a206418c8fe70e52452c0398ba304ba22dc3b1449189222d6c34790a08a5b12445ad80f10a47057c2a044918922148c07a80368a4703d458d852316ba34447a588151fce00b48468b59161a032c6518b388a472c6c07a8309212e2c3431384dfa11a323459644d5a506135470c81b51b7913560d681c71ce9115668681391c8d10fe72181391a11108e53c88051972329a20fc1471a2d107620e8d0f039635ea20ec1c7038a34521d8c30705290cee11d833a849707940f182a6814b034c3274089814a092c96e80890bfe2f621d6c64b01a62ea43e98b8e86eb021c7684355a5ba40cc0fc81fb054e3fea1a4c3491fc6031a151c2a306aa27844cd8a02867b074c278431b8d2a1a82126c649107508d66ee90fc814b0294361852c8317137c5f040a5811249e4052818b046a2a6c5484235814a062c04492cd153602245228531046a14b436f8a871526148c27490390a7a20520c5c18b014a02241269211046a4b3419d8523067a0dd454a8a4914ae482c18d437581120934052818b242208d4966833b0a460cf41788089049a18f423d8423096e44a451d8b2314a10cf62118a811532126423d84ab0f861eec52587d715190c6e207920d1515062e0528089031608d497b897683170c6c0528089049a08d4966833b0a4625a44bd897912fa25ac17889710c7e11ec0c5431b8dbe14b2052c0a50dd614b2052c089259a022419e83750636029490884a3011209345d28c79019e0c145f090390d36204c40b88190fe21ca4075809d00ea027c63082350676148c628807318ea068c6358809075a24fc2c781fb040217942f185690762075c3818e851c46393c28581450fc90c6e044831b067b08d497b431ba4220224126833d06ea0c6c20f858b0d4a0f245ce8b710c4e0d3423b92b31f7e11521bac0ef01490cf60529211011203bc03b82350676148c20e8bce863725544ab86210b161a941e491671dea003a052c0a50de214b2052d2110112093418880a51406282418d847b0b160f1c18c83e7092e0dd2052d21101120cf45068a05046a0cec0528523103227bc3e38403241a0c6219ed21121b2022411a833b0a46093419e847b087e26ec4d689b10932) (ReplayFast.packedGroup 6 0x36da103c10311ca25fc04480cb01fe04041509239040e341404383db10560f6487e840f11c10a861538089019603fc080823b110204246f78d9f051a22fc16282a0854f040c0828089019603fc72b8dd3054e0424184c23b11010be604480cb020603fc08282f91a3a0c2404480cb05d603fc16e8dd10672404c12343098112032c175810301fe041472b8db104da396c19c8d012026001a17cc08901960bac08180ff020a113417c8e571b6209d42338e6a85f3040c07f82a705ba37140d28dee854f03fc082911881cb0344337867d0fce039212bc00d05aa1224200425186e20214939424b8dd64862007c0890196003c1678f8b0482086206bcf850d49031e0068b76801f092c1908241001e031c1a1400f84820224065800f1f16113470786a4801f0034120808900a6003c09280d6818f463434e80c68497022406580ff02063912123c0071e15076e24489df03b3003484f86470db2099446786250d3e46043ab4189838a36da08cc00d001d035e0c890150311031e04480cb0d421a9496f8fa1066e43ca036c089019637b419a81ad1cb900360368119094a076c00681d9018e035c4868077048e23e206bc06d0232035c00680ed094a0764063884700ee20d4123c4170c5501b60ed806d001a076443b885d10d62164455887a8233076c06b811883b7076c11d81d909ae131431c86a1098a022407e84d70672342a0edc089019613147d1821881af134c262834901ae022401685ff0b1a0b3c12b40d7869201b400680c71846035c80981db04a212dc036800d03b221dc42e885910f6219443090850d360bdc80e40d783b20cec41986fa80db035c036800d03b2031c12386db04960d240ed825110ee21cc435886518461fbc430425183b200dc1c1424b81ae01b408c424783b239320edc1d912a6113c43740d783b22f2486d406d83b20fd2006c0d70d86031c86280d7001a01b40638b950233076c1df406d83b201b2006c0d7098a0034044920104863e8c64b40d78d86046406b892d222e239c065824705d6001a123cdb9018d035e26684db09ae131426980d7018e1b0c1238db903b224c436988f8848f031c26984c5011212cc20b824682331b0c26984d709b6133426281192026035a08cc3af0232405c4a741198d86076426984c5094a046404482478b1a1a8a0ecc0c709a6135c26d84cd098a0d2c1d8832b03b2035c4a786cf05f2257a0ecc24b03b209441238349069601e44a0891708f20c22125c1d9076224f20ecc32f0762238c19582a7048e07641a4834b09a61314006834112ae08f411b824b03de0bdc4a380cb0b1a36d21a0c2f9018d0cbe12882a70b1e091c0ec821106920d2c24b832f122624b41c6823d11110cbe239825106960c2481d891c84a30764123834904a2031a184c2a70b1e07641088247227e100c3e287f1250e0bbe11b80ca854f07641238e5301760a9a128c48520e202dc67e41d989b6091c1ba832b017e07641a080dd1d050766123834b03b2136c1fe832b0692134c262858d04a207541978e83242e0c3a0ecc2ef048e0c240ec832b1d060d0626d81fb06ea0a9a195c251048e0d241d8834b018e134c26b84db099a1314484890511f2035c480903b248a23d2177c2470612077426d84c506820bba191c323064a0cac76f432f898a0b541774309801a480418443239d320c8c74542518696091c1a484d3098a02242c6832f04a2095e07e8256865f0d2c123834909a61314044858d001a480419743b19066091a1a5c24706770d2c5cb80c6865f0224184c0cb098a3e8c226424789a6135c2629217048e022406582671f46068468e882310aa097442c4247818e485c7db82f9048e24443728956848f00341df8247119a03c49264247877e091c1df82df105a03bc4714257819603d41258dca835706ac0ec80ca83b7076c123c81f01e621ba0edc6e51245057e19480068233134c26b84db099a131419740f583b6091c065c25701960cec077899904ae057c065833b01de26a408c89ab01e2150407a90970612189c26f89968677095c08c80cb12ce28e4079866882bf095c08c80cb02be259c51c80f30a45057e12b8119019603c4077854102be26aa12bc0cb04ae1504078811901ea213c51c833b146e277c36c8a25055e0ec4513826501ba350a1d8c77b044d0cee19d849101961e7c29b87fd0c62095c2a080f101ea01540298a2b101a1d8a19dc2570a82124406580f521120f9c078884f06ea030212bc4912422095c08c863107e22da212bc02d02323de49088b671176032c248849701ea424c29b87c1241a3ffc1fb8b4107c62d52113c375017d046624881190a820cec12b8227019611cc07a8bd3146d0cee1138a2684af089c51381190a82032c079822709122144427896704ae28941668baa84af04642a082e701ea3732113c1190a8203c4065420b8c7a408a08cc11904ae082c065822701de2672113c119044e082c1d88b3f06763d621d8c11904ae082c06580f5053e2c6219dc20b023200b459e82270196014c3b188850d1e2cfa08cc257044e032c07a90bd19461d8c08c8fd501de26a431e82bf213104661138ca304ae032c91882270d1e42f43b18ca304ae032c4428118853f4acc40985370f3d095e0658473092e03d412b8967053e28d420784ab0f8214dc0658473092e0cec1d88a36853f)) (q (ReplayFast.packedGroup 6 0x69e0df8d49034e34da0dfc1bf03663922230c5551eb64a121e5c3270795116e0a191c688b3001c795400d801a14d2228c00d226d113e0068458889b003495b4435801a2efa217c00d208d109e0068bd8838700340e14417801a336a204c00d1c3d0a260068288880300347f243fd801a2a721fdc00d20850fd6006918487e7003460243f1801a44b21f7c00d25510f8e006881c87bf003497443db801a42521ecc00d119d0efe0068662877b00347f943b1801a3fea1c1c00d1f710d960069018869700347aa4349801a3d4a1a2c00d09b90d0696185a68677086c7368d47038a36f219ac53721010cc60e58de71b4a050c6554137838e0cc4673813719790cc60a781391c61085610a81c7191e053c6ae42159906345c0a18d1e831708540c541b5836a38440d68e72836b071c0da8db6850b0a145e3852b17c90cbe0448f8a8657051468b4321864205446a943219b3e05146ef41c18be207040e381cb1a4d0c26543807718d50be67408e8d04fa370217ac2b1057e2e02170cde31df109e60e381cb1a3d09de6e8852d04f209dc70242d98f422fc460383f318290a865cd90b113a50a1e2448690846b0cdc0448235019509ae6dd81c51a8908d611a821b843606b422d421b9bfa06cc6984149829237f469881cb1c31052610d81491e55086e0e3821a846b0cdc10880890196351c6de81c511a1086e0e28d74838338340e28d70837b0df46ca4173838206f40b983ef07f2313a0b9c173038327d40e083f707f627aa0e0c9f513ce103c62141bd98be086c2028c44814312c42768234805b00341a28fb8801700b400580a110b504162c180ca8143002c016826b037a242c05088ff11b20704460825d01fe04141508287121e0c3c34d84af1baa0b8413d83de8543230406788d90382097408180ff020a0bac06582a1121e0c3c32182d904ee09f43a0828e854313642638aa90eea427a143c4a5020a1b64235426b801600b40de8b731215070617883031552243a0dec65909b2131c31c800b005a02840de8659041a1b1c48792ed01962364361847b155a23fc25b863121722304159875a837b00b4005885b014200dc0de400b838209ac016810500160a1c15086e716e6215c92682f304ba3b2c1b2830e858b4bb406542a1850e21d4143885703820a8436d828704d613642638105058a18e476a825d25b2214a162c63110d10a8615e828704d6215c43c863d246620543dd902110d10a3697682e901950a1e07880a083830704143826b01420a3417380f110f221c4162881b0ef20bd415782bd05410bd6198923f04224b7406542c5a0e640e4150c87516e6214a146c2f505ee21e2143c1c105420a3426c84c70c72028417380f1020a002c4348631050e493412e8ec2851b0a8414680a085432aa484f84d9098e1dd436c878904d6040c07f8e1b019509ae05086d504d60a36078887484d71b3c36b80f110f20d9443841c1814203c442b40a18382028413588cb050f0c343298101020a034c155426b83820a844a8828d05f2040c07f826b019630d4003892900ee21b2135c1c1005a238412e828705420a3413580ff020a0c24162888b05ae10d2184c1c111c20974082810301fe36fa162c95111c20bcc135823f129a1b4c91f87730ebe423443642a183820284470828d05f2041436c8cbf04ba11aa146c02d1206070680580a185420284361828c814300b405082070542070416242c38c0603d20e0c85b0422070447b8fb71216120c315862f085e10a447d8907092623c20e0c0771f6e242a050c20705420b0c16282110382404c37488750142215a0e0c2a1178a0a847db82a10c560a8416282c3040e08440768309084a464c86b895911d224bc49b86cd0382250a184c8451056028636482e701410b1616288d7005a243c08288ed058f0c3c13042c5805a0a8443c890f20262dcc3618961006e03b442442c3805a0b0c48788ed05ea21e2161c02d05862364181885a85870bf417b8856854300b44818955058a00b4481826b12aa081c10882c705f20a841618b4506610b0e48182f9000d0a860168903040e08444aa82f905860a8217cc2e711c10a86163826b06621dcc7e882a0858f1a6c47042a1a45e0a82135c2af04d6232a162c2fd10d90b0e36482a1997e2542146c28d0d4109ae15e8b7312a1081e08180ff25ba075e87980ca834b075c22680ca805b00b407f8105040e0ccc137828d0112032c1038333066e069408180ff020a09ac68e428d89b2131c7db863884d7040c07f81b8840f0224065810301fe43ca0dcc26b04e236bc0d98d1e834b0224065810301fe04140038dfd1d8a39b470d826d034a0ccc19a402d837200b417c8a9b11c100b637780890196040c08284a5005a0bac0038d00805b00b425286ef0112032c08180ff000e39b410384d4805b040c082802d1056022406580ff051a0a842c088dd1a3a0194153c2711a310a8608180ff01e90a360818089019603fc10382430899081e016882b0112032c07f858111ba0864202860322dd06e64bf8089019603fc17c88ed11ca081c0dc81b3035a0a341358a9b11c21b2c10c8d310672347a146c0890196040c07f81051a3906e604480cb020603fc082828d1b5a06e408483091c910a36472810301fe040426784c704d609c46d78db31b2e0a3445f82c3058e2204474854f0a52) (q (ReplayFast.packedGroup 6 0x7766e581dc8a6b159c1e34531a1e6180407a452d83561d74879450186f20dfc66281ad194909fe280827e8a4b008439b8c5a8a47192c14344ed8e161c5417d44b78046246a035c0ab00d512b61ec830e891703640708fb088530b5c06e818c87ff0ffc5f843f38c463dea155c65305550e2e92a844686c70d8c4e9840700110d8e202840313a9014e02983f2867b190c067838b10290c0e36583f715da12b215cc491011109fe27d861084b713941be82b88497096c125812900da2a6c19e800f032a03bc5058a0906320a7c4e2424b84b63b4c12d819515360cf403688071536022400d82eb17ca2c8c5ed406d84b62a6c19e86eb05a61a3c125833f100e0c6c10882d30dd6022411d81e1065e3d8c03682eb05622b0212dc303067a09fc1b189d5085200dc60d825b046d10a613f8a6486c70c0c004827f01de2992181c27f183a12947db90130c56120c53281a918361b0c1f38827181e18bc214847718122fcc1b18b7917723d2c40988170a6e1e74965848b210509fe13f84a5060606a2163c6450c920d24352427f84fe12dc16342f79ae6046213fd01304fe0bda25bc0f100110bde809801a84ff08dc19e800904fe0bdc07882e714a90bde5ff86af183509fe23084d8846f0cf40048489001608dc17b8b8f01a60b3431a827e88c30bb41758bb884ff1a8c13f834a85ef118417b84610a4a1184154880688c3201c5dc825d08c20c6c8904237846e1a8a154c2e71b9908de004833d046e1494004833d046e0aa417bc0f114a90aa62918009067a08dc17b82e701e22a2453e903b14e60aa418790ff1d950aa61668b2b143e0aec7724237896e2ffc6078c1d00161224291903b0c4a2fcc1548627046e1d743d542a988e62ee422987a50a6e3f443e09039241a201c20282a913a90cf600484ed067a3074292c0f1152d148e1328f85171d13b60448aa509c3001c26fc2eb03150cf6004833d0d9e2ee477d86c3000e0bac230c489120e1a8435181190c6a0d240688373162d0e2e3c2836107150cf600486c7000e2a9404482eb17c9068e0d184608433068c10c40cb867a032a11bc2370195117e22f80ca86a30d4406540898112032a10bc1a3042d0c7e18f80ca82d7068c0b544dda36e032a0e1c1c30195136e0d18d9889b3445c06544d783464b7a26ac1a31f2d134e0d19270899f068c84544cd83464ae2262c1a3243d12ce0d189b28223068c08844afa216032a255c1a32201128e0d192e687bf0f7c06544a183464a1224ac1a323f9124e0d19200891b068c8a24451834643c2227d0ef0195044e0d1811286930d2406543ad8af6032a0e9c1d301950d560d18fa2839b073406540fd834603f2127c24f019508e611c80ca8683161406541a1834606820eec1dd01950ca62c480ca821b043406541d583aa032a124c249019508ce11980ca860703b4094901285fb220c06542478b16032a101c451019506a6004901700123edc0ca81a913aa282c50489c5246620543dd8891063106a600481951eda464c0d48c7b187e31542508be50d3618ac2128c6f18ca112424d85248353404c01b8128832b2a6c0044127800e3b92004ca8f024e2f7c004808901960bac00d4187800e39b2093c127189e002436186eb1e99049e004808901962f7c1758007030e25fc5478c770606091c3758c75024e0654748833904760cbc6e841958352357a0c3c0090112032c5ef82eb000e0bc4101801b0dd61b7c63a8c771e96204c3b582fd03ae06540c341d78112075a17ec0890681080e004808901962f7c175833700350026547820318ee253400482fd075a0d5217ec2fd065230521d6c495182900261018c770012032c35088830d860eb217ec20318ee00240658007151e0bf43508883075b1b6425142fd840631dc4a682fd06ab0f6463a42fd89262a3c00380368553122406982cd24a20eb211bc589089d080e5ef8203100e2a3c16f8c1484072a3c60a8bdf05ce001c2468a8f0552305400480cb040603b47ac8a03046e0d52101c0d304062a3a154cc1517be0b9c06982fd0d52091c58a86fb059a0aa46e88ed705762bdc0b28b9e875b21f41d64203982a4424101448d892a31d2004c493182a0bb40038a8f091a068c4a6800918ea095c1668af711523e2c15d8dde8927124c60a448d891a2a3a251cc7500ee313a246c807019e30542518c75056e18fc5ef82e91ea2154c3b0848d0a6e31a423b90828947201c5ef8c15129a0b7c0ed8c76892b03b40048a028927080c54742e5986a032a12dc6e90dd604a460a92ab0dd61ba460a8c0f092e11cc22486d9183a002c09486c305ca201c182825b17710b96005828387623d6212dc4a30c8640e494c881907ce0f3c08c9125181104a60948a6504b61bc4547425b8252299436186df0dd62a5c54a800f12f22a2424b863d0c6243748448829057e0f9c20583f90a42287c53988c7150904a652a82c720162a3c438849312f22a2424b86d9152a11ec36182bd05ce18c4172828308a64224837880704b614dc1f3863b0ffa199429083b102323e4c7b482c90251124e163900b01e62a3a163ca9706221aa424986fb151e21c408c8495100e0c4452a8265058d125624482cd1ae603cc4bc449395121ba43618a95057a28043fd8fd124662952248c1a31f4112060d18ebc88d71bac8f74467811206820dfc5151bd1) (ReplayFast.packedGroup 6 0x263204dc1e10472073c1218245020e05240ef81e5061608fc04d81c10c120674038821b206e08ec2a0898c8137041c11c8149000e078c10a81e106160914121809b041706547ef89d88137026c04a8151991e071c641410783be078c0f2830b048a08e4121860b0c02181c0e083e1042a123c195814501ba082c656810707a207144e781cb0136320a0a2c48f036a0c840a281511b4a072c168430b84720c54300830b0c0617b4122823f07c20bb40038d6d1bfa3cb478f8d8f012a04241e8898a8617078c0c38007061607b40c54315847203d40f281e103c6073c18581490c1607041f083e7078e03d40f18239042a091412186ad01ea07840f18239042a073c12280e9013e25cc1f5897686170c54003421b832a27620cec603043501c60ce8243047e01c418586e705ad0c2e25f84c3098e0fec260841705ad0c1e0598db4833b0674121823f05ae01c2144c37324e5041e0e3810703be10fc0d8c153027632f2083c1c7035a041c0d88153199506760ce823f047203f41d4830705da0a2408483a9048a08fc185833e860f090c11f83a9048a0c1c11c823f01fa090c00583850c06182c3bd86a7016612b40e743858dce08e411f80fd033a01c400584c9070a17f420486a6870b002c2648489085e037424584228513001c6f9860b1bf9067611f823901fa0674144432b848a090c11f8acf130a0fe42058acb24b22b1a144c3e7048a08e411f86e72002001c6fe810905120cac19fc98f01e22592195c3e720020c2e11f82f581e61bfa144c3e720020c2a0cec24304720bac1768245051206744de428987ce40045db419d8dce10141fc8fcf17f213440ce41cf8ad2073c0e581c71a45073e30b8dee81bf037c3f34071801608e411f82f500e21b9c26981b500e215dc14441b383663d02038c2f5048a08e41218bc507de0cfc059830f1dae0cac77586011dde01c40e780651ab50cfe1f782f50472090c2c080b3061e3b5c775832b8396356a17ac243047e0bd2185c23f04860914183c59913090bd62ab82f505760af41578ab685eb0bd456982b315650b461958d28854f28f40778b7c847730640778a68846b38546d481471961086e07a81e11f91082e6e38153027632da0e2cda51c22051c65541b9a4ae082a0cad017032a1b3c00382e7138506563548195202e0b44038882f0aba06544d7896d0d52405c038882f05a20efc4c282b1137a221c2a9419581121b0c8098aa5000e0bac4e386c713850406050857901120404252846725ee49fc0ca823b0661065611a8089031207bc0ca85c504d5040690881010d3a02842bc808903721fcc1a181a1030e137c2bd41b982021a74050857901120d0c0d0857b1ef606e468e41b38a7206cc2b0418b883a36cc0e28384820302842bc8089020206840ea4101814a1a82050c101014214b404440a1814a022424080a50112090c35084fd0b82028437b91228143090404480a5030e15ec12186a109fa13347c28d1d094602840c584a91a7e111c22183690436094c2b1421b8112090c05286a109fa1334050857b030e3e1468e818b095234fc5fd84db03da0cfc0c1856e83170224052818704d600242e285cb031234fc223839d054e062c17589c2831707140518c9a814315f4052808904360904121830b060e07bc0f684ab04ce028468e857b05b6062a2bec0a50112086c19f841d048608ec25584db12fe3dec3508d1d09fa15bc16e84cd0312062c13585c5094a065220ec0e303660e160718d3d035a348a135c38504d606cc2be4187843610746de81c5030d15f60d68d2c8af7029400d4575995206b4664456f8d02496a0c5caa5031515b608c84890a2d14e629c8d588ad3380c6b781c51e0d1476044846988a21a92231c3e702e63d7415140a58de2029219ccabf00122b8c203898e866f078c07a40a5814a0ce4005856307ce09041218aaf0545040626b8088814b022419c823b08c6123408083370d3a029428e446388c611a2235cedf028a38ea234c0f50672022423581030ac605aa232c46508d200ca2b1cef5023111ae37880f503c60794120824301122fec0e041018202118e044823b021d0406080827983be03d20adcf2119e2056c76f410184f2009e013810084f308ec235827903d219b40ef823b04820cdc19c8089091a038c344896501d2139a13cc23b0482118c868846304f208ec12082430112158c24184891ed20bac14289828ac70ce411d88bd065e1a7428e446386723bd4080c101023109e611d827908d60ce40ef823b011206240898af3244d09e60ef823b04860224639848d031106d613c8ec08313118c0c481b3036915866d78d39038a396a2a2c4fd099d14fe22089dd038106d60d68d28836306d40d842c38586075213cc2791aba07146f345399a7206b468f441d8436351a198cfb70662155209bc137094d0cc67b6847f200e2aea0c4c1891a81085620e8640826f085409b833089a315147e78ba0879f1a8431a86370a7e127c29c42ff85fe1274321903925320f3c40c44c9899213422aec2cd0aad156614081188aaf122437382890eca1346268853e8aa71b9c25743b98dc20ee214fc6c7053d082e364820a8a9f1b0c35e454382ea0cba12dc01504b50fa61f487fe84a3011c12841d5a1e607520b5c4d702d50a76362829c89bb022426e45418d5632b229fc3fb0d45))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4490a8f9c865b043409985bd065a0af4795828b1e420d6c73e43f382f60c8a1eccf2104b60d4c78843d3a01211621adc37706fa0d6c788406f9e2201bc793431f84aa3a642de808d026608c43a887d9201e485418f8f1107a618142fa80b91e423c9c678837d18650f4e6b38f1901920edc0bf8beb06f23c821d9c13f055f07d471d428b826616f42f7817d02ce3c9c76f8e3b0e8a0084157876e827b04f414588fc8753440c350905f0a8a045a1c2c45109ae075219ec6c3000e0e0c19e84ae87071b0c35086c30d46242c00384fd1e8e448c1a2833d09b10d161d886c30d461704113433d85d62eea195c07103b90b4e16982d504dd0c961b284708643127c200913506890c56343925b01e90c2e54d800c860f07f43cb40818986132c2a8407f80fe001404042db85b602940ee82db0a390bfe1a983a285f73a6479085c91e4d0b6e052808909ae14b2168c2db1a690b265a18610855747ac17d429f9ffe44fc535429d859a148a14dc40307fd0a660ef8d248303060413742959446284a144c05d00f50a063038183157509f683e83b2837f059c0df42098afe1e9c3cf40538c0e1a1c1e940338066014c0ba823300160f648918145034203d20a2c4fd0d3a0ff41b292a680a700cc00583d905ae0364329830d25023e14155403380160f64019819905ae0514550403384121a740d582090d3a002c1ec827d006607e40fe93151bca18e487084f7085100ce00583d904121a7436d86dd0d8609f400580dd01b2014c054811900660c64140926b155e04ac7a39089045909f613e81dc847307e40fe86c08413002c1ec8aa101c212c406c80dd0d460fbc27e912300360ff41b286b908e208242dc82050a5a091c08c931f226608e44ee80a903763abc192819c84fb058c0cc42738e7a1c8c8e4426f80e22aea122c48905aa146a11fc6c30b7a404c77d412d9cd606bc6b540d7a2461704351400d801a035c09680dd0016089e1778226825b120c06b8fed1eda40fc80590130c5610940068fb70d86129406e800b0232124410c80bb047e04b426b854d031205ac164829b0e0e3da403b83d7050a0bac2f9416b861e05aa096c6a501ea448c0d040d781ae04b40c5c4910431035e096800d090640fc315900b01ae062c06c800b023208e414c830e8317283c12383c91f32077206bc12d0c56062c06b845f048e0f2206bd00b01ae02cc069800b090640fc3158245031604b40ee418b81ae002c241903f0c5609bc08c823903160034805835f059202ca0c5c483001a03647db82730d49035e0068483207e3edc315818b01fe036408c827d04de08e406b8273897a4382137ca0f048e3e641e440d781fe046400680dd13a2120c81f862b0e0608e41d28441050204b48058483207e092c7db84a506be09bc06b8e911cf209cc753427d825a003406e900b0296036a137c22304dd062e096818b03b909be11289931312334c4b2418b8016120c81f862b048e062c069824587be046411c8470831700347db82d704ca04cc12390130d3a002c096800d090640fc315811901ba4a9400e814b050211041bb824504de37bc80f8f00825b0034241903f1f6e18ac096800b0316091c08c80d9047211c41ef823305ad09be1378e0504e63752137c27d04e23b220c5c483207e0034096900b15761d74164830f09ae05ae05980e38316038a096c6a5001a05ac0058fb705ae09bc096811884df3edc241903f02d618ac00682d701a609bc019c00b01ba0464019926b1e7a08e2137c16b03c603d40cc86a4848b09146508caf04e6327a122c24519be09f466c424584e209d467a416b801a402c164817502d608cc0f681e3060d05ae006800b02ea05a40c08245046611b4241903f0c56046407a823924d605aa122c00d001605a40c0816fa4e60462006c00b0232120c81f800b048a0bdc006851715761a940e9816e801b002c809869d0232158c0068f6b079100360058245090640fc17b800d0ac618ac1fa8571023208e4220826f03ca0f92137c00d0332404c34e80f4801b002c0064245a026091434e84830232077428b81988447088411180da848b09140b7c26f04ca0fcc3f5816e848b1a94006835e848703fc08181a4847f122c144423986e24c7c2204125809a0494164889d052a07b4232421b976e03bc526419d92da26bc0ce821b01b620bc4de83ef13ae274c4ea8dd90631086e80580da83b315941b2419d905e036c24481d881b7067412180da833b067418c4131889a4afc08c40db826227644eb89d50472274c10d882f01b60c6484490dd05420ab42b142398c560f9c11c4131939a04c44eb89d90c7a086c4e98363093211ec11f424393ae2f144e9896d13b226f414f8318847f25b494c89bc8263129410d8fb7026108e6241862f141e273c14e89ca84171a8c2b28382833b26f47db89d308e6125c2248149135e25b44ec869b04360c04321880f07ce40e424e82ff067a273a0a4c64b0fd63d620a2c69d03b9045e36e86a280e308fc11c810f00e1041e26081a08117022c8f2811680e301c4315860b2025027e3058601038101c611c8243061601c407a86031a7e14c40c380070952026e1758bb680e301c42b381a1047101c608381e303c20c2c12282390486052410a80710416027c0e04071848608e404d80dd020e05240ef823f0c1206740a28071206e) (ReplayFast.packedGroup 6 0x10c00a83771f323c42037c0a31acd01ae00b81771ace003c085826f01fe01ac6c68025023101ae02f80171f0602443a487190031016e00b800f0266016c6c6806b00de042c1378d67039a01747338f830e921c6403f8f1901220066033800300320ebc8d08f1080ff3e0c3a4871900ba0f4404a806700022b9a037c06b002e01bc03f81cd1ccd01fe00b806b00b636340378cf10556359a037c133001e09bc2a180fd09f6056a035ce99002e01ac678807f1dbe055c037407f82d201ae74c801702aa056476f89d11e41016e02d8cf100d63a641d981aa80d7005c02d8cf100d613ec0f48e3b02860f5476f406b80b633c4790814700fd016e00b80f903d2359c00b80e701f204cc007810b04de0734733805f1e32009402d91bf0e921c6406e846b1e420e647888019076e01aa07cce99035607d471d814100dd039e0078133004a016c1ce8f2101ce3a640d58141055d039e0f48133001e009402d839d1e4203742354017802e0cdc0ee407f83d238ea03ec1f91e0d005e6c68df71ace077407a807d002e33c400f808f00ba07840ef8f0701ce38ea00bc1dd002e182407a839d030a4bbc0408da704ce03742cb8ede802f03d40ee8df71e4204ec03f8f111e42359c07a81dd002e33c41be90310e120c9c8dd813e802f03d40ee81df1bee3c846b3801703ba003c71d91bb0e721cbc7d4810b03023b7c70b8f850b2d01fe790807f01f205a606e8cf081f337dc0ee800f02a603e4384870b064e1cbc8dd8da11c7605a4088c26f0217029454d845881f337dc0a98d67011e007c00b803f06ee003c02e80f91c7646ec25b8739079a1cbc38a8da10656042c29f40f981ea077c0ee407f9e42359c07a81dd00fe33c409f808f1b2a385c061c37722cd01fe1ca91671c2d01f66c68d670b1e3c6404a83d100fa27f403f40b787c2262a03fc00f07c201c44fb407d80fe33c46c68d671e3202541e8801700ba077c71d8023018601f203fcd8d1e32359c04a805d1e3201fc09c813e80ff3634009813e801f003c0888cf0804f007c07492bb01f1003e00780bd1e3201fc05b80f5004e36346b3805d011a064471d801303ca3c9a0c8c00f016e09e203fc07f1e4202dc07a8df7001e04ee09d813f83be38ea03fcd67016e37dc00b80f5004e363402e800f011a07940f08f271e0e044467880bd1e3203a41e8807f01871c7c38a8069075e0edc0614111804e363405b80f5001e077c71d802303c23c1c0f28f271bee359c02e808d01cf04e413991c6816f003c177823d021d004e011891e801f077474c800f1c76004c09f814119e201be66a8f208027009c6c68e99016e3c9c00991bb064e1d3407385cf0b9a0bec78c8f2b0222359c037849525de1f2c3438322822305fc03740e7804e363405b8f2723760c9c3a6850d1d3202343de822f01ce04440c883f319e1064674c80271b1a02dc793808d0a1a0f643de4111804e125405f40e7804e363405b8f271d320234286810f0f79003e74c8013035607cc78381110322039c007831d15a1039e01380e68323359c0138d8d1d3202dc79380130b9e0bec78c816709f63a3c1bb839d19e203f42769030822304cc74c801302223a3c790815902ae33c406e8ede82233a640098111086e116402a8cf102b205547908edf0d0e06fa088c027018902e6403837f1cfa0adc8d9822e816f02dc05c8e3a816f02dc0ee40c3a2ea3c4205bc027017e33540d58f211d32009c6c68b310e7a1c8c011808d1ace017403d80e903f63c1a037c0bf004f009c1218426804f078c6b380b719e2023407a82ef047a07a40898e3b1e2206f426a8f208027004c0388e988027084403780270186004a037c06f1e22009c678808d0876064422c8f210c1617d41be84e51d323c9c0ac8e552379030e0d581f50185009e0138012817307dc0d5401380263c44037c07100de09a40ee40139c76004c67881111e4202e405b80bd1ace36344c38f1881733c840098cf11d3208c46c680b9059206aa118c14109ca142c2de808d00462cc475d82590e7a1cfc18887230f7214cc1bc8f190876001c6b38037051104461958e3b002633546784005a33a08ac00284b90ea1004e03785bd011a004c09f8139028e3a646fb8f21049e181c3048111022611646b38f191e523c4425283b709de104a009c06f201e004c118837704aa3c447ce828b1e420dfc78c843b08b2182c0ee428ba01e1fe212ac5bd011a096c1bd8f2103223c62009c01500260952118c02100de16f4046803f0e221ee41188f2104b6270412acf1104d237da118c08d07a617bc3038f270a4a3a62037c25500de0772086c31d1e0d01be2de808d021a08c4678828b1e4201bc0b183d91c750a2e1188cf104aa06ac6b38e990266403c046854902ce3e7471d8f1103223c64061837b03fa14bc79389f10e11064621d860508b101be1188cf104aa06ac74c900f0a4206440fa8d8d018610ec21c84591f3a0c1c037423184aa06ac74c85bd011a05940bf817b1c763c841918ebb1b1a07f405c8610821b09540d58d671d3216f4044810d19e205940bf817b1c763c842198d8d0fee0c8c18f410d821a09546b38e990266403c2de808d065a08c43a8870d06b63c842a4816705163e7471d84591e2214bc21d837b1e310d6e1ad8042865b095474c900f0b7a02341968edf02fa058c7908e3b04b6)) (q (ReplayFast.packedGroup 6 0x1b0c030859b00163bec11b82cd04460c6c75586250ba20d2418780b31d49019e00786c300c2166c77d8519046e088c75685c51d5501868568ffc80b7001c1768043801e001c23082eb177a1b2c5db403b8d8600ce350800f006500be36186a3075a002c35084fd06ca1aec007800b095a0cf2012c4c1241d003e15c800f0112075c26b8024801f02240528481014a1a8c04480a109ae003a012c2b903b9005e07889c2800b005c011800f000a002c172919301ea160477d8489023200946b940178046003c002800b05ca005c8c985310df600bc343868505ed00be01180f50af2464c0078017000a0b9429886fb0016161c200869d050e008c8c9800f002e00141728531004a1bea013c14d08ae0a52012c2cd02d5008e172800f03aa09bc002800b023204940b5401786760b92007c017001e09040ea4017834a0294351400fa23a2a6c00282e503aa02940c3810105a61382002c00512fe4b5c63681d506660402002c1d5001e001400b800500160ec408c85631dee138c55780bb250249ca00bc23d0ef60b5a002c2e50016005c1378183001e0464132802301ea15e42c3814520ce10d477380e10009008e3268651069603d200bc77b002e003c0118f4717320af415982a6804706cc17240198016076a00bc00b022e436c2bc8144802b001c368809a80271b741d480cc801f0c34329928105ca003c11e877b26024c542da865b154231c463680e3062a0624008929b1ed200dc07483d709ce0bac142401180160462007c2e51a0609ba002c37308e200bc28f4003804611ba000c01100020c440064001800a0044001800f00021be406d4001800a00042d68f26800b0004793800503f607bc0d540058022045c00884a5000606a47838013001e001454d80da800b0c4411f800480273edc0084005800a3caa008c45905b6116400180011e4e003c00880051e0e07bc102820103f63a641918d8d1c76399c0d280131f3616f42fa85ef1e323c8459881410a16466c39e8f330e1e03c4584821702f633c2009c0011e4e116400880051e0e07bc191867d0d49001618e8e990006000479381f103d607946c68e3b1cce03a40118061000a01ec390871f0e023e943e6819709760bcc090401188b2000c0008f27001e036c35b8f0712da03a46c681f103fa06aa002c0011e4e003c0f88d8d03ca399c03081eb1c76008c137813300063ccc03d850b0e423c8438082810021000e0018e99000a000479381fd000606aa008c11b1dbd001604e8d8c8007000c6c6800103e23c9a001c0911acd000600a8f190002009400180b119e100060028001002e003c00981610021004e00c80131d3100660028001002a3c6402d80170b1e003c3088613092a059c67881131ace17e41718f108027005478c85cf000a016c00b800f132205940b18167024633c476f80b91e41001600a8f1900b638ec0028e990b9e009400c8cf10e0a04340098e3b000a00ea009ce3b000a009400a8f1900b63634009805d1acd006671d8005004a006474c80151e32173c0008017092a05ec7908edf004e3c1c01d806b1b1900ee0fc81aa804f0c5c09e40259d32005405a4019800a3a6400a8f19003202b46b34019802e000400a8f19000a3a642e7805b0b1e003c4c8827f01f90016000800f000a0046021826e800b000400b8005000633c400a8f1902f23d241ec4005800633c400a87de8007000400b800f00cd000600a8f191ace02ac00c8001004a38ea000c017000a33c46b380151e32016c0078001039a05dc73383cb0e26000c038862b075e0ce2000cd67002a3c6402d8e990b9e08ac3a8874f0e021c548dc8001129500166b380151e32016c00b8011004e38ec01d8e990b9e1494002837706f60ebc7ce8f108077005c0e6803b1ccd009e00c8025804a07a474c4025803208440fa81aa8033359c00a8f1900b6005c2c7800f1b1a01741e88095096e38ec00c8cf1003e2b9c73381cd1d32173c0cd8e59058100660b280b6802b009400c8cf1002a3a6402d800f015e01bc013833f1309009e02d83e7002a0064012806f00fa33c474c80af004d01f60038cf11d3202bc007832313a60c640ce90891eb2275a037c0250019009e00b858f02fa058c79082fb1c76316c12d83271e221d3428383550455009600c8cf1002a3a6402d800f05b602bc7958343242206541678994803300540d58027004a38ec06e8018804b005c6b380151d32016c2c7800f02ca43443ed8377072a3c8417d8f1109ca46f43dc8755171607d46c64019804e359c00a8e9900de1ce438a80251b1a024c02e8018804b005400b802700de0c9c3a68e991dbe016c2c7800f004a07e4783831704520bec0bf91ec80df3a642868edf00b637ac8dd8f0703f23632013c017002a3a6424a8f210a12009c0bd81651dbe38ec0358d8d00de3ca432f87d5064e37ac03e406f88a2005a035c01716621cfc3dc865f08a23ca2013c10f002d005600b800f002a07340138cf100cf05dc08840278216005c00a81df1c7600840e6805b001e09bc0ba81791dbe3c840f181e108b63634783873d012e009c3878920802b005473340198032005a00ac06b19e201bc00a806b19e2157c007804304de359c008805f1f3e019a021c32f002d00ee02d88c300be359a00ac01700d633c402d817902c2047471d8021023e1cf4387806f0076) (q (ReplayFast.packedGroup 6 0x3c137411d801e297208dc00f17fd044e0078bfc8223003c47b410f801e26f2086c00f13a5042e00789cc8213003c5d94105801e297a080c00f139d03e60078c1281cf003c5da40e1801e2dea06cc00f1819032e0078c108173003c50a40b7801e2b3205ac00f177502c60078bb0815f003c5db40ad801e2362055c00f0df50296007890e8147003c53340a1801e298a04dc00f14c902560078a3c8127003c5304089801e293203fc00f061d01f60078c1a80eb003c60b406f801e3062035c00f16f9019e24785f300ce071c0d840678be6123c0e281cb083e320a030c2c31a7d015602a800c80b711cc826405987d2291c2df87f4808b003c7a3401d8d8612bc00a401380b2003602d885f00c20fbc02d8a7300b6293c006801300b625bc00e900b00c10036030804500260b9c02d8a6f001a018400c8a7508f61294009806705e6006c15a8a17047a099412e863104c23b0c73b86b70b85019e02d800d147d0116805804480c30184033400d80c20034033ca7700b7004c185805a801b2044009815f008a03cc078896f14de277c24b847314ea18c4033920d053e0fdc5c2800c80cf112c3e0406180c20c2c022406180ce004c252806114ea003c52786a900260524132830f04c228fa033c0f10025007607980448027003c185804500262fd452d80ef139600dc003801507360b141758bae8027003c00e830b008a23c437383b917ee296c07783bf0aae15744e58013055a12bc4438bae803b003c52d800f0616011447880ef139600741418b74803b003c0358bf3002a011403387c10a6e003c5f78497089207447e8849d11e623bc0ed8a5b02322fdc067801d0c860c147e586b308a61ebc18186970d32164c319836680d71efc033c00f17e600540228bef241a0b641508b851855018602280f108f629bc0dc8a4e80b703c4022cbc3001e016c0048a71008a30f45f8891901da278442681db1875016e0228c3d12320fba022ca71001e01144f08bf100b6435c61d405b801e2fc402289e112320b7c1418b88808b003c5f880ed14e100360078045001a30ba022ca6d001e03c45f640438086154c087855300e21a841c281dc8087002c02180450bd601c41e740458016010c2d485a5082d010e2a380710016183c021905916521d0c2a385770c6a0c82021c0710a8e183c02280430d061a82022c00b0c8a19241fd404380e2151c307868b070a01c42a381050c1d00ee34388c88027003c0218013001a2df2009c00f00860c2c5b888cb008a02cc1878013007600dc5d2848907620b9c0198f0b19d21a1c33a8f05028e38cc245925c808b003c0098043001a003c00c80371749004e3618043008a016c35080610026033462e82ef03f606640ea4061800e00541468b7080b7003c11f880720be057a022cfb7000e0b9c5b8404381e2003c5b5800f008603c44604043801e010c18780b3007601141758109021e37ba022c3b1044d010e00784a50032010c3618007002a1a8c162926305d223041de4043801e00dc0788b808077003c01d8ab5156603c4508403b9422003c559803b13023edc82f8ab7109a201a01dc00f01da2aca019c2e705763b5a018c477037100b600784d9048e0f2426e83c724fa1bea00ac6c3002a1364350802d08a20012016c00f0d8600b477d80151c561a8c2bc802f06ca1ae40fd86ba805f03fc0818004805b005436184d90d86005402d8aa9213e1a8c0fd875d000900560af800f00620054016802f041a1b0c0198562805f1b0c01686a10d4613f4018909f0c6a133c0058203007613ca016c0430016003c36180311df600b43504015801e00c400a8efb12061b0c8b88043005b18d4101853b09e60dac1294015801e298c361802d005e005460386a10d4613f4481856515422df460b8bb71f8a01d41a289d2802b003c0168c170012240c00a402f801e00b436186a317fa00244818031000e0da42dc854f0d724c4c0e1864d176e135c5ea83e504ce06ec0f681a700ca0874168402d801e1b0c35086a309fa240c01886591552427c1058565099e13cc0168297005d00c6007806102be0e0c00786c300621a8c35084fd00c2084c022835902be0834368820f14ca03bc08c80d713aa011c0e1803b04fa09241c78b8d1de50116007800902be018460b80310d86084c0228c0c802b003c36186a3002a070a022c00f0d42189c5f8852708fa2ff414d834f008a11d41ac8f37180e1ea43c6838106c216e4033406180621b0c01d800b0d42427c244824d041500c68b8800f1df61b0c018805b001618d412282028063003c005805b1df61b0c0188061087a01ac3508635040619241b785b70a3d01ae36190ad04be01842a8851300cf10f41c583e480c3003c3618efb00b6166c018806100ce42b42a8800b22e219fc8f0406780ce032c21186a300160eb419484010dd9019e46f86fc80c3003c018859b00b63bec36182a30256018417784190a210186856855104be144c1ee4031801e002c02d8efb0d860184035806f001e3bec36180670062122435080d90ce1019e0078efb0d86018402d806700d6189400582ef025e0d2427881dc80df18943cc820280d70c6c1498f850d19019e00786c300c2016c77d80070546111c03380cb03ce40dc059831b1d8e09c46ff4067801e1b0c030800b1df6019c035868d0c6a080a035c00f00ce) (ReplayFast.packedGroup 6 0x228c0b884850d0e192c00d82630969008e248800101fa008c1d78025036609ec09684fd0d3a006c7db80d6804b000407e8023075e12ac26d84910006062c07b802109ce023c00b81af0202009400680d30d3a39ac13a8f7b1a3900961bb808b09ea4a52011c00301ee008424884e7020220dc02f808f1266219a010c00301ee0404248818b03c607a40a681ed04d6038c01080bb002e04840328023035e0434730888d0786060c0d9827b025a09b47c28d1c804704cc03183971be236c46cf83470abe14348e387391f4a067c16e8dd300461ed430c8f7a804713bc7c28dfa80431244000818b03c6053413581e9000603f407b8101106e008c69f80a7002e08f409a856b004a37c46cf837b0042129c3438005094100860108050804b06bc0868e61076e106a001c18b0006344c0f4818b0006344c0808d610922348407b88371a66008409c80251aca0df40f88d690082471a012c0f70922348469981390042062c0018d130202358441b814d1ad2143408f873d0e1e009409081831ab209ec1368d6b1f0a355a012c08d017600fc1bd8d62800701cc0c58017000608f424881011ac2000407e80f700a60ddc1be8d6509ea009406d81a10009014e00b84911a42000407e800d085a10dc255801b0d3a35ac13a8f7b1aad000e8258016800303dc0808491106e062c00080f5028e000c0e0837b00a6078c3db814880a7000407a8053014e210c2b987a306f60ed420881e5024d000e08084910002051c07a80f7106e062c0018107011a02ec10a801f00ba07241dd81e100d237ba083c0f5002e023c029c1e30429000e0838101092200040a380fd01ee20dc0c5814b0036014c1bb8003011a02ec0a4c215003e348407a800103be079469981270272014639b91c68007348407a8001024204cc0b681e503c634cc09382150042000c02891c680a7124407a818b029212446908107031603f40a5801b00a606d413d8d6b02b319e4994414b820e03f40c5814b086e08f47db85548297124407a81490315041e08084910002051c07a80f70316123c1be800d02960404248848f01ee00040a3837d01ea03f40c5801b03be041a0a3cd61039237c2020c0410e7904d63618007224e068a083c1071ac238d47878135011a3652083c107011a02ec0ac884b0f061c440b08d8b1afa051c297416180ba13aa0accd65235e34ca083c12103ca078c0838d691a26359469985bf003e000a083c1e3002e041c04791af1af9052e21b8148826b005c04781e31b0d041e00b808f03c6362a02fc05d00be35fa07bc10701ee1d740db407380e619b2083c4d7190e00040e48469194101a6074866b00d1040608081350316041c0a4c01703c619b209ac35301e9000e2ad8133000624ac35483cd0156111432c854b0d623592093cd69039237e2083c101020e049c097c2910a061a92093c42d078d041e7cc835d06b2041c002411b8cfa063a08ac1e30181043e029801a821b38740d78d3282170f049524101a54a040426b8004820313fc1aa40fd80e2062a06fc3a50019036e26d855081a7441400d40bf89ea17ec21685c0815310ac006408b9cca0df47304081810222845f040818d921b545f14045808a06641af86a4808b081c045805706ea081c18581d5008a113c0ee85670652022c02b80a9010201b400e80170296009c05981351eb202aa054c3650471015e05f8056811701140ee832903aa159c10381190152022c1b280de8153046420080de8117081c02281dd0652113c185801d0156022c1ef87ea811704bc059807f0ccd02061a881f900ad01b614c81f500af02a400b40458432123407e8107035500ce17a814880470e8c02b800c802f002c1858017004602040198007002a0bac16240338066011418c86310616043484985370f8201b4085847700464224962811b07c60402040c00b0616005c17380070066011418c806d004608b4078908912e2100c1f5897907c625ca036c033004601b4017c02f0102091c17e83c9078e448c8b3835707120e44192408181021244002408189ae068489186a480db002c1ed40338032008a00bc10f0616005a011c0db0616005c01180db00fe01b401940238046020402282cb001615b2040c0810116036c078896a81170c2c4e1808181020582011c30b01b6005c0b08023008a020606d8031063100ce185815901b5008e011807f01b600cc078896b12d201b613282608067036c185802302c226d44bb82df1385008e00580230aba01b2011c5bd011600cc18580db067e0aec11082cd0c96034c14e81271b4e0454685802304ee02040f781ed136e118c22182e11db5049e08a82f880db0c2c06d81ff001100ce005855d059a066403680db06160cfc15d830b01b6022c19f82210066005e00b896a80670b9c01981271d0219e40f3845c82c325f41858a0701e2036a0afc24703b9056e1b4800c82b326d4078896882af3bfc3e1413d88fe0032022c30b0089046e09e81130216103c08d4155899a227a0a6c1fd03e2075208bc11721b613f436e928d03b21af2094c1290035003e00781808293003c2cc4145801e08ea0a1c00f0435022e007808a81b7003c06d4141801e08fa09fc00f054d04f600783628167003c0594027801e009a014c00f005104ee007887e806f003c01b412f801e0b5a092c00f120d048e00789028243)))) (q (q (ReplayFast.packedGroup 6 0x14402d811880a300bc02282070159013e0508049800a0054089807700e9010e2de809e803b16f40464009803a0022013cbc50011000e0028002803f0c2c021801f0216077200fc01f046600cc031401f8216007c021802704f2117a013cf6702161a9200fc063002a0124028804f00861bcc013860b021604bc029801e80c70124027804300c602bc042806d03a9018e0218049009e0144047818d0089012602484ff0105012606186a4802f012400b4043800a1c0a017c0710011007e04d800580e6007c0028505011200bc0318020805f002c002808904d20c2c00f80c307b604640548069005e145a002c0650792001403d402f8cfa00bc0554005803e001400580c30086013c0f181df02dd022603283c8800b001400f819900ca000411981aa810f010408c403b81a200ea041c3c10131017e0438090805b017c001800c8047008c185802c80fb11e42528015054a0d3c31383870a420a72011c02301e612940a14023861600b400a80230112294403e8a3b010600047ac8a5721120f9c00b8071010a00244428a128107002c0594023861600b4078802280b7023c0418056807700fc238402380160c2c016801501ce02cc000803b016240ec1ed8119004200fc01180a707ce422402d80b5069a3d5c06f403b8166039c185802d002a046404b83e7211202d4034803b003d025e1e38097078a0d04040834d001204241fb805a8167011c08c407d805a01f4078802d002a29445918a5680fb01f4000800b04ae02be047804480cf019c004407d81e600b6529802d01da02ba016c8e1017a02cc03e811901a200bc01640bd808a02ee000808e8167238412b40ad80920462053c00d24ce0172046c08d043d027e04687e08137023422140178192005a04bc0c1002d024606280168097012c00b405580aa005a047c2ef002d022e05e8016810f021c00b40858492005a024c049002d020e04180168103021400b4047808e005a016c001005901f600a84e880b7125c02d407b8002057a039c065078d01a603286a280cf000416240658002091a031c37706b901861bb8358801b0e9c006405f873e003202ec3a10019014e20a800c80a30e4c006404f872a0032025c4210019010e1c4800c8083013c006403f86da003201ec485001900ee33d80e4806f00541844007800e143a011c00b07e9003e00082c68013092c004803b024a00dc0ed830b00fa00540074009806e02341858023001100ee01b80f10616002201bc30b14aa026c1738128804f08d422a8153032500962a5800c803f000417e400f806e005a001c359009e0042000c4910432000424880f5000a000c69f800f00c2128c9528119017a0c2c11e801f087a031c243931f00760e9200fc25103d604c2007c30b0002124400280031a7e0184221812101ea128c2ac400189ae007c000800f00061a8c3528469013e070401381e503be07840f183c9020600941ca81310889009601280ab0d82057408c40258cf2046a00fc23d0003135c352812100e2078c0f081df034211a401e81cf042a03a405e8001062602e409b80670d024bca007c00f024201c47db8f6d066207840f184d708d2073c10a916d091d003e11e81e303c2005c00784d70d4a114410a8091012e007a007c13302ee003c012403d8006135c0e040258206045c26b86a51f0a00940e7401f82a20002001c30b007a00340018017081a102c03880088007007c26b803f000601c400f84a3007a003402084f509fe0ec4000804300960dec70481ad1ce1012e2ba80008087140400040418006007c2668071007a0f9c95e830b025500fe11e848d003f007c23480f4803f007c1f386a50a0a131408a401f8d4a0104081803d07ce00fc1d8801e807f01c401f40418d4a00f48b3403f82b21a8a01ec04307ce00fc1a9803c807f00fc1f38040808700fc001c3e7000601060028535034100fe01f801707ce010402184b305fd010e01f8017008201c41f380c103c603d42518374808301c40258119092603fc25180f4807f02341f38071007e3f840b9403f87ce0da401f84872632055201fc3e70082023401f80f48083078c0f28f5c807f1c0c01ec12102ee05e41d140278c16110c0f181e5127d009617880b31002009a00ec6e70085005636180150086001e003801d05d6005401283ef11c202b436a88e8804b0074003802505d604ea012c01d000e0ba4040402381de005a010c4870019007e24781c100020e8c006837f06f2322c0e58cfe80070f1c001875d03a60322001c0ff07e20d7c07f83f115e1000607b8491000600840118d77011e005c0608023092200fc6d880fb000603dc0108d77011e005c02e801f020237c41a3800101fa062c0128189037a13941be8d9f001a07ac0f3842d086e09ac07184ab0036157c28480e90d3a01ec6fd87210f9e186c7bd8dd2804b062c00180f7004212440118d77011e005c11e803f00ba007c00080fd020220dc020826b004a06cc028870910ce00f44f9837718e5014600f83270e3a116c03d8d9f01d2079c07140258002062c00180f7004212440118d77011e005c11e80fd004a00ee01d84a0808313d42b280bf04bd00fe26b80008047000426b8022804b10b4218810e8047000c0d78021000203f424880f70316139c0478017004604cc0a9814f02720f0c72d810d03d631cc28a8f87260a) (ReplayFast.packedGroup 5 0xa424c8e250f82007c003802b01f1001e004801d0616012401b80150052126471287c10056001c004801d0616012401b80150052126471287bf0ebe42340704007801200a4185801d002a012401b84991c4a1f0401580070ca6002c07781190fd602041b880d500ae0f9405b82110b1e025a015c335001100a6004801d00520c2c02480272076032a013c00706160074013804880530c2c00a40278042056c077804b00aa026a00ec0a3012600241858015009e00dc8444007800e129400f802918ba401445a80cd03de04f4102801d040e009a014c0990051001e029804f001212640188007002a04fc07780a31c4a1f0c29e8092800f00240158105006601440038093002a028405180b9241a020c15f8156806700ac0828093005f0164004402b801601240778001008d007e004805300621aa4015802300b600bc077920d0f7e1f0c7e8878b2072002c00f809500123d6401a807d010d007e00480230d5200ac029803100b600bc90687bf1fa2002c00f80ef0d360414051808d0b1e04c2017c05300b60c2c031804f00120c2c09180311eb200d412b8087006600bc7e140638616000402986a90056008c035864320720c04050807f102a20640678fe70e5203ac04e826504ba39e41478233056200ca02dc30b01b203bc04940538002010e0058046803f002424c83ab011d0036006801f01bd00ae361802b0029002600480430002014c023404380120c2c02180648013016c004830b00d1016e004830b0002018c07680478232011c02d402780e2015a004c073010a03cc24b800901e201dc03a80670232011c9488f5900d90026078808500f201d44ef806d057a08240488027000e0022042c08500f203c400c8073164601b2042c02300f203c4154807680e3022c0568044808703bc03840399ff20052015cff90131004e01780390109001e0108013005500160028043000d00760038005003901860028060805b0014016409b800a029a02cc059000d02660a08006812f0e340034029800a00a2048c885000d023e8368006811b463c0034089800a0a42042d0e3000d020e294800680f7089400340798dae001a03bc005150101d60028a4080e7001403c4071800a0472036c00514fd01a60028a7a80cf00144314065800a044a031c0051251014e002811080a30fb400340378806001a018c407000d00be2958006804f149c0034009800a2862003c053005e03cc0028053004e00240288067000e008c0028053004e2a4453d8031006d014e01380530012013a029c00500c6024c029802f023a101400490890145018e077802e80a7009c00a405181da00be000802f040e)) (q (ReplayFast.packedGroup 3 0x2200ec0310011001e15d800680330b9c0034013857a001a005c00b02b60084009805d00820042009c00b0042056c01684f90111002e00c830b001600040308007001200c403d801d069e03cc75482330026287200ed261000d006605d805e8017002c00b80ba8017005c0058044802f03b4003400f81e6001e003830b002e02ec00780078032001a007c0071f6e002400f80f9008a0074037903b001d007600386c30071003e00f80f9001200dc00f80a5241a1f0429b801d1816003a00ec2d5000d003e0038025007a003c3484017803e0512003c0070045002e10380170231001e0138009003a0c2c0248037002a) (q (ReplayFast.packedGroup 2 0x21b402340038002003c1858015000600440118005004200fc0068521150e006400d8007152219cc01d400586160014005800f150600bc5434007803e11dc009863121be15fa001c011001e0c2c543801d008201340028009143a001c00180dd1de1003e0078052802f000400b804280130d3c004401f8936) (ReplayFast.packedGroup 0 0x2e0004185800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33749 : (runProg 6 (evenMask 217) (s33749,get4 s33749 0) p33749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h76 h78 h87 h90 h94 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s33749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1192 87),(R Z4893 u106 106),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2062,Z5765,Z2062,Z2062⟩,⟨Z2881,Z7463,Z2881,Z2881⟩⟩,⟨⟨(R Z325 u23 23),(R Z4270 u93 93),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u26 Z1329 26),(R Z5291 u79 79),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2274 107),(R Z6713 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,(R Z7643 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4568 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,Z5416,Z1585,Z1585⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3322,(R Z7769 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1032,Z4787,Z1032,Z1032⟩,⟨Z1858,Z5669,Z1858,Z1858⟩,⟨(R u126 Z2774 126),Z7107,(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1219,(R Z5205 u79 79),Z1219,Z1219⟩,⟨Z2082,Z5789,Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R Z7503 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z363,Z4336,Z363,Z363⟩,⟨Z1407,Z5318,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7661,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z962 u23 23),Z4620,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u16 Z1635 16),(R Z5461 u93 93),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2628,(R (R Z6937 u70 70) u94 94),Z2628,Z2628⟩,⟨Z3385,(R Z7787 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1093 u69 69) u93 93),Z4806,(R (R Z1093 u69 69) u93 93),(R (R Z1093 u69 69) u93 93)⟩,⟨Z1885,(R Z5697 u106 106),Z1885,Z1885⟩,⟨(R Z2813 u23 23),Z7405,(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3690⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4034,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1235 87),(R Z5250 u79 79),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2098,Z5813,Z2098,Z2098⟩,⟨(R u43 Z3011 43),Z7552,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4474,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1431,(R Z5369 u93 93),Z1431,Z1431⟩,⟨(R u113 Z2507 113),Z6805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7702 u94 94),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z996,(R Z4680 u106 106),Z996,Z996⟩,⟨(R (R Z1675 u80 80) u94 94),Z5480,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2666,(R Z6966 u70 70),Z2666,Z2666⟩,⟨Z3512,Z7839,Z3512,Z3512⟩⟩,⟨⟨Z1110,(R (R Z4853 u93 93) u106 106),Z1110,Z1110⟩,⟨Z1981,(R (R Z5719 u93 93) u106 106),Z1981,Z1981⟩,⟨Z2843,Z7424,Z2843,Z2843⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4220 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1260 26),(R (R Z5271 u79 79) u106 106),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u43 Z2224 43),Z5844,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3070,(R Z7598 u94 94),Z3070,Z3070⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R Z4534 u93 93),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R Z1489 u13 13),Z5389,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u49 Z2523 49),Z6838,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3295,(R Z7738 u94 94),Z3295,Z3295⟩⟩,⟨⟨Z1016,Z4726,Z1016,Z1016⟩,⟨Z1784,Z5500,Z1784,Z1784⟩,⟨(R u49 Z2699 49),(R (R Z7002 u70 70) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3574⟩,⟨⟨(R u87 Z1176 87),Z4871,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z5744 u93 93),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2861,Z7445,Z2861,Z2861⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1196 87),Z4898,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2066,Z5770,Z2066,Z2066⟩,⟨Z2885,Z7469,Z2885,Z2885⟩⟩,⟨⟨(R u87 Z345 87),Z4284,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1361,(R (R Z5299 u79 79) u106 106),Z1361,Z1361⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6723 u70 70),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3098,Z7647,Z3098,Z3098⟩⟩,⟨⟨(R u26 Z894 26),Z4576,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1605,Z5446,Z1605,Z1605⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R Z7774 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z1036,Z4791,Z1036,Z1036⟩,⟨Z1864,Z5675,Z1864,Z1864⟩,⟨(R u126 Z2778 126),(R Z7139 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1223 u23 23),(R Z5212 u79 79),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2086,Z5793,Z2086,Z2086⟩,⟨Z2949,Z7511,Z2949,Z2949⟩⟩,⟨⟨(R u16 Z367 16),Z4344,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1411,Z5322,Z1411,Z1411⟩,⟨(R u16 Z2455 16),Z6788,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3211,Z7667,Z3211,Z3211⟩⟩,⟨⟨Z970,Z4630,Z970,Z970⟩,⟨(R u16 Z1641 16),Z5466,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2646,(R Z6941 u70 70),Z2646,Z2646⟩,⟨Z3465,(R Z7792 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1098,Z4810,Z1098,Z1098⟩,⟨Z1889,Z5702,Z1889,Z1889⟩,⟨(R u87 Z2820 87),Z7410,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3712⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,⟨Z1239,(R Z5255 u79 79),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5824 u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3033 107),Z7567,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4492 u106 106),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u76 Z1447 76),Z5374,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3271,Z7710,Z3271,Z3271⟩⟩,⟨⟨Z1000,(R Z4691 u106 106),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5484,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2673,(R Z6971 u70 70),Z2673,Z2673⟩,Z3524⟩,⟨⟨Z1114,(R Z4858 u93 93),Z1114,Z1114⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R Z5724 u93 93),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨Z2847,Z7429,Z2847,Z2847⟩,Z3763⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4230 u79 79) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R Z5276 u79 79),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R Z5853 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3076,(R Z7602 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z732 16),(R Z4542 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1521,Z5396,Z1521,Z1521⟩,⟨(R u49 Z2527 49),(R Z6848 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u126 Z3302 126),Z7743,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z1020,(R Z4772 u79 79),Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z5507,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2734,(R (R Z7006 u70 70) u94 94),Z2734,Z2734⟩,Z3579⟩,⟨⟨(R u87 Z1180 87),(R Z4877 u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,(R Z5751 u93 93),Z2050,Z2050⟩,⟨Z2867,Z7450,Z2867,Z2867⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R Z5196 u79 79),Z1201,Z1201⟩,⟨Z2072,(R Z5776 u106 106),Z2072,Z2072⟩,⟨Z2889,Z7479,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z355 16),Z4302,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1387,(R Z5304 u79 79),Z1387,Z1387⟩,⟨(R u45 Z2307 45),Z6736,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3102,(R Z7652 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z931 u90 90),Z4588,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1625,Z5450,Z1625,Z1625⟩,⟨(R u113 Z2603 113),(R Z6889 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R Z7778 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1040,Z4795,Z1040,Z1040⟩,⟨Z1874,Z5682,Z1874,Z1874⟩,⟨Z2790,Z7152,Z2790,Z2790⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1227,(R (R Z5216 u79 79) u106 106),Z1227,Z1227⟩,⟨Z2090,Z5798,Z2090,Z2090⟩,⟨(R u26 Z2962 26),Z7527,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z371 16),Z4352,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1415 26),(R Z5352 u93 93),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z6792,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3235,Z7681,Z3235,Z3235⟩⟩,⟨⟨Z986,Z4640,Z986,Z986⟩,⟨Z1647,Z5470,Z1647,Z1647⟩,⟨Z2650,(R Z6945 u70 70),Z2650,Z2650⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨Z1102,Z4841,Z1102,Z1102⟩,⟨Z1949,(R Z5709 u93 93),Z1949,Z1949⟩,⟨(R u87 Z2828 87),(R Z7414 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3719⟩⟩,⟨⟨⟨Z177,(R Z4196 u79 79),Z177,Z177⟩,⟨Z1244,(R (R (R Z5262 u79 79) u93 93) u106 106),Z1244,Z1244⟩,⟨(R Z2177 u10 10),Z5829,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u107 Z3042 107),Z7572,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4500,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1457,Z5378,Z1457,Z1457⟩,⟨(R u113 Z2515 113),Z6821,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3281,Z7720,Z3281,Z3281⟩⟩,⟨⟨Z1004,Z4698,Z1004,Z1004⟩,⟨Z1754,Z5490,Z1754,Z1754⟩,⟨Z2677,(R Z6978 u70 70),Z2677,Z2677⟩,Z3547⟩,⟨⟨Z1128,(R Z4862 u106 106),Z1128,Z1128⟩,⟨Z2006,(R Z5728 u93 93),Z2006,Z2006⟩,⟨Z2851,Z7434,Z2851,Z2851⟩,Z3773⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z4238 u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1312 26),(R Z5280 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5859 u106 106),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3082,Z7613,Z3082,Z3082⟩⟩,⟨⟨(R u16 Z787 16),Z4554,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1572,(R Z5404 u106 106),Z1572,Z1572⟩,⟨(R u49 Z2531 49),(R Z6852 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u126 Z3306 126),Z7748,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1024,(R Z4776 u79 79),Z1024,Z1024⟩,⟨(R u107 Z1828 107),(R Z5658 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2757,(R Z7023 u70 70),Z2757,Z2757⟩,Z3613⟩,⟨⟨(R u87 Z1184 87),Z4882,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,Z5756,Z2054,Z2054⟩,⟨Z2872,(R Z7454 u94 94),Z2872,Z2872⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1215,(R Z5200 u79 79),Z1215,Z1215⟩,⟨Z2078,Z5782,Z2078,Z2078⟩,⟨Z2893,Z7485,Z2893,Z2893⟩⟩,⟨⟨Z359,(R Z4325 u93 93),Z359,Z359⟩,⟨Z1393,(R Z5311 u79 79),Z1393,Z1393⟩,⟨(R u45 Z2331 45),Z6779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3119 45),(R Z7656 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z936,Z4602,Z936,Z936⟩,⟨(R u16 Z1631 16),(R Z5455 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2614 113),(R Z6933 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3378,(R Z7783 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4802 u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,Z5688,Z1879,Z1879⟩,⟨(R Z2809 u23 23),Z7399,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3682⟩⟩,⟨⟨⟨Z160,(R Z4026 u106 106),Z160,Z160⟩,⟨(R u87 Z1231 87),(R Z5221 u79 79),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2094,Z5807,Z2094,Z2094⟩,⟨(R (R Z2996 u90 90) u106 106),(R Z7534 u94 94),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨Z386,Z4360,Z386,Z386⟩,⟨Z1422,(R Z5363 u93 93),Z1422,Z1422⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7696,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z992,Z4664,Z992,Z992⟩,⟨Z1669,(R Z5475 u106 106),Z1669,Z1669⟩,⟨Z2659,(R Z6961 u70 70),Z2659,Z2659⟩,⟨Z3500,Z7822,Z3500,Z3500⟩⟩,⟨⟨Z1106,Z4846,Z1106,Z1106⟩,⟨Z1959,(R Z5713 u93 93),Z1959,Z1959⟩,⟨(R u87 Z2833 87),Z7419,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4212 u79 79) u93 93),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1253,(R (R Z5267 u79 79) u93 93),Z1253,Z1253⟩,⟨(R u43 Z2213 43),Z5836,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,Z7587,Z3052,Z3052⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4514 u93 93),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1468,(R Z5384 u106 106),Z1468,Z1468⟩,⟨(R u113 Z2519 113),(R Z6830 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u126 Z3291 126),(R Z7734 u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1008,Z4710,Z1008,Z1008⟩,⟨(R (R Z1779 u66 66) u106 106),(R Z5495 u106 106),(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨Z2681,(R (R Z6992 u70 70) u94 94),Z2681,Z2681⟩,Z3564⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z4867,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2021,(R (R Z5738 u93 93) u106 106),Z2021,Z2021⟩,⟨Z2857,Z7441,Z2857,Z2857⟩,Z3795⟩⟩,⟨⟨⟨Z318,(R Z4250 u79 79),Z318,Z318⟩,⟨(R u26 Z1320 26),(R (R Z5286 u79 79) u106 106),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2247 43),Z5867,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3089,Z7635,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,Z5409,Z1578,Z1578⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3310,Z7757,Z3310,Z3310⟩⟩,⟨⟨Z1028,(R Z4780 u79 79),Z1028,Z1028⟩,⟨Z1849,Z5665,Z1849,Z1849⟩,⟨(R u126 Z2768 126),Z7077,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3619⟩,⟨⟨(R u87 Z1188 87),Z4888,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,Z5761,Z2058,Z2058⟩,⟨Z2877,(R Z7458 u94 94),Z2877,Z2877⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1193 87),Z4894,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2063,Z5767,Z2063,Z2063⟩,⟨Z2882,Z7464,Z2882,Z2882⟩⟩,⟨⟨(R u87 Z332 87),Z4274,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 (R Z1330 u10 10) 26),(R Z5293 u79 79),(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6716 u70 70),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3094,Z7644,Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,(R Z5443 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R Z7770 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1033,(R Z4788 u93 93),Z1033,Z1033⟩,⟨Z1859,Z5671,Z1859,Z1859⟩,⟨(R u126 Z2775 126),(R Z7109 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1220,(R Z5207 u79 79),Z1220,Z1220⟩,⟨Z2083,(R Z5790 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7505,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4338,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1408,Z5319,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6785,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7662,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u87 Z967 87),Z4624,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1637 16),(R Z5463 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2637,(R Z6938 u70 70),Z2637,Z2637⟩,⟨Z3388,(R Z7788 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z1095,(R Z4807 u106 106),Z1095,Z1095⟩,⟨Z1886,Z5698,Z1886,Z1886⟩,⟨Z2815,Z7406,Z2815,Z2815⟩,Z3691⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4036,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1236 87),(R (R Z5252 u79 79) u106 106),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2099,Z5818,Z2099,Z2099⟩,⟨(R u43 Z3018 43),Z7557,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z402 u70 70),Z4476,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1444,(R Z5370 u93 93),Z1444,Z1444⟩,⟨(R u113 Z2508 113),(R Z6809 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3264,(R Z7703 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z997,(R Z4682 u106 106),Z997,Z997⟩,⟨(R (R Z1677 u80 80) u94 94),Z5481,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2669,(R Z6967 u70 70),Z2669,Z2669⟩,⟨Z3517,Z7841,Z3517,Z3517⟩⟩,⟨⟨Z1111,(R Z4854 u93 93),Z1111,Z1111⟩,⟨(R (R Z1990 u101 101) u110 110),(R Z5720 u93 93),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,⟨Z2844,(R Z7425 u94 94),Z2844,Z2844⟩,Z3760⟩⟩,⟨⟨⟨Z250,(R Z4222 u79 79),Z250,Z250⟩,⟨(R u26 Z1261 26),(R Z5272 u79 79),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2225 43),Z5846,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,(R Z7599 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z611 76),(R Z4536 u93 93),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1490 u13 13),Z5392,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u49 Z2524 49),(R Z6839 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3297,(R Z7739 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1017,Z4728,Z1017,Z1017⟩,⟨(R u43 Z1789 43),Z5502,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2700 49),(R (R Z7003 u70 70) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3575⟩,⟨⟨(R u87 Z1177 87),Z4872,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2047 u111 111),(R Z5746 u93 93),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2864,Z7447,Z2864,Z2864⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1197 87),Z4900,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2067,Z5773,Z2067,Z2067⟩,⟨Z2886,Z7474,Z2886,Z2886⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4294,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1365,(R (R Z5300 u79 79) u106 106),Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R Z6724 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3099,Z7648,Z3099,Z3099⟩⟩,⟨⟨Z906,Z4578,Z906,Z906⟩,⟨(R u87 Z1607 87),Z5447,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R Z7775 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z1037,Z4792,Z1037,Z1037⟩,⟨Z1866,Z5676,Z1866,Z1866⟩,⟨(R u126 Z2780 126),(R Z7140 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4006 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1224 u23 23),(R Z5213 u79 79),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2087,Z5795,Z2087,Z2087⟩,⟨(R u26 Z2950 26),Z7517,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u16 Z368 16),Z4349,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,Z5323,Z1412,Z1412⟩,⟨Z2456,Z6789,Z2456,Z2456⟩,⟨Z3220,Z7673,Z3220,Z3220⟩⟩,⟨⟨Z971,Z4632,Z971,Z971⟩,⟨(R u16 Z1642 16),(R Z5467 u106 106),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2647,(R Z6942 u70 70),Z2647,Z2647⟩,⟨Z3473,(R Z7793 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z1099,Z4812,Z1099,Z1099⟩,⟨(R u45 Z1892 45),Z5704,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2821,Z7411,Z2821,Z2821⟩,Z3713⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,⟨Z1241,(R Z5257 u79 79),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5825 u106 106),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3035 107),(R Z7569 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),Z4494,(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨Z1448,Z5375,Z1448,Z1448⟩,⟨(R u113 Z2512 113),Z6814,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3272,Z7711,Z3272,Z3272⟩⟩,⟨⟨Z1001,(R Z4692 u106 106),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5485,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2674,(R (R Z6973 u70 70) u94 94),Z2674,Z2674⟩,Z3525⟩,⟨⟨Z1115,Z4859,Z1115,Z1115⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5725 u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2848,Z7430,Z2848,Z2848⟩,Z3765⟩⟩,⟨⟨⟨Z270,(R (R Z4232 u79 79) u106 106),Z270,Z270⟩,⟨(R u26 Z1308 26),(R Z5277 u79 79),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2238 107),(R Z5854 u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3077,(R Z7603 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R Z750 u13 13),(R Z4544 u93 93),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u26 Z1524 26),Z5398,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2528 49),(R Z6849 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u126 Z3303 126),Z7744,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1021,(R (R Z4773 u79 79) u93 93),Z1021,Z1021⟩,⟨(R u107 Z1818 107),(R Z5653 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2750,(R (R Z7007 u70 70) u94 94),Z2750,Z2750⟩,Z3591⟩,⟨⟨(R u87 Z1181 87),Z4878,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,Z5753,Z2051,Z2051⟩,⟨Z2869,Z7451,Z2869,Z2869⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1212,(R (R Z5197 u79 79) u93 93),Z1212,Z1212⟩,⟨Z2075,(R Z5778 u106 106),Z2075,Z2075⟩,⟨Z2890,Z7480,Z2890,Z2890⟩⟩,⟨⟨Z356,Z4304,Z356,Z356⟩,⟨Z1388,(R Z5306 u79 79),Z1388,Z1388⟩,⟨(R u45 Z2309 45),(R Z6739 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3103,(R Z7653 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R Z932 u66 66),Z4592,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u16 Z1628 16),Z5451,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2604 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3372,(R Z7779 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z1041,Z4796,Z1041,Z1041⟩,⟨Z1875,Z5683,Z1875,Z1875⟩,⟨Z2792,Z7158,Z2792,Z2792⟩,Z3674⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,⟨(R u87 Z1228 87),(R Z5217 u79 79),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2091,(R Z5802 u106 106),Z2091,Z2091⟩,⟨(R u26 Z2966 26),(R Z7531 u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z372,Z4354,Z372,Z372⟩,⟨(R u26 Z1417 26),Z5353,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z6794,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3236,(R Z7688 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z989,Z4648,Z989,Z989⟩,⟨Z1656,Z5472,Z1656,Z1656⟩,⟨Z2651,(R (R Z6950 u70 70) u94 94),Z2651,Z2651⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩,⟨⟨Z1103,(R Z4843 u106 106),Z1103,Z1103⟩,⟨Z1950,(R Z5710 u93 93),Z1950,Z1950⟩,⟨Z2830,Z7415,Z2830,Z2830⟩,Z3721⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4206 u79 79),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1245,(R (R Z5263 u79 79) u93 93),Z1245,Z1245⟩,⟨(R Z2178 u10 10),Z5831,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u107 Z3044 107),Z7574,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4502,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u76 Z1458 76),Z5379,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3282,Z7721,Z3282,Z3282⟩⟩,⟨⟨Z1005,Z4700,Z1005,Z1005⟩,⟨Z1755,Z5491,Z1755,Z1755⟩,⟨Z2678,(R Z6980 u70 70),Z2678,Z2678⟩,Z3550⟩,⟨⟨Z1134,Z4863,Z1134,Z1134⟩,⟨Z2017,(R Z5731 u93 93),Z2017,Z2017⟩,⟨Z2852,(R Z7435 u94 94),Z2852,Z2852⟩,Z3774⟩⟩,⟨⟨⟨Z300,(R Z4240 u79 79),Z300,Z300⟩,⟨(R u26 Z1314 26),(R Z5281 u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2243 43),(R Z5861 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3083,Z7623,Z3083,Z3083⟩⟩,⟨⟨(R u16 Z797 16),Z4555,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1573,(R Z5405 u106 106),Z1573,Z1573⟩,⟨(R u49 Z2532 49),(R Z6853 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3307,Z7749,Z3307,Z3307⟩⟩,⟨⟨Z1025,(R Z4777 u79 79),Z1025,Z1025⟩,⟨(R u107 Z1830 107),(R Z5662 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2759 u62 62),(R Z7027 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3614⟩,⟨⟨(R u87 Z1185 87),(R Z4883 u106 106),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,Z5757,Z2055,Z2055⟩,⟨Z2873,(R Z7455 u94 94),Z2873,Z2873⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1216,(R (R Z5202 u79 79) u106 106),Z1216,Z1216⟩,⟨Z2079,Z5783,Z2079,Z2079⟩,⟨(R u49 Z2902 49),Z7488,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z360,(R Z4327 u93 93),Z360,Z360⟩,⟨Z1394,Z5315,Z1394,Z1394⟩,⟨(R u45 Z2334 45),Z6780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),(R Z7657 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z957 u23 23),Z4604,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1632,(R (R Z5458 u93 93) u106 106),Z1632,Z1632⟩,⟨(R u113 Z2616 113),(R Z6934 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3380,(R Z7784 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z1065 u23 23),Z4803,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,Z5689,Z1880,Z1880⟩,⟨(R Z2810 u23 23),Z7400,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3683⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4028 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1232 87),(R (R Z5247 u79 79) u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2095,Z5808,Z2095,Z2095⟩,⟨Z2999,(R Z7535 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z389,Z4366,Z389,Z389⟩,⟨(R u26 Z1424 26),(R Z5364 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7697 u94 94),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z993,(R Z4674 u106 106),Z993,Z993⟩,⟨(R (R Z1672 u80 80) u94 94),Z5476,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2662,(R (R Z6962 u70 70) u94 94),Z2662,Z2662⟩,⟨Z3501,Z7834,Z3501,Z3501⟩⟩,⟨⟨Z1107,Z4848,Z1107,Z1107⟩,⟨Z1962,(R Z5714 u93 93),Z1962,Z1962⟩,⟨Z2834,Z7420,Z2834,Z2834⟩,Z3741⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4214 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1254,(R Z5268 u79 79),Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z5838 u106 106),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3057,(R Z7588 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u76 Z599 76),(R Z4516 u93 93),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1471,Z5385,Z1471,Z1471⟩,⟨(R u113 Z2520 113),Z6833,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u126 Z3292 126),(R Z7735 u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1009,Z4712,Z1009,Z1009⟩,⟨(R Z1780 u66 66),(R Z5496 u106 106),(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨(R u49 Z2682 49),(R Z6993 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3569⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z4868,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2032,(R (R Z5739 u93 93) u106 106),Z2032,Z2032⟩,⟨Z2858,Z7442,Z2858,Z2858⟩,Z3799⟩⟩,⟨⟨⟨(R Z321 u23 23),(R Z4252 u79 79),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1322 26),(R Z5287 u79 79),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2248 43),Z5870,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3090,Z7637,Z3090,Z3090⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4562,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,Z5411,Z1579,Z1579⟩,⟨(R u113 Z2552 113),Z6858,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3315,Z7762,Z3315,Z3315⟩⟩,⟨⟨Z1029,(R Z4781 u79 79),Z1029,Z1029⟩,⟨Z1850,(R Z5666 u106 106),Z1850,Z1850⟩,⟨(R u126 Z2769 126),Z7078,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3620⟩,⟨⟨(R u87 Z1189 87),(R Z4889 u106 106),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2059,(R Z5762 u106 106),Z2059,Z2059⟩,⟨Z2878,(R Z7459 u94 94),Z2878,Z2878⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1194 87),Z4895,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,(R Z5768 u106 106),Z2064,Z2064⟩,⟨Z2883,Z7466,Z2883,Z2883⟩⟩,⟨⟨Z333,Z4276,Z333,Z333⟩,⟨(R u26 (R Z1333 u10 10) 26),(R Z5294 u79 79),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u107 Z2276 107),(R Z6719 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3095,Z7645,Z3095,Z3095⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5444,Z1591,Z1591⟩,⟨(R u113 Z2557 113),Z6872,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R Z7771 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1034,Z4789,Z1034,Z1034⟩,⟨Z1862,Z5672,Z1862,Z1862⟩,⟨Z2776,(R Z7128 u94 94),Z2776,Z2776⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1221,(R Z5210 u79 79),Z1221,Z1221⟩,⟨Z2084,Z5791,Z2084,Z2084⟩,⟨(R (R Z2942 u105 105) u125 125),Z7506,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨Z365,Z4340,Z365,Z365⟩,⟨Z1409,Z5320,Z1409,Z1409⟩,⟨Z2435,Z6786,Z2435,Z2435⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z7663,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4626 u106 106),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u16 Z1639 16),Z5464,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2643,(R Z6939 u70 70),Z2643,Z2643⟩,⟨Z3401,(R Z7790 u94 94),Z3401,Z3401⟩⟩,⟨⟨Z1096,Z4808,Z1096,Z1096⟩,⟨Z1887,Z5699,Z1887,Z1887⟩,⟨(R u87 Z2817 87),Z7407,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3707⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4038,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1237 87),(R Z5253 u79 79),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2100,Z5819,Z2100,Z2100⟩,⟨(R u107 Z3028 107),Z7558,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4480,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u76 Z1445 76),(R Z5372 u93 93),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2509 113),Z6811,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3269,(R Z7704 u94 94),Z3269,Z3269⟩⟩,⟨⟨Z998,(R Z4684 u106 106),Z998,Z998⟩,⟨Z1678,(R Z5482 u106 106),Z1678,Z1678⟩,⟨Z2671,(R Z6968 u70 70),Z2671,Z2671⟩,Z3519⟩,⟨⟨Z1112,(R Z4855 u93 93),Z1112,Z1112⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R Z5721 u93 93),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨Z2845,Z7426,Z2845,Z2845⟩,Z3761⟩⟩,⟨⟨⟨Z263,(R Z4224 u79 79),Z263,Z263⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R Z5273 u79 79),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u107 Z2228 107),Z5847,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3074,(R Z7600 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4538 u93 93),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1492 u13 13),Z5393,(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3298,(R Z7740 u94 94),Z3298,Z3298⟩⟩,⟨⟨Z1018,(R Z4768 u79 79),Z1018,Z1018⟩,⟨(R u43 Z1793 43),Z5503,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2708 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3577⟩,⟨⟨(R u87 Z1178 87),Z4875,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z5747 u93 93),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2865,Z7448,Z2865,Z2865⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1198 87),Z4902,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2068,(R Z5774 u106 106),Z2068,Z2068⟩,⟨Z2887,Z7475,Z2887,Z2887⟩⟩,⟨⟨Z353,Z4296,Z353,Z353⟩,⟨Z1371,(R (R Z5302 u79 79) u106 106),Z1371,Z1371⟩,⟨(R u45 Z2300 45),(R Z6725 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3100,Z7650,Z3100,Z3100⟩⟩,⟨⟨Z922,Z4580,Z922,Z922⟩,⟨(R u87 Z1616 87),(R Z5448 u106 106),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2588 49),Z6877,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,(R Z7776 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z1038,(R Z4793 u106 106),Z1038,Z1038⟩,⟨Z1869,Z5679,Z1869,Z1869⟩,⟨Z2783,(R Z7141 u94 94),Z2783,Z2783⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4008 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1225 u23 23),(R Z5214 u79 79),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2088,(R Z5796 u106 106),Z2088,Z2088⟩,⟨Z2960,(R Z7522 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z369,Z4350,Z369,Z369⟩,⟨Z1413,Z5324,Z1413,Z1413⟩,⟨(R (R Z2482 u110 110) u111 111),Z6790,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3232,Z7675,Z3232,Z3232⟩⟩,⟨⟨(R u87 Z979 87),Z4636,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1643,Z5468,Z1643,Z1643⟩,⟨Z2648,(R Z6943 u70 70),Z2648,Z2648⟩,⟨Z3488,(R Z7795 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1100,(R Z4838 u93 93),Z1100,Z1100⟩,⟨(R u45 Z1898 45),Z5706,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u87 Z2822 87),Z7412,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3715⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4192 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1242,(R (R Z5258 u79 79) u93 93),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5827 u106 106),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),Z7570,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨(R u76 Z1449 76),(R Z5376 u106 106),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2513 113),Z6818,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3273,Z7718,Z3273,Z3273⟩⟩,⟨⟨Z1002,Z4694,Z1002,Z1002⟩,⟨Z1731,Z5487,Z1731,Z1731⟩,⟨Z2675,(R Z6974 u70 70),Z2675,Z2675⟩,Z3545⟩,⟨⟨Z1122,Z4860,Z1122,Z1122⟩,⟨Z1996,(R (R Z5726 u93 93) u106 106),Z1996,Z1996⟩,⟨Z2849,Z7432,Z2849,Z2849⟩,Z3767⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4234 u79 79),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1309 26),(R Z5278 u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2239 107),(R Z5856 u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3078,(R Z7604 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z785 16),(R Z4550 u93 93),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1530 26),Z5400,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2529 49),(R Z6850 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u126 Z3304 126),Z7746,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1022,(R Z4774 u79 79),Z1022,Z1022⟩,⟨(R u107 Z1819 107),(R Z5655 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2755 u62 62),(R (R Z7008 u70 70) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3596⟩,⟨⟨(R u87 Z1182 87),Z4879,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2052,Z5754,Z2052,Z2052⟩,⟨Z2870,Z7452,Z2870,Z2870⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1213,(R Z5198 u79 79),Z1213,Z1213⟩,⟨Z2076,Z5779,Z2076,Z2076⟩,⟨Z2891,Z7482,Z2891,Z2891⟩⟩,⟨⟨Z357,Z4322,Z357,Z357⟩,⟨Z1391,(R Z5307 u79 79),Z1391,Z1391⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6742,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3104,(R Z7654 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4596,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1629,Z5453,Z1629,Z1629⟩,⟨(R u113 Z2605 113),(R Z6897 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3373,(R Z7781 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z1042,Z4798,Z1042,Z1042⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨Z2793,Z7164,Z2793,Z2793⟩,Z3675⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,⟨(R u87 Z1229 87),(R Z5218 u79 79),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2092,(R Z5803 u106 106),Z2092,Z2092⟩,⟨(R u126 Z2973 126),(R Z7532 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z373 16),Z4356,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1418,Z5358,Z1418,Z1418⟩,⟨(R (R Z2486 u80 80) u111 111),Z6795,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3237,Z7694,Z3237,Z3237⟩⟩,⟨⟨Z990,Z4656,Z990,Z990⟩,⟨Z1658,Z5473,Z1658,Z1658⟩,⟨Z2653,(R Z6959 u70 70),Z2653,Z2653⟩,⟨Z3496,Z7810,Z3496,Z3496⟩⟩,⟨⟨Z1104,Z4844,Z1104,Z1104⟩,⟨Z1955,(R (R Z5711 u93 93) u106 106),Z1955,Z1955⟩,⟨(R u87 Z2831 87),Z7417,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3722⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4208 u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1246,(R (R Z5264 u79 79) u93 93),Z1246,Z1246⟩,⟨(R Z2179 u10 10),Z5832,(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨(R u107 Z3045 107),Z7577,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4504,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u76 Z1459 76),Z5381,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3283,Z7732,Z3283,Z3283⟩⟩,⟨⟨Z1006,Z4706,Z1006,Z1006⟩,⟨Z1756,Z5493,Z1756,Z1756⟩,⟨Z2679,(R Z6981 u70 70),Z2679,Z2679⟩,Z3551⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z4864,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2018,(R (R Z5732 u93 93) u106 106),Z2018,Z2018⟩,⟨Z2853,Z7436,Z2853,Z2853⟩,Z3793⟩⟩,⟨⟨⟨Z309,(R Z4242 u79 79),Z309,Z309⟩,⟨(R u26 Z1316 26),(R Z5282 u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2244 43),Z5863,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3085,Z7629,Z3085,Z3085⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),Z4556,(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨Z1575,(R Z5407 u106 106),Z1575,Z1575⟩,⟨(R u113 Z2549 113),(R Z6854 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3308,Z7753,Z3308,Z3308⟩⟩,⟨⟨Z1026,(R (R Z4778 u79 79) u106 106),Z1026,Z1026⟩,⟨Z1833,Z5663,Z1833,Z1833⟩,⟨(R Z2760 u62 62),(R Z7033 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3616⟩,⟨⟨(R u87 Z1186 87),Z4884,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2056,Z5758,Z2056,Z2056⟩,⟨Z2874,(R Z7456 u94 94),Z2874,Z2874⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,⟨Z1217,(R Z5203 u79 79),Z1217,Z1217⟩,⟨Z2080,Z5785,Z2080,Z2080⟩,⟨Z2916,(R Z7492 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z361 16),Z4330,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1395,(R Z5316 u93 93),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6781,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3195 126),(R Z7658 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z958 u23 23),Z4608,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1633 16),(R Z5459 u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2617 113),(R Z6935 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3382,(R Z7785 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z1067,Z4804,Z1067,Z1067⟩,⟨Z1882,(R Z5693 u106 106),Z1882,Z1882⟩,⟨(R Z2811 u23 23),Z7401,(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3684⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4030,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1233 87),(R Z5248 u79 79),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2096,Z5810,Z2096,Z2096⟩,⟨(R u43 Z3005 43),(R Z7536 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z398,Z4368,Z398,Z398⟩,⟨(R u26 Z1426 26),(R Z5365 u93 93),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u49 Z2505 49),Z6802,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7698 u94 94),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z994,(R Z4676 u106 106),Z994,Z994⟩,⟨(R Z1673 u94 94),Z5477,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2663,(R Z6963 u70 70),Z2663,Z2663⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩,⟨⟨Z1108,(R Z4849 u93 93),Z1108,Z1108⟩,⟨Z1964,(R Z5716 u93 93),Z1964,Z1964⟩,⟨Z2840,Z7422,Z2840,Z2840⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4216 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1255 26),(R Z5269 u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2222 43),(R Z5842 u106 106),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3063,Z7596,Z3063,Z3063⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4522 u93 93),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1477,Z5386,Z1477,Z1477⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3293 126),(R Z7736 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1011,Z4718,Z1011,Z1011⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z5498 u106 106),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨(R u49 Z2688 49),(R Z6997 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3570⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z4869,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R Z5742 u93 93) u106 106),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2859,Z7443,Z2859,Z2859⟩,Z3800⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4254,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1325 26),(R Z5288 u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2250 43),(R Z6597 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3091,Z7641,Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5412,Z1582,Z1582⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,Z7764,Z3318,Z3318⟩⟩,⟨⟨Z1030,(R Z4783 u79 79),Z1030,Z1030⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨(R u126 Z2771 126),(R Z7086 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3633⟩,⟨⟨(R u87 Z1190 87),(R Z4890 u106 106),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2060,Z5763,Z2060,Z2060⟩,⟨Z2879,(R Z7460 u94 94),Z2879,Z2879⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1195 87),Z4897,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2065,Z5769,Z2065,Z2065⟩,⟨Z2884,Z7467,Z2884,Z2884⟩⟩,⟨⟨(R u87 Z336 87),Z4280,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1360,(R (R Z5298 u79 79) u106 106),Z1360,Z1360⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6722 u70 70) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3096,Z7646,Z3096,Z3096⟩⟩,⟨⟨Z883,Z4574,Z883,Z883⟩,⟨(R u87 Z1603 87),Z5445,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2558 113),Z6873,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z7772 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1035,Z4790,Z1035,Z1035⟩,⟨Z1863,(R Z5674 u106 106),Z1863,Z1863⟩,⟨(R u126 Z2777 126),(R Z7138 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1222 u23 23),(R (R Z5211 u79 79) u93 93),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2085,Z5792,Z2085,Z2085⟩,⟨Z2946,Z7507,Z2946,Z2946⟩⟩,⟨⟨Z366,Z4342,Z366,Z366⟩,⟨Z1410,(R Z5321 u106 106),Z1410,Z1410⟩,⟨(R u16 Z2454 16),Z6787,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7665,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4628 u106 106),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1640,Z5465,Z1640,Z1640⟩,⟨Z2645,(R Z6940 u70 70),Z2645,Z2645⟩,⟨Z3460,(R Z7791 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1097,Z4809,Z1097,Z1097⟩,⟨Z1888,Z5701,Z1888,Z1888⟩,⟨Z2818,Z7408,Z2818,Z2818⟩,Z3708⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4040,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1238,(R Z5254 u79 79),Z1238,Z1238⟩,⟨Z2101,(R Z5823 u106 106),Z2101,Z2101⟩,⟨(R u107 Z3031 107),Z7560,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z404 u80 80),Z4484,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1446,Z5373,Z1446,Z1446⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3270,Z7706,Z3270,Z3270⟩⟩,⟨⟨Z999,(R Z4689 u106 106),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5483,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2672,(R Z6970 u70 70),Z2672,Z2672⟩,Z3521⟩,⟨⟨Z1113,(R Z4856 u93 93),Z1113,Z1113⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R Z5722 u93 93),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨Z2846,Z7428,Z2846,Z2846⟩,Z3762⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4228 u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1304 u73 73) u90 90),(R Z5274 u79 79),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u107 Z2229 107),Z5849,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3075,(R Z7601 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z729 16),(R Z4540 u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u26 Z1520 26),Z5394,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2526 49),Z6844,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u126 Z3301 126),Z7742,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z1019,(R Z4769 u79 79),Z1019,Z1019⟩,⟨Z1807,Z5505,Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3578⟩,⟨⟨(R u87 Z1179 87),Z4876,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2049,(R Z5749 u93 93),Z2049,Z2049⟩,⟨Z2866,Z7449,Z2866,Z2866⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3880,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u87 Z1200 87),(R Z5193 u79 79),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2069,(R Z5775 u106 106),Z2069,Z2069⟩,⟨Z2888,Z7477,Z2888,Z2888⟩⟩,⟨⟨Z354,Z4300,Z354,Z354⟩,⟨Z1383,(R Z5303 u79 79),Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R Z6727 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3101,Z7651,Z3101,Z3101⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z4586,(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨(R (R Z1621 u79 79) u93 93),Z5449,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2602 113),(R Z6886 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R Z7777 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z1039,Z4794,Z1039,Z1039⟩,⟨Z1873,(R Z5681 u106 106),Z1873,Z1873⟩,⟨Z2787,(R Z7144 u94 94),Z2787,Z2787⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1226 u23 23),(R Z5215 u79 79),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2089,Z5797,Z2089,Z2089⟩,⟨(R u26 Z2961 26),Z7526,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u16 Z370 16),Z4351,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1414 26),Z5326,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6791,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3234,Z7677,Z3234,Z3234⟩⟩,⟨⟨(R u87 Z980 87),Z4638,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u16 Z1645 16),Z5469,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2649,(R Z6944 u70 70),Z2649,Z2649⟩,⟨Z3489,(R Z7796 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1101,Z4839,Z1101,Z1101⟩,⟨Z1943,(R Z5708 u93 93),Z1943,Z1943⟩,⟨(R u87 Z2823 87),Z7413,(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3716⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4194 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1243,(R (R Z5259 u79 79) u93 93),Z1243,Z1243⟩,⟨Z2176,Z5828,Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7571,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4498,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u76 Z1456 76),Z5377,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2514 113),(R Z6820 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3274,Z7719,Z3274,Z3274⟩⟩,⟨⟨Z1003,Z4696,Z1003,Z1003⟩,⟨Z1742,Z5489,Z1742,Z1742⟩,⟨Z2676,(R Z6977 u70 70),Z2676,Z2676⟩,Z3546⟩,⟨⟨Z1125,Z4861,Z1125,Z1125⟩,⟨Z2003,(R Z5727 u93 93),Z2003,Z2003⟩,⟨Z2850,Z7433,Z2850,Z2850⟩,Z3769⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z4236 u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1311 26),(R (R Z5279 u79 79) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2240 107),(R Z5857 u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3079,Z7608,Z3079,Z3079⟩⟩,⟨⟨(R u16 Z786 16),Z4553,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5403 u106 106),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2530 49),(R Z6851 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u126 Z3305 126),Z7747,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1023,(R Z4775 u79 79),Z1023,Z1023⟩,⟨(R u107 Z1827 107),(R (R Z5657 u93 93) u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2756 u62 62),(R Z7012 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3598⟩,⟨⟨(R u87 Z1183 87),Z4880,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2053,(R Z5755 u106 106),Z2053,Z2053⟩,⟨Z2871,(R Z7453 u94 94),Z2871,Z2871⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1214,(R Z5199 u79 79),Z1214,Z1214⟩,⟨Z2077,Z5780,Z2077,Z2077⟩,⟨Z2892,Z7484,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z358 16),Z4324,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1392,(R Z5309 u79 79),Z1392,Z1392⟩,⟨(R u45 Z2330 45),Z6743,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3117 45),(R Z7655 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),(R Z4600 u106 106),(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨Z1630,(R Z5454 u93 93),Z1630,Z1630⟩,⟨(R u113 Z2612 113),(R Z6932 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3375,(R Z7782 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z1063 u23 23),Z4801,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(R Z5687 u106 106),Z1877,Z1877⟩,⟨Z2795,Z7398,Z2795,Z2795⟩,Z3680⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,⟨(R u87 Z1230 87),(R Z5219 u79 79),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,(R Z5806 u106 106),Z2093,Z2093⟩,⟨(R u126 Z2983 126),(R Z7533 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z385,Z4358,Z385,Z385⟩,⟨Z1420,Z5360,Z1420,Z1420⟩,⟨(R u49 Z2490 49),(R Z6797 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,Z7695,Z3246,Z3246⟩⟩,⟨⟨Z991,Z4662,Z991,Z991⟩,⟨Z1660,Z5474,Z1660,Z1660⟩,⟨Z2654,(R Z6960 u70 70),Z2654,Z2654⟩,⟨Z3498,Z7818,Z3498,Z3498⟩⟩,⟨⟨Z1105,Z4845,Z1105,Z1105⟩,⟨Z1956,(R Z5712 u93 93),Z1956,Z1956⟩,⟨(R u87 Z2832 87),Z7418,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3733⟩⟩,⟨⟨⟨Z186,(R (R Z4210 u79 79) u93 93),Z186,Z186⟩,⟨Z1247,(R (R Z5265 u79 79) u93 93),Z1247,Z1247⟩,⟨(R u43 Z2212 43),Z5834,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3047,(R Z7579 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4510,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1461 u90 90),Z5382,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u113 Z2518 113),Z6828,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3284,(R Z7733 u94 94),Z3284,Z3284⟩⟩,⟨⟨Z1007,Z4708,Z1007,Z1007⟩,⟨Z1769,(R Z5494 u106 106),Z1769,Z1769⟩,⟨Z2680,(R (R Z6983 u70 70) u94 94),Z2680,Z2680⟩,Z3563⟩,⟨⟨(R Z1143 u94 94),Z4865,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,(R Z5733 u93 93),Z2020,Z2020⟩,⟨Z2856,Z7439,Z2856,Z2856⟩,Z3794⟩⟩,⟨⟨⟨Z315,(R Z4244 u79 79),Z315,Z315⟩,⟨(R u26 Z1318 26),(R Z5284 u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2245 43),Z5865,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3087,(R Z7634 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4558,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1576,Z5408,Z1576,Z1576⟩,⟨(R u113 Z2550 113),(R Z6855 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3309,Z7754,Z3309,Z3309⟩⟩,⟨⟨Z1027,(R Z4779 u79 79),Z1027,Z1027⟩,⟨Z1837,Z5664,Z1837,Z1837⟩,⟨(R u126 Z2762 126),(R Z7073 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3617⟩,⟨⟨(R u87 Z1187 87),Z4885,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2057,Z5760,Z2057,Z2057⟩,⟨Z2876,(R Z7457 u94 94),Z2876,Z2876⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3984 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1218,(R Z5204 u79 79),Z1218,Z1218⟩,⟨Z2081,Z5787,Z2081,Z2081⟩,⟨(R u113 Z2921 113),Z7502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4332,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1399,Z5317,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6782,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7659 u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4612,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1634,(R Z5460 u93 93),Z1634,Z1634⟩,⟨Z2626,(R Z6936 u70 70),Z2626,Z2626⟩,⟨Z3384,(R Z7786 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R Z1068 u23 23),Z4805,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R Z5694 u106 106),Z1884,Z1884⟩,⟨(R Z2812 u23 23),(R Z7402 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z3686⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,⟨(R u87 Z1234 87),(R Z5249 u79 79),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2097,Z5811,Z2097,Z2097⟩,⟨(R u43 Z3009 43),(R Z7538 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4470 u93 93),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1428 26),(R Z5368 u93 93),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2506 113),Z6803,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u111 111),(R Z7701 u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z995,(R Z4678 u106 106),Z995,Z995⟩,⟨(R (R Z1674 u80 80) u94 94),Z5478,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2665,(R Z6965 u70 70),Z2665,Z2665⟩,⟨Z3506,Z7836,Z3506,Z3506⟩⟩,⟨⟨Z1109,(R Z4851 u93 93),Z1109,Z1109⟩,⟨Z1965,(R Z5717 u93 93),Z1965,Z1965⟩,⟨Z2841,Z7423,Z2841,Z2841⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4218 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1258 26),(R Z5270 u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2223 43),Z5843,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,(R Z7597 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z4532 u93 93) u106 106),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R Z1487 u13 13),Z5387,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2522,Z6837,Z2522,Z2522⟩,⟨(R u126 Z3294 126),(R Z7737 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1014,Z4720,Z1014,Z1014⟩,⟨(R (R Z1782 u66 66) u106 106),Z5499,(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨(R u49 Z2694 49),(R (R Z7001 u70 70) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3572⟩,⟨⟨(R u87 Z1175 87),(R Z4870 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5743 u93 93),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2860,(R Z7444 u94 94),Z2860,Z2860⟩,Z3810⟩⟩,⟨⟨⟨(R Z324 u23 23),Z4256,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u26 (R Z1328 u10 10) 26),(R Z5289 u79 79),(R u26 (R Z1328 u10 10) 26),(R u26 (R Z1328 u10 10) 26)⟩,⟨(R u107 Z2273 107),(R Z6599 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3092,Z7642,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4566 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,Z5414,Z1584,Z1584⟩,⟨(R u113 Z2554 113),Z6865,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,Z7768,Z3320,Z3320⟩⟩,⟨⟨Z1031,Z4784,Z1031,Z1031⟩,⟨Z1856,Z5668,Z1856,Z1856⟩,⟨Z2772,(R Z7098 u94 94),Z2772,Z2772⟩,Z3635⟩,⟨⟨(R u87 Z1191 87),(R Z4891 u106 106),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2061,Z5764,Z2061,Z2061⟩,⟨Z2880,Z7462,Z2880,Z2880⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33749 ok33749)
