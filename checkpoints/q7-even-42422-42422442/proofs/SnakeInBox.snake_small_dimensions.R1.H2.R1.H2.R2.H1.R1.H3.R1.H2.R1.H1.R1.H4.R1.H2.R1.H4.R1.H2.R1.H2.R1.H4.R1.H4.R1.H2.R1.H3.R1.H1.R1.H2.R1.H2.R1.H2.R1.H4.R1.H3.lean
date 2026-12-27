import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 1098992668220456980) (lf 57349)) (node (lf 129204227498123) (lf 116561319788628) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 1117009263874179118) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1062972119954849848) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3539277) (lf 7674692302657953431590) (lf 13490004101)) (node (lf 368681) (lf 102262903357470) (lf 368681) (lf 368681)) (node (lf 8707854109071898083468) (lf 9371846811632964010042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 6789140484234552836104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408787) (lf 3506559) (lf 8781713126461723738162) (lf 14295408787)) (node (lf 8120639543) (lf 837761896110571560) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 918844283468480584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 7231790286609372577804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88255274378863047984037892) (lf 927841589735833654) (lf 8707908145663846449220) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 9371846803936382615596) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 1004396184787566604) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812229816) (lf 8560036925811680657422) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1335435) (lf 3227943) (lf 7010528450110397169700) (lf 1335435)) (node (lf 59926403964941) (lf 92362064068638) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 837769592691966006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 140751649865788) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3318163) (lf 1153019372550635562) (lf 13624500363)) (node (lf 1089973376620322978) (lf 1117002666804314142) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191291231262545068174) (lf 9371900854828492554298) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 8707628889501600137224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1515671) (lf 116561319460894) (lf 8560226100085774745656) (lf 1515671)) (node (lf 33539064487979) (lf 918826691282436136) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 9372062992111659581512) (lf 1777815) (lf 1777815)) (node (lf 136355885498596) (lf 6936723446222775697420) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 127005875314855) (lf 1116999922454822970) (lf 140753864867950) (lf 127005875314855)) (node (lf 4362592317) (lf 100059853537326) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457348688) (lf 950373880114577422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16846250171) (lf 1153025967741452302) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 8781478931584518651940) (lf 10000343173)) (node (lf 130303739125901) (lf 900814488306286622) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 900819989354315830) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 140753059438696) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5301854223) (lf 3342697) (lf 7674728333653995716650) (lf 5301854223)) (node (lf 1387139474911428628) (lf 1117009263874179102) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 62127843418185) (lf 927853678659469376) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 7231970428395444469768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1532059) (lf 107213659013160) (lf 7674728343549600366652) (lf 1532059)) (node (lf 138001260109995) (lf 927836086473179180) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 1144027563506270286) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 1153019370537369612) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241161) (lf 136350381572160) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 102262903357486) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891)) (node (lf 141304358985919) (lf 7674584206371291693076) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 8707800041680603316260) (lf 11208302727)) (node (lf 3154436111) (lf 837769590141796382) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 9372062982216054931510) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 5460875831733246869512) (lf 7449960491) (lf 7449960491))) (node (node (lf 106505) (lf 3449251) (lf 1098979476093993010) (lf 106505)) (node (lf 101717107859607) (lf 92363272077352) (lf 101717107859607) (lf 101717107859607)) (node (lf 131955422757064) (lf 116556554731584) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211025) (lf 1098992667415150600) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832607381) (lf 6442827811) (lf 1099008064067829820) (lf 14832607381)) (node (lf 8389107757) (lf 837764097012875308) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 1144046255204171888) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 1098982772078788620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101716168319113) (lf 1080976073842098252) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 1144024264971190318) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1004407181648838694) (lf 15638241445) (lf 15638241445)) (node (lf 17249009904) (lf 1098976175545794580) (lf 17249009904) (lf 17249009904))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 1153049057888632852) (lf 548871)) (node (lf 8633913990596238000266) (lf 136352529055840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 136347495694382) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1004407183125233724) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3457359) (lf 1153024869840420902) (lf 2885787659)) (node (lf 532521) (lf 113254932676638) (lf 532521) (lf 532521)) (node (lf 100949364644900102929465358) (lf 918836586887086138) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 8707601867903835865096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408773) (lf 10939121694) (lf 7010609525898806263864) (lf 14295408773)) (node (lf 8120705081) (lf 954855485616947240) (lf 8120705081) (lf 8120705081)) (node (lf 974937) (lf 9150512912042392404040) (lf 974937) (lf 974937)) (node (lf 1153054011597586640) (lf 1153002877862707212) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 774711505958748292) (lf 107214598307894) (lf 140753864523844) (lf 774711505958748292)) (node (lf 34638307647519) (lf 7822347323339725979692) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 1004407179904008204) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 1098971777096564750) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 1153014974101405732) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 918826688060915742) (lf 4094009357) (lf 4094009357)) (node (lf 8560262142083443769480) (lf 9371783759039157452854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 1062972120357503038) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167751181) (lf 3473761) (lf 1098979475557122090) (lf 5167751181)) (node (lf 4094107699) (lf 112156629106718) (lf 4094107699) (lf 4094107699)) (node (lf 1712209) (lf 1144016568389992506) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7674647250169005228040) (lf 1957999) (lf 1957999))) (node (node (lf 1777813) (lf 136350381572126) (lf 8707908139066776682552) (lf 1777813)) (node (lf 94905178124558541550600218) (lf 9371873823335123632168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 9150512914241415659596) (lf 1827015) (lf 1827015)) (node (lf 136355885383892) (lf 6567806579146423091212) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1035927981128999074) (lf 1144021520219095098) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 100062001020974) (lf 565315) (lf 565315)) (node (lf 876647) (lf 140751649488910) (lf 876647) (lf 876647)) (node (lf 1711436586065559612) (lf 1098992667817803790) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 7231970443788607258660) (lf 11074117765)) (node (lf 130304812884109) (lf 1144008871808172062) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 7822347328837284118582) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 140753462091886) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597698182) (lf 3309933) (lf 8560226092389193351210) (lf 9597698182)) (node (lf 31339772698647) (lf 136347495694366) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965261) (lf 1117004865827602496) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 8781496930589865377800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269901) (lf 94562295316515) (lf 1098986073834946620) (lf 1269901)) (node (lf 9224227824150619963546) (lf 1116987273641312300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 1117005965608026190) (lf 1777877) (lf 1777877)) (node (lf 17114783975) (lf 8707691942095406694412) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833158153) (lf 139646432968739) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 113254932676654) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1004407181514620964) (lf 1990819) (lf 1990819)) (node (lf 140204578824383) (lf 6936723450620822208532) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1099005863433928740) (lf 13355835527)) (node (lf 7449468943) (lf 100062001020958) (lf 7449468943) (lf 7449468943)) (node (lf 130306960662733) (lf 927843783054721082) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 6936615357632695353352) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080049508360) (lf 3187075) (lf 8707709977384637136946) (lf 1225023080049508360)) (node (lf 135801968418983) (lf 92365419561000) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 8322285632) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 1099008060578168840) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399822) (lf 131952334995502) (lf 140753864458300) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 927836086473326636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 1004392885984198664) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 8560226075896518934540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828755251310133384) (lf 954876383787122766) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486430125394151096454) (lf 1080976068271767598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 1004406082405629994) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 8707691946493453205524) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 140753864130580) (lf 1204357)) (node (lf 4094009387) (lf 131954482577520) (lf 4094009387) (lf 4094009387)) (node (lf 114912455598217) (lf 131949717749806) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1044951124644003900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3473749) (lf 1153035864956862502) (lf 9597722763)) (node (lf 11216124835161132335144) (lf 136347495432222) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 114912858300559) (lf 8855364999165921312826) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 7674593206973476683784) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237139) (lf 102265520603166) (lf 8707709980683172020280) (lf 1237139)) (node (lf 12416639145) (lf 92367298756648) (lf 12416639145) (lf 12416639145)) (node (lf 974919) (lf 9150539933640156676168) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284114751620) (lf 102265520652346) (lf 1153052360450097232) (lf 1026915284114751620)) (node (lf 96114251527134608856891438) (lf 9371873825534146887724) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 778319) (lf 140751649472524) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 7231970431693979353102) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 7674647265562168016932) (lf 4630585349)) (node (lf 59927477723173) (lf 1080956277062172702) (lf 59927477723173) (lf 59927477723173)) (node (lf 5167996939) (lf 954863182198341686) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 134154580164676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988677) (lf 3162467) (lf 8560136020396645777450) (lf 11610988677)) (node (lf 4094058517) (lf 1144026463994478622) (lf 4094058517) (lf 4094058517)) (node (lf 5436465229) (lf 918844280247222336) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 1098976174740488200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1777801) (lf 139648916504606) (lf 8781713129760258621496) (lf 1777801)) (node (lf 103916399648923) (lf 92367299018792) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 1080976068271931468) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 7674611223571009454092) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 113260637044800) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 1144014369366392878) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 950357387842568212) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 1153051256509267982) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 8781496945983028166692) (lf 13221798021)) (node (lf 1062952877763674252) (lf 109955994992670) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 954863183003811894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 5460866824533992112136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13825597574) (lf 3244399) (lf 1099008062859870250) (lf 13825597574)) (node (lf 34638307581975) (lf 131949717749790) (lf 34638307581975) (lf 34638307581975)) (node (lf 7584096337) (lf 113256140750912) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374734) (lf 7674701293364533772296) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1220749) (lf 918828892922937388) (lf 8781587031169715273788) (lf 1220749)) (node (lf 4362575931) (lf 7379517379178834346028) (lf 4362575931) (lf 4362575931)) (node (lf 761931) (lf 1080980467123880020) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 7674692288364302270476) (lf 2039929) (lf 2039929))) (node (node (lf 7046897705) (lf 109964249792584) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 136347495432238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1044957720103157796) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 8707628896098669903892) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3342661) (lf 6936741474914936373286) (lf 1122313)) (node (lf 61026049777679) (lf 102258876825630) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1116994970222854202) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1152999579059339272) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3416479) (lf 8781505960878864318514) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1144006672784932904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 1144046255204073536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 6789041407241773760524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 319523) (lf 8321876003) (lf 8560226103384309628990) (lf 319523)) (node (lf 35738356211759) (lf 1116987273641459756) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 950373879711924232) (lf 2056403) (lf 2056403)) (node (lf 136905641238745) (lf 1153049057351761932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044936279962452104) (lf 113262784905294) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 954876376337989678) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 950362887414054962) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7231970434992514236436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 8560036937906308562980) (lf 1204359)) (node (lf 24741897609229) (lf 1144050655733727352) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 837769590544482358) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 1071972722408276028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3359067) (lf 1153052357631524902) (lf 10403045515)) (node (lf 92487031319406406267060242) (lf 927851479636181022) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 113813078204559) (lf 954865382027067450) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 6936741458422261956616) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 109962102112286) (lf 1153025970560024632) (lf 12282159239)) (node (lf 136351858475176) (lf 7600977385056530694184) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777875) (lf 9150666034429723279432) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952419553314) (lf 107214866743354) (lf 1153052362060709992) (lf 88859811120685952419553314)) (node (lf 139650796044470) (lf 1144008871808598060) (lf 139650796044470) (lf 139650796044470)) (node (lf 2089183) (lf 950360685974847502) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 8781496933888400261134) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483200005) (lf 3326257) (lf 6936804524210208047140) (lf 2483200005)) (node (lf 95119232770189) (lf 94561087356958) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 100063880151094) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 134154580262992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3178857) (lf 1153024870108856362) (lf 1171471)) (node (lf 3825508373) (lf 113258019799070) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192783) (lf 1080973869248479296) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567638062) (lf 8560117987306438590472) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3959676955) (lf 92369916002344) (lf 7674701321951836094524) (lf 3959676955)) (node (lf 105015911276715) (lf 837764092583591980) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 9150539936938691559502) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 7231925394598193938444) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825541159) (lf 10939531328) (lf 3825541159) (lf 3825541159)) (node (lf 46734143692805) (lf 954865381221548078) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 1044957719029415956) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 6789140490831622602772) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617368583) (lf 3162431) (lf 8781505953182282924068) (lf 2617368583)) (node (lf 4228243499) (lf 131948911902750) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 9150666024534118629430) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 7010393326728413020168) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 3252619) (lf 6936804531906789441586) (lf 5435940877)) (node (lf 101717107957911) (lf 774711497971826728) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579145) (lf 1144027563506122816) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 1153029265873731592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810573) (lf 10939269166) (lf 8781695117560772362300) (lf 1810573)) (node (lf 68723570860077) (lf 9150404810258172526636) (lf 68723570860077) (lf 68723570860077)) (node (lf 614427) (lf 136347764326496) (lf 614427) (lf 614427)) (node (lf 1693419988264353848) (lf 1098981672567144460) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 128104447402149) (lf 109964250021960) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 109957605818414) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 140751649669156) (lf 6778560549) (lf 6778560549)) (node (lf 141304291852528) (lf 6936777493816350752788) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 11342520455) (lf 3342667) (lf 8560118003799113007142) (lf 11342520455)) (node (lf 385065) (lf 954865381221548062) (lf 385065) (lf 385065)) (node (lf 8117504253868195217548) (lf 900822186498523194) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8707529810309797806088) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3383707) (lf 1153035865762168882) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9371765736944066543656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 7600977402648716738632) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 1098956383799328780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1368227) (lf 139651063988270) (lf 1099009163713691710) (lf 1368227)) (node (lf 69823350956079) (lf 7600959372857044434988) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 140751649439752) (lf 2056347) (lf 2056347)) (node (lf 141303956185273) (lf 6936714440123032567822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 113258019799086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 950362887816708152) (lf 7449927719) (lf 7449927719)) (node (lf 3195149) (lf 1153024868632461332) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 1153035863748902932) (lf 90117)) (node (lf 837764100167843978) (lf 1144030864524427348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 116556554731566) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1071979319209607224) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490266249) (lf 3359055) (lf 8560136018197622521894) (lf 13490266249)) (node (lf 532525) (lf 1144016568389681182) (lf 532525) (lf 532525)) (node (lf 1695823) (lf 7600977394952135344186) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 6936714436824497684488) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220741) (lf 92369915805726) (lf 1099008063396741170) (lf 1220741)) (node (lf 66524816023607) (lf 9371783751342576058408) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 7822347338732888768584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 8559955859918876213260) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95119098552453) (lf 927848737836482614) (lf 1153049061109858372) (lf 95119098552453)) (node (lf 34638576082975) (lf 7600977387255553949740) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 950360685840629772) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 1153012773601722382) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597579) (lf 3260711) (lf 7674611236765148987428) (lf 1597579)) (node (lf 4094009381) (lf 819747494782369822) (lf 4094009381) (lf 4094009381)) (node (lf 7969930299079227113608) (lf 8855274924974350483510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 140750105600060) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7231952432688632627242) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 109959484866590) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297806) (lf 1080966172667281466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 1153014972222357512) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12416376969) (lf 13087014942) (lf 8707800052675719594040) (lf 12416376969)) (node (lf 34638576115755) (lf 927833888658145320) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 1144024264971616328) (lf 1728711) (lf 1728711)) (node (lf 136355885498580) (lf 7231871351402665394188) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 127004935774343) (lf 102265521143866) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592313) (lf 918834384642424878) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457315920) (lf 1004417075643023374) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1144052310303654074) (lf 7674728318260832927758) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 1098979475154468900) (lf 11074084997)) (node (lf 103915460010125) (lf 918828887084204062) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 9371846809433940754486) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 134156258009196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301985295) (lf 3178861) (lf 8560172049193664806954) (lf 5301985295)) (node (lf 1499191) (lf 116556554731550) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 954875276826345536) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058063) (lf 7674692286165279014920) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 1144021519011135528) (lf 8560172059089269456956) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 954857684640055340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901705) (lf 9150666037728258162766) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 7231952416195958210572) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825541157) (lf 136352529055808) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 1144016568389681198) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 950357388916310052) (lf 1925315) (lf 1925315)) (node (lf 141304358953151) (lf 8707601874500905631764) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8781587017975575740452) (lf 13355786375)) (node (lf 7449468967) (lf 100059853537310) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 1144014369366966326) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 6051171642093026263048) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435924489) (lf 3473785) (lf 1153022671622438962) (lf 5435924489)) (node (lf 135802102669479) (lf 918826688060964904) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 1144030862041055296) (lf 696403) (lf 696403)) (node (lf 7584194665) (lf 1153035862943596552) (lf 7584194665) (lf 7584194665))) (node (node (lf 990895282450497676) (lf 10939531310) (lf 1153051259596275772) (lf 990895282450497676)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 1144050653250683000) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 1153025967607234572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128105521160357) (lf 112161125793868) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503843527) (lf 927853678659469358) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1044957720237375526) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 1153019371074240532) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8781713109969049321492) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 13087244384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 8322285614) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 950367286131720252) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3539279) (lf 1153025969352065062) (lf 2885804043)) (node (lf 7583834153) (lf 116553870213150) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929432590) (lf 9371864826031473524794) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 1098968478158979080) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 13086605342) (lf 7231970454783723536440) (lf 1237015)) (node (lf 8120639529) (lf 92365419708456) (lf 8120639529) (lf 8120639529)) (node (lf 729111) (lf 927851482723237960) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 6272631652368769122316) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284316102818) (lf 1116999922186387510) (lf 1153049061915164752) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 927836087681400876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 950373879980359692) (lf 1810645) (lf 1810645)) (node (lf 8523849851) (lf 7674674275065304383502) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 3195179) (lf 6789203550022498926628) (lf 1089541)) (node (lf 7315365933) (lf 927833887449874462) (lf 7315365933) (lf 7315365933)) (node (lf 8560262142083443753096) (lf 900819985864589366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 1071979319612260414) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 1153022671085568042) (lf 9887797121270128132100)) (node (lf 3825623077) (lf 1080976068271767582) (lf 3825623077) (lf 3825623077)) (node (lf 44535523156041) (lf 1080966173472718906) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 8560090965708674318344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416360585) (lf 136352529055774) (lf 8781695115361749106744) (lf 12416360585)) (node (lf 105016045559987) (lf 8855392010868080934952) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023647) (lf 927853681746493516) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 6789167508031340363788) (lf 2023543) (lf 2023543))) (node (node (lf 1035920284480454790) (lf 109962102112320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 614467) (lf 1080963973643681838) (lf 614467) (lf 614467)) (node (lf 843811) (lf 140752454795278) (lf 843811) (lf 843811)) (node (lf 14020088513050138345532) (lf 1153035863346249742) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 7674692301558441803812) (lf 13221601413)) (node (lf 846771849111306380) (lf 100059182383134) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 9150512902146787754038) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 17181868243) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113259295359110) (lf 3342701) (lf 8707800044979138199594) (lf 113259295359110)) (node (lf 65424767508519) (lf 8322285598) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192777) (lf 112158508154944) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 1098981672298709000) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1548443) (lf 94568939257900) (lf 1153029269363392572) (lf 1548443)) (node (lf 9224218816401005428890) (lf 94566321864748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 9372062995410194464846) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 1098979473543856140) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999397) (lf 139648916504640) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 116553870213166) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 950373881590972452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 6789167512429386874900) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 1099008062457217060) (lf 11208417415)) (node (lf 25841409253391) (lf 1116992771199516702) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 954865381221597242) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 7010402333927667777544) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3219847) (lf 1098981675117281330) (lf 1204243)) (node (lf 105015642742935) (lf 1080956277062221864) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 139646433230912) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1153051256106614792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777367054) (lf 131954482479150) (lf 7674728344649111994430) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 954857684640202796) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 1004400582565707784) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 8707800028486463782924) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044936279962468516) (lf 113262784675918) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 1117004865827602478) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 134154579951658) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 1098979474080727060) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 6789149506826970382372) (lf 1335429)) (node (lf 3020251149) (lf 1144046257687216240) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906181) (lf 136347764326446) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1044957721713770556) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3490133) (lf 1153049059096592422) (lf 10403029131)) (node (lf 1466419) (lf 8322023454) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 9150512904345811009594) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 8560036922513145774088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237127) (lf 107214866432030) (lf 1098981675519934520) (lf 1237127)) (node (lf 136901614297257) (lf 1144006672785080360) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 954873080487510088) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 7010501415318493364236) (lf 16846348531) (lf 16846348531))) (node (node (lf 1368103) (lf 107214866481210) (lf 140753864622160) (lf 1368103)) (node (lf 140200551866551) (lf 954857685445673004) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 140746884374540) (lf 1040479) (lf 1040479)) (node (lf 8523833459) (lf 7674692289463813898254) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 8707664933691781955620) (lf 1409392645)) (node (lf 59926403915789) (lf 1116985074618007582) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 100062001102902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 140751649931332) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472325) (lf 3195235) (lf 8707709972986590625834) (lf 13758472325)) (node (lf 3422855189) (lf 113256140750878) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412361) (lf 927851479636181056) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 1153019370268934152) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1777849) (lf 139651063988254) (lf 1099008063799394360) (lf 1777849)) (node (lf 138001394393267) (lf 1144006672785342504) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 112158508318796) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8707628891700623392780) (lf 8121147447) (lf 8121147447))) (node (node (lf 2751782949) (lf 113262784528448) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 102258876825646) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 950362885400789012) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 1099009160492466190) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 1098981674177757220) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 112155286683678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 954863184882860086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 6567671468958578475016) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113259295359110) (lf 3342703) (lf 1153051258388316202) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 1144046255204073502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 1080977167783411776) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788341966) (lf 8560145008904202862600) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1548437) (lf 1116987276527599660) (lf 1098992670904811580) (lf 1548437)) (node (lf 68723839311931) (lf 7600878308063751618604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 9372026969911710318676) (lf 1007709) (lf 1007709)) (node (lf 66528440295481) (lf 8560136003903971360780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7046766601) (lf 1080973874818842696) (lf 7046766601) (lf 7046766601)) (node (lf 8412670170696942895236) (lf 8322023470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1062965521542905892) (lf 7047258149) (lf 7047258149)) (node (lf 9445881518900173848766) (lf 1098971777499217940) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4899020807) (lf 3375433) (lf 1153014974235623462) (lf 4899020807)) (node (lf 4362461229) (lf 900822184887795742) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 102262903406650) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 6272559592575707807752) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 3506557) (lf 1098982774628925490) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 819747495453573160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200349672429731860) (lf 136347764326464) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192074449) (lf 6936615359831718608908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 352291) (lf 10939760686) (lf 1098992671039029310) (lf 352291)) (node (lf 35738356211743) (lf 94566322012204) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1004417075240370184) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1099008060846604300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400875) (lf 1144027568137027662) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 113256140750894) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1062972119552196658) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 7674692292762348781588) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 6567806592340562624548) (lf 1335431)) (node (lf 59926403964965) (lf 1144050657881211000) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 7379535399074901999670) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 134154580099132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3391835) (lf 6789203553321033809962) (lf 11476787339)) (node (lf 102816619585683) (lf 954873077803057182) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 8855392020763685584954) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 7231889363602151653384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237141) (lf 109964249595934) (lf 8560172056890246201400) (lf 1237141)) (node (lf 1531963) (lf 918826689403387944) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 1080973870054113352) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 1098968478427414540) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811084653856798556166) (lf 1080966176089964602) (lf 140753864818792) (lf 88859811084653856798556166)) (node (lf 17047216314) (lf 9372062976718496792620) (lf 17047216314) (lf 17047216314)) (node (lf 12986944728738600517712) (lf 950362884998135822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 1098981672701362190) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 130303739125925) (lf 819749693805658142) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 1144014369366474806) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 140751650029648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080497675) (lf 3211625) (lf 7674701312056231444522) (lf 2080497675)) (node (lf 4093943829) (lf 1144027563506122782) (lf 4093943829) (lf 4093943829)) (node (lf 6510223439) (lf 1117002666804314176) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332299202606) (lf 8707691939896383438856) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3959644171) (lf 107213658521640) (lf 8707718990081450033212) (lf 3959644171)) (node (lf 105015911211163) (lf 94562295332908) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 954876379022393422) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 8560090967907697573900) (lf 8523800631) (lf 8523800631))) (node (node (lf 2751782921) (lf 13087014976) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 102261024309294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 140752454844436) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 1098982773689401380) (lf 2617434119)) (node (lf 3154468879) (lf 136347495284766) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323595) (lf 1080963974449463350) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 7674476113383164837896) (lf 7315742795) (lf 7315742795))) (node (node (lf 122889) (lf 3375481) (lf 7010591508201761865778) (lf 122889)) (node (lf 135802102669491) (lf 774711499179786280) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912791199944) (lf 116554675683392) (lf 114912791199944) (lf 114912791199944)) (node (lf 7584211053) (lf 8560226073697495678984) (lf 7584211053) (lf 7584211053))) (node (node (lf 1810621) (lf 13086752814) (lf 1099005865044541500) (lf 1810621)) (node (lf 4362575917) (lf 9371765739143089799212) (lf 4362575917) (lf 4362575917)) (node (lf 1007643) (lf 139646433460320) (lf 1007643) (lf 1007643)) (node (lf 13872496543862660726840) (lf 1153024868095590412) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101716168335497) (lf 1144024267454660680) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912811079) (lf 1080973869248479278) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 140752454975524) (lf 15906709733) (lf 15906709733)) (node (lf 17249059064) (lf 7010564470111323176980) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 13490004103) (lf 3391821) (lf 1153022670817132582) (lf 13490004103)) (node (lf 532527) (lf 102261024309278) (lf 532527) (lf 532527)) (node (lf 8707800064226900869260) (lf 8855337977568157040698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 1098959682065825800) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039678052057092) (lf 3408255) (lf 8707908135768241799218) (lf 1243039678052057092)) (node (lf 1515577) (lf 837761893963087912) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 918844281589432392) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 1152999579327774732) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1400995) (lf 837769597188259894) (lf 140753864474686) (lf 1400995)) (node (lf 69823350956063) (lf 7822320301741961707564) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 140752454746120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 7674584203072756809742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 90068884532266470469812234) (lf 1117009266760155220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 1144027563506122798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1004406083345154104) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 1098982772615659540) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 8707908119275567382548) (lf 90119)) (node (lf 1053944578930204834) (lf 1144030866671910996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514274869385) (lf 1144030862041055278) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 134154580066360) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812293645844612) (lf 3408207) (lf 8707709970787567370278) (lf 900812293645844612)) (node (lf 7583834157) (lf 109955995140126) (lf 7583834157) (lf 7583834157)) (node (lf 100949364644900102929465414) (lf 918836585008037946) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 7674584199774221926408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1745045) (lf 107213658325022) (lf 1153051258925187122) (lf 1745045)) (node (lf 66524279136297) (lf 918826688061112360) (lf 66524279136297) (lf 66524279136297)) (node (lf 729171) (lf 927851480844189768) (lf 729171) (lf 729171)) (node (lf 1153054011731837136) (lf 8707529812508821061644) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 125905692598437) (lf 954863187500105782) (lf 1099008064604700740) (lf 125905692598437)) (node (lf 69823216705583) (lf 9150503889449974857772) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369941) (lf 950362884863918092) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302006923448) (lf 6936741461720796839950) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1335443) (lf 3309863) (lf 8707628904894762926116) (lf 1335443)) (node (lf 3020201997) (lf 837761893560287262) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 9150422830154240180278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 140752455172156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3408225) (lf 8560118005998136262698) (lf 1155085)) (node (lf 1089973376418857106) (lf 1144024264971190302) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125265038) (lf 1116994970223116346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 6936777487219280986120) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220745) (lf 131952334995486) (lf 1098992670636376120) (lf 1220745)) (node (lf 67624193450027) (lf 8855364989270316662824) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023635) (lf 927853679867445324) (lf 2023635) (lf 2023635)) (node (lf 1117027414004498644) (lf 8781397853597086302220) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 127005875298439) (lf 107214866972730) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 927841584031383598) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 1071979316391034894) (lf 843877) (lf 843877)) (node (lf 1711436586065690716) (lf 8560226076996030562318) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1153022670682914852) (lf 13221568645)) (node (lf 130304812884133) (lf 1116987273641295902) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 918834387863830582) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 140753327775852) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3195245) (lf 8707746001783609655338) (lf 43433863667727)) (node (lf 31339772796967) (lf 1144030862041055262) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192781) (lf 112156629106752) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 8560136001704948105224) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 107213926809644) (lf 8707746011679214305340) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 94564442816556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 1080977168588996686) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 7674674273965792755724) (lf 17114783987) (lf 17114783987))) (node (node (lf 2751766537) (lf 10939760704) (lf 2751766537) (lf 2751766537)) (node (lf 125908377215173) (lf 109955995140142) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 950362886474530852) (lf 1925283) (lf 1925283)) (node (lf 141304358887615) (lf 1098968478964285460) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1098992669294198820) (lf 10134610055)) (node (lf 4228243471) (lf 900819985864507422) (lf 4228243471) (lf 4228243471)) (node (lf 130306155323589) (lf 900822184887844922) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 6124958618387998687240) (lf 16040960235) (lf 16040960235))) (node (node (lf 663565) (lf 3506553) (lf 7010609522600271380530) (lf 663565)) (node (lf 105015642841255) (lf 927833887449923624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 131948912312384) (lf 1745107) (lf 1745107)) (node (lf 7584194641) (lf 8707908112678497615880) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960965571011592206) (lf 6442999854) (lf 1099009163579473980) (lf 10551960965571011592206)) (node (lf 12685099180) (lf 900814488306450476) (lf 12685099180) (lf 12685099180)) (node (lf 2056413) (lf 1004384089891045384) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 7674728317161321299980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 128104447385737) (lf 112163273277516) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 954875276826345518) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 950360687853895722) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1099008061383475220) (lf 1106053)) (node (lf 1417261) (lf 139651063988320) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 139646433230894) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 950373883201585212) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3375445) (lf 1153029267886997542) (lf 2885902347)) (node (lf 925737) (lf 6442975262) (lf 925737) (lf 925737)) (node (lf 100949364644899552838074382) (lf 7822347331036307374138) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623227781164) (lf 6789149491433807593480) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2080563219) (lf 100066497314846) (lf 7674692312553558081592) (lf 2080563219)) (node (lf 66524816023593) (lf 1080956277062369320) (lf 66524816023593) (lf 66524816023593)) (node (lf 679959) (lf 9371873840927309676616) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 6567779557548658819084) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412490009117514285188) (lf 100066497888310) (lf 1099008065410007120) (lf 8412490009117514285188)) (node (lf 69823216672799) (lf 9150512896649229615148) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 134154579705868) (lf 1810637) (lf 1810637)) (node (lf 8389615731) (lf 8560117990604973473806) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 6936777502612443775012) (lf 1409359877)) (node (lf 7315234829) (lf 954855485616750622) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 918834384642506806) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 134155385421886) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988683) (lf 3514795) (lf 7231970447087142141994) (lf 11610988683)) (node (lf 3825623061) (lf 1117004865827602462) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412365) (lf 9372026955618059157562) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 8707664918298619166728) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14564139157) (lf 10939760670) (lf 1099005864776106040) (lf 14564139157)) (node (lf 105016045559979) (lf 1080956277062631464) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 9371873843126332932172) (lf 1826967) (lf 1826967)) (node (lf 8121147507) (lf 6936741460621285212172) (lf 8121147507) (lf 8121147507))) (node (node (lf 8486322021408760414342) (lf 109964249595968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 1116992771199516718) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 950349691261059092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 1099005861957533710) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 8560136017098110894116) (lf 11074183301)) (node (lf 1062952877763674276) (lf 102258474074142) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 927841587118587958) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 17181868255) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113259295359110) (lf 3162479) (lf 1153035865225297962) (lf 113259295359110)) (node (lf 34638307680295) (lf 139646433230878) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223433) (lf 1144026463994478656) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374758) (lf 1153024867827154952) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403094669) (lf 94562496806956) (lf 8560226102284798001212) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 1144008871808188460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777865) (lf 1144027563506499662) (lf 1777865) (lf 1777865)) (node (lf 16577781943) (lf 1153022669072302092) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112224777) (lf 139646432993344) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 6442975278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1004417077119418404) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 7231889370199221420052) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 1153051257985663012) (lf 13356032135)) (node (lf 61026049810471) (lf 100063880069150) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 102261024358458) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 7674485120582419595272) (lf 16846282987) (lf 16846282987))) (node (node (lf 1543675923) (lf 3375485) (lf 1153024870645727282) (lf 1543675923)) (node (lf 135802505322663) (lf 1116985074618056744) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1117024657037197376) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 140753864032264) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 136350381572142) (lf 8560172060188781084734) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 94564442964012) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 950362884595482632) (lf 1826971) (lf 1826971)) (node (lf 141303956283609) (lf 1098992667683586060) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1044928033423917192) (lf 1117005970372755534) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 112158508154926) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 140751649718314) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 1153022669609173012) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 6936723459416915230756) (lf 1597573)) (node (lf 7315234859) (lf 136350381604984) (lf 7315234859) (lf 7315234859)) (node (lf 119310502109321) (lf 1144050653250650158) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755017) (lf 1062965523153518652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3359063) (lf 1099008062591434790) (lf 11476770955)) (node (lf 3959873587) (lf 139646432968734) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 927843786141843514) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 1153012773199069192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1499287) (lf 10939269150) (lf 1153024871048380472) (lf 1499287)) (node (lf 16711622839) (lf 7527172394363048755240) (lf 16711622839) (lf 16711622839)) (node (lf 974871) (lf 9371900862525073948744) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 7231862344203410636812) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 918841538850160698) (lf 1099008067020619880) (lf 30239724216359)) (node (lf 12819316918) (lf 8855392013067104190508) (lf 12819316918) (lf 12819316918)) (node (lf 778271) (lf 140752454778892) (lf 778271) (lf 778271)) (node (lf 8523833451) (lf 8560136005003482988558) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 1098976176619536420) (lf 2483134469)) (node (lf 59927477723149) (lf 92367298560030) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 1080963973643763766) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 140752455237700) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758734477) (lf 3228003) (lf 8781496949281563050026) (lf 13758734477)) (node (lf 4094107685) (lf 1080977167783411742) (lf 4094107685) (lf 4094107685)) (node (lf 62127843434569) (lf 954873077803057216) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 6936804508817045258248) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 972878684649324680) (lf 92369915854888) (lf 1153051259327840312) (lf 972878684649324680)) (node (lf 103916399583387) (lf 1144006672785571880) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 1144026463994871884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800691) (lf 1098971776962347020) (lf 8523800691) (lf 8523800691))) (node (node (lf 22542605918217) (lf 116559171977280) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 918836583665713198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1004410478975811604) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 140753864081422) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1153024869706203172) (lf 1105927)) (node (lf 1062952877763625100) (lf 116553870065694) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 9371900852629469298742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 6789032397843495747592) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739465) (lf 3457393) (lf 1099009162371514410) (lf 1006739465)) (node (lf 105015777091763) (lf 136347764326430) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595533) (lf 1117005965339246656) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144045712696983758) (lf 1153025967338799112) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1810581) (lf 107214597963822) (lf 1153035866433257532) (lf 1810581)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 761883) (lf 1117009264142909524) (lf 761883) (lf 761883)) (node (lf 1693419988264484952) (lf 8707709956493916209164) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 101716168335525) (lf 1117002671837872200) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 139646432968750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1062972118612672548) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 1153014973027663892) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4899282953) (lf 3424585) (lf 1153019372282200102) (lf 4899282953)) (node (lf 385069) (lf 918836583665713182) (lf 385069) (lf 385069)) (node (lf 130306960629901) (lf 1144016568389730362) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 3539325) (lf 1153025970157371442) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 7600878305864728363048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 1144050653250650176) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363537) (lf 7010402336126691033100) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 417827) (lf 8322048046) (lf 1153035866567475262) (lf 417827)) (node (lf 69823350956087) (lf 1144008871808335916) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 1044951121154342920) (lf 2056395) (lf 2056395)) (node (lf 136905641107641) (lf 1153051256375050252) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 90067113590792198824411146) (lf 116561319559252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 1080977167783411758) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 134154580017202) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 8707709960891962720276) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 6789167521225479897124) (lf 1597575)) (node (lf 33538124898317) (lf 139648916504700) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 7527109351664846848054) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 134155385405500) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 3440987) (lf 8707664936990316838954) (lf 13624270987)) (node (lf 133603213631667) (lf 109957605818398) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 9150539925943575281722) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 7674611221371986198536) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12416376981) (lf 112163272884254) (lf 8707746009480191049784) (lf 12416376981)) (node (lf 34638710399027) (lf 8855355982071061905448) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 9372026963314640552008) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 1153011673955860492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811120682653817520134) (lf 1080971125435793466) (lf 1153052362329145452) (lf 88859811120682653817520134)) (node (lf 17047216310) (lf 1144008871808827436) (lf 17047216310) (lf 17047216310)) (node (lf 12986944728738600517712) (lf 1004406080526581774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816699) (lf 1153024868229808142) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 103915460059277) (lf 837764092583575582) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 900819987475267638) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 140752455336016) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2080497671) (lf 3228009) (lf 1098982774092054570) (lf 2080497671)) (node (lf 1387141674337452068) (lf 116554675683358) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 7583965263) (lf 109959484866624) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 1098979473275420680) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 900827139132686376) (lf 8781505966376422457404) (lf 1269907)) (node (lf 138001528610987) (lf 900814488306303020) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 9371900865823608832078) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 8707664920497642422284) (lf 16712130803) (lf 16712130803))) (node (node (lf 7046766631) (lf 131952334995520) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 1080966172666970158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1004393987374891044) (lf 1892547) (lf 1892547)) (node (lf 141304358985975) (lf 7010501419716539875348) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1153025969217847332) (lf 4765048839)) (node (lf 7449468971) (lf 8321875998) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 9372026953419035902006) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 1098955284019249160) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435940873) (lf 3408249) (lf 7674674294856513683506) (lf 5435940873)) (node (lf 105015777091751) (lf 819747494782418984) (lf 105015777091751) (lf 105015777091751)) (node (lf 131955422773452) (lf 1080980466318344256) (lf 131955422773452) (lf 131955422773452)) (node (lf 62129856913489) (lf 8707800026287440527368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684796045) (lf 109964249595950) (lf 1153049060572987452) (lf 12684796045)) (node (lf 8389140541) (lf 837764092986343468) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1117024657305698416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419987324829752) (lf 7674701295563557027852) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 128105521160359) (lf 1144024269602144328) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181639) (lf 1117002666804314158) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 950362886608748582) (lf 16443580645) (lf 16443580645)) (node (lf 17249059056) (lf 7674647256766074994708) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 7010609516003201613862) (lf 110512261111943)) (node (lf 7583834159) (lf 1080966172666970142) (lf 7583834159) (lf 7583834159)) (node (lf 8707854109071898132620) (lf 9150485882748046737466) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1153002877594271752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220755) (lf 3441023) (lf 8781695112063214223410) (lf 1220755)) (node (lf 4362543159) (lf 7527109343968265453608) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 8855355999663247949896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 6051198665889813790732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1466531) (lf 100066497396790) (lf 1098992671441682500) (lf 1466531)) (node (lf 34638576148527) (lf 900814489917128748) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 950349690724188172) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360920) (lf 1098968478561632270) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815948431499) (lf 1117009268907638868) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 116554675683374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 1004407182856798264) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1153025968144105492) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 8781695095570539806740) (lf 155655)) (node (lf 1053936882281627786) (lf 131954482479200) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 131948912312366) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 140752455139384) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3440975) (lf 8781496947082539794470) (lf 1138699)) (node (lf 925741) (lf 112155286831134) (lf 925741) (lf 925741)) (node (lf 100948774286038799349235726) (lf 9150503897146556252218) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 8560027915313891016712) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408773) (lf 107213926793246) (lf 140753864376370) (lf 14295408773)) (node (lf 4362543145) (lf 927833887450071080) (lf 4362543145) (lf 4362543145)) (node (lf 729159) (lf 8855365006862502707272) (lf 729159) (lf 729159)) (node (lf 1153054011731804368) (lf 1098959682334261260) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 125905424130181) (lf 954870335600754742) (lf 1153051260133146692) (lf 125905424130181)) (node (lf 69823216705567) (lf 9371864818334892130348) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1004406080392364044) (lf 8389369933) (lf 8389369933)) (node (lf 9445854496202495295672) (lf 7674611224670521081870) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1098971778572959780) (lf 1597587)) (node (lf 7315234853) (lf 92363272028190) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 837769594571014198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 1004417078864248894) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5167489035) (lf 3440993) (lf 8707691958588081111082) (lf 5167489035)) (node (lf 8929061901273685835922) (lf 927853678659469342) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 102262903668794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 7231925392399170682888) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1515669) (lf 131954482479134) (lf 1153035866164822072) (lf 1515669)) (node (lf 94905178124558541550665754) (lf 927833890537193512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 8855365009061525962828) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 1153012773467504652) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 819747502366670982) (lf 1144016570873266234) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702584) (lf 954863182198259758) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 134154579722254) (lf 876645) (lf 876645)) (node (lf 1711436586065690684) (lf 8707800029585975410702) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 7010609514903689986084) (lf 10000375941)) (node (lf 130303739076749) (lf 94566321848350) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 140753327874156) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81605370723245044522893318) (lf 3244397) (lf 1153029268155433002) (lf 81605370723245044522893318)) (node (lf 34638441930791) (lf 131948912312350) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223437) (lf 1080976068271767616) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485263) (lf 8707709954294892953608) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269909) (lf 819749701120606252) (lf 8781532987974186729532) (lf 1269909)) (node (lf 9224227824150620029082) (lf 1080958476085477420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 9372026966613175435342) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247))) (node (node (lf 7046766629) (lf 13087244352) (lf 7046766629) (lf 7046766629)) (node (lf 117111478853765) (lf 112155286831150) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1004406082002976804) (lf 1990851) (lf 1990851)) (node (lf 140204578889919) (lf 1153011674492731412) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1153035864822644772) (lf 11208351879)) (node (lf 7449600047) (lf 954863182198259742) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 918836583665762362) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 6567680476157833232392) (lf 16846266603) (lf 16846266603))) (node (node (lf 663561) (lf 3539321) (lf 7674692309255023198258) (lf 663561)) (node (lf 135802505322675) (lf 954855485616799784) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728707) (lf 136347495694400) (lf 1728707) (lf 1728707)) (node (lf 7584161873) (lf 1153049057083326472) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399830) (lf 13087014958) (lf 1153052359107919932) (lf 10551960982613777399830)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 950349690455752712) (lf 1810587) (lf 1810587)) (node (lf 141303956299961) (lf 1153029266142167052) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 128105521160329) (lf 1144026468625399884) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 112156629106734) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 950362886877184042) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 7674674278363839266836) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1153051256911921172) (lf 1138821)) (node (lf 3020251173) (lf 131952335093872) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 1117024657037197358) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1004417078730031164) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3391829) (lf 8781587019075087368230) (lf 5033517067)) (node (lf 925761) (lf 131948912050206) (lf 925761) (lf 925761)) (node (lf 131405666967755) (lf 927843784262795322) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 6936723444023752441864) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 107214597963806) (lf 8560136028093227171896) (lf 3691241495)) (node (lf 11511308769138242404392) (lf 1116985074618204200) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778263) (lf 954873078608461896) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026913085091496068) (lf 1144014371850010678) (lf 1153051260938453072) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 927836089560449068) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 140746884276236) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 8707691943194918322190) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 7010564478907416199204) (lf 2483101701)) (node (lf 33538124849165) (lf 92365419511838) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 927841584031465526) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 140752455188542) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472331) (lf 3539297) (lf 7674692304856976687146) (lf 13758472331)) (node (lf 4094058533) (lf 112158508154910) (lf 4094058533) (lf 4094058533)) (node (lf 62127843434573) (lf 1116994970491748410) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 8781451894593591590920) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1515657) (lf 13087244318) (lf 1153049060304551992) (lf 1515657)) (node (lf 103916399648939) (lf 1116985074618466344) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 954875279510765644) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 7231889365801174908940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035927981061849222) (lf 112163272884288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 100063880069166) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 950352989795991572) (lf 1892581) (lf 1892581)) (node (lf 1711436585126035516) (lf 1153049057485979662) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8707709969688055742500) (lf 13221666949)) (node (lf 1062944631225090188) (lf 4295344158) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 9371873831031705026614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 5239505895649074839560) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13825597578) (lf 3211631) (lf 8707908131370195288106) (lf 13825597578)) (node (lf 30239992635415) (lf 1117024657037197342) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965257) (lf 954876376337989696) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796814) (lf 7231979435594699227144) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12684845205) (lf 107213926957100) (lf 8707800054874742849596) (lf 12684845205)) (node (lf 1548349) (lf 819749694476828716) (lf 1548349) (lf 1548349)) (node (lf 2040025) (lf 1117009263874277460) (lf 2040025) (lf 2040025)) (node (lf 9372063017957968363702) (lf 7231970430594467725324) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825541129) (lf 139651063988288) (lf 3825541129) (lf 3825541129)) (node (lf 7822338331541218279556) (lf 131948912050222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1044951123033391140) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099733975230) (lf 8560054943508725055508) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 140753864261668) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1144014369366392862) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1080966172667019322) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 8559928836122088685576) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3391869) (lf 7674701316454277955634) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 92367298609192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 131949717749824) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507192107217) (lf 6272532573176966791180) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 303139) (lf 136352529055790) (lf 1098986073969164350) (lf 303139)) (node (lf 69823350956091) (lf 1080958476085624876) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1004406080123928584) (lf 1728715) (lf 1728715)) (node (lf 141303956283577) (lf 1153035863212032012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1044936279962468488) (lf 113260637421646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 1144026463994478638) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 140752455024682) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 7010609506107596963860) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 7010510435711887654948) (lf 1138823)) (node (lf 33538124898341) (lf 136352529088632) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 139646433460270) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 1062972120223285308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3424599) (lf 1153051258119880742) (lf 13624254603)) (node (lf 7717969971) (lf 918844280247222302) (lf 7717969971) (lf 7717969971)) (node (lf 131405666967695) (lf 9371873833230728282170) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6567806576947399835656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159251) (lf 13086752798) (lf 8781505964177399201848) (lf 12282159251)) (node (lf 16711622825) (lf 900812290893873192) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038938879508502) (lf 1080973869248675912) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 7674584201973245181964) (lf 16846315699) (lf 16846315699))) (node (node (lf 88858040197222780681601030) (lf 954865386523361338) (lf 1153051262549065832) (lf 88858040197222780681601030)) (node (lf 139650796044470) (lf 9371900847131911159852) (lf 139650796044470) (lf 139650796044470)) (node (lf 1827023) (lf 950349690858405902) (lf 1827023) (lf 1827023)) (node (lf 8523833403) (lf 8707709957593427836942) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 1153019372147982372) (lf 4630618117)) (node (lf 103915460059301) (lf 1144006672784883742) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 1116992771199598646) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 1044951125986181200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3342691) (lf 1098981674580410410) (lf 918828891447050372)) (node (lf 4094107669) (lf 1117005965339246622) (lf 4094107669) (lf 4094107669)) (node (lf 5436465225) (lf 109957605818432) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 7674674271766769500168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 878301994170105896) (lf 140753864425528) (lf 1269787)) (node (lf 138001394393259) (lf 819749693805674540) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 8855392031758801862734) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 1153014972490792972) (lf 7986896951) (lf 7986896951))) (node (node (lf 57727112241189) (lf 116561319460928) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042054213) (lf 927843783054671918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 1004417076045676564) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 6567779561946705330196) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 8560145024297365651492) (lf 2617319431)) (node (lf 3154468903) (lf 6442827806) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114897932) (lf 1144014369366736950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 6936606350433440595976) (lf 1925227) (lf 1925227))) (node (node (lf 122893) (lf 3482023) (lf 140753864310826) (lf 122893)) (node (lf 101717107957927) (lf 139646433460254) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 113258019799104) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 7674728314962298044424) (lf 1974385) (lf 1974385))) (node (node (lf 1548429) (lf 102265520603182) (lf 8707908141265799938108) (lf 1548429)) (node (lf 8389107771) (lf 8855256905078282829868) (lf 8389107771) (lf 8389107771)) (node (lf 1007691) (lf 1144030862041382996) (lf 1007691) (lf 1007691)) (node (lf 1693419988264484920) (lf 8781496932788888633356) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 92919941079177) (lf 109962102538312) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 927851479636181038) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 134154579902500) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969585) (lf 6789203541226405904404) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 7674674288259443916838) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 927843783054671902) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 7600959380553625829434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 7674512142180183867400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 1098992670233722930) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9150404808059149271080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 139646433460288) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 7674485122781442850828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351843) (lf 13087244334) (lf 1099008064202047550) (lf 1351843)) (node (lf 35738356146207) (lf 7527172396562072010796) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 1044957718224109576) (lf 1663131) (lf 1663131)) (node (lf 141303956185305) (lf 140753864065036) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 90068884532267570048622626) (lf 1080980469741125716) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 1117005965339246638) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 140752455090226) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 1098981673104015380) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 6936741473815424745508) (lf 1204363)) (node (lf 59927477723179) (lf 139651063988348) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906121) (lf 7600896327959819272246) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 140750105501756) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3490139) (lf 1098976177022189610) (lf 11476885643)) (node (lf 837769598262853778) (lf 1080973869248479262) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297862) (lf 954865383906115642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 8560054936911655288840) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237129) (lf 113262784528414) (lf 1153029269094957112) (lf 1237129)) (node (lf 34638710399019) (lf 9150503887250951602216) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 1117002667073142856) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 6789149493632830849036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 100616656707719) (lf 1116994973108994106) (lf 140753864851564) (lf 100616656707719)) (node (lf 139650796044470) (lf 837769590141796398) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457348696) (lf 1004407180038225934) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846315707) (lf 7674701296663068655630) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 8707691955289546227748) (lf 9463472261)) (node (lf 130304812884139) (lf 94562295316510) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634004080183119200394) (lf 9150485880549023481910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899561) (lf 140753059340392) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154370575) (lf 3309929) (lf 1153025969620500522) (lf 3154370575)) (node (lf 1387141674337452052) (lf 1080980466318344222) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 53331750395977) (lf 1144024264971190336) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 1153022668803866632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269899) (lf 107213658783784) (lf 1153025970828460092) (lf 1269899)) (node (lf 102816351084699) (lf 918828887084220460) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 1080977167783559246) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 1098976175008923660) (lf 17114800375) (lf 17114800375))) (node (node (lf 57728185999399) (lf 131954482479168) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 1116994970222805038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 950352990869733412) (lf 1892515) (lf 1892515)) (node (lf 141304358985967) (lf 7231862348601457147924) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8560226089090658467876) (lf 9597689991)) (node (lf 4228243495) (lf 139646432821278) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 1116992771468492854) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255299691) (lf 1152998479547695112) (lf 8255299691) (lf 8255299691))) (node (node (lf 663567) (lf 3424633) (lf 8707691962986127622194) (lf 663567)) (node (lf 105015777091735) (lf 837761893560336424) (lf 105015777091735) (lf 105015777091735)) (node (lf 131955422773448) (lf 1117009263874179136) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211049) (lf 8781587002582412951560) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832279693) (lf 112163272884270) (lf 8781713131959281877052) (lf 14832279693)) (node (lf 68723839311917) (lf 7600896322462261133356) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827037) (lf 9372063014101892137072) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 8560145011103226118156) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 128104447402121) (lf 112163273048140) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 109959484866606) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1004406082137194534) (lf 15638241477) (lf 15638241477)) (node (lf 141304291852528) (lf 8707664924895688933396) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 11342520453) (lf 3490125) (lf 7231970444888118886438) (lf 11342520453)) (node (lf 925743) (lf 1116994970222805022) (lf 925743) (lf 925743)) (node (lf 8707854107422429315212) (lf 900822188377571386) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 6125057697579801018376) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295408787) (lf 3473791) (lf 1153049059901898802) (lf 14295408787)) (node (lf 3825655849) (lf 7600896320263237877800) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 9150503904843137646664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464107210014928) (lf 6272559594774731063308) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351717) (lf 107214598045750) (lf 1153035866970128452) (lf 1351717)) (node (lf 34638576148511) (lf 900814491796176940) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1004392886252634124) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360888) (lf 6936723447322287325198) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 129205167038635) (lf 116559172304980) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 1080980466318344238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1004417078461595704) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 8707745989688981749780) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p37914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1240c3804d1cb639dc116822901de3b747618ee10cd6082434f832d0e0e3b443b782cd0e42066438588230fd60a6293ed279041a05dc8ff5279841a05dc00780950322396c2f3822d1db948061878ea902ee49e4106927b1d6e07549008e90a4f705dc15692719cee49c47705279861e3aa40bb92351d3a47ac0ea81d91d6e3b6c15482ad1d8639dc770804d0bd6064412182451cb63b7404485cf0dc619740fd88290fca230c3449277888211348ee8ed6a46b05dc91a8ed124e63adc0ea8e9104c6098476f8e6d0ce2026c105832d24eb3b0c15881271ced49ce0bb82a9055a3b0c73b8ee1046e49c602685eb032113de27b84fb0a6a10941d78069093a18241f4523582ee099c12f82651dbe3a44736867103aa026c75b8207055208dc761430f82ee48d473b804d061e49ae90b8190a41b483474e52698cba07da187d2351cee0c3c0938eb6909b1b5c27cc6cd0f8a3b8a187d2351cee05dc187926123490c3e93484f91d3a06140d882c3053a499c92988290fca213493582451d860e9477087210ea20c3a937c69d24db199c334857aa4d713e474e926724a620ac3f3881f10521f944348831058649a491a8e7724d60d8c761526b9dba061410681b1074a3b8414886d70dc646a476d8ee30bfe07643b58e91237647e40cb819907d613b427d8001001216941de8ed6a4a708349295267a4ce3a72934d2351cee03c4931c17724c5499e8f5825905ca3b42932c1d905ca3b6c76886e307460a4292ace9d041a06c492a44f9a46a39dc078817709f2498e90c8ee089f3061419c8341067e07f40ff84f924c31c44770525f8522496e40e88e9106113e677081a582ee4694078804d1ae235cc92d81a5076215ec27c8726834b172c01481a50b9600a43a6925d82320bda92dc1770622469291ac1b1246a3a74905820d046e08ec0c28ec31dba0adc75b8ee103aa078c3888e911db617dc2e786e324b60ce4768825f07420a4441a87e9117a18843a88720a4b71c440bb82a106261c8292bc01f03fa0a92905d21702ee0644007801124160a942e08208a41705dc0c8804924163adc07c832f067e3b8492b831323f2162c0b152518092396c0078177045208b47618edd246f0cbc91b522f8426085472d8edd009248ba91ad23505864944770925782ee17ac388819100220a8a928c18524a2495c75b52598e221c8292bcee10e221c843b78ee2a46b07cc0d89235041a494475b925583aa078c74891eb1db617dc0cc881f0fce20ac929d24903ee396c32e82471db949460c2820d03620adc7618ee1048609143888e5b1dba022432e81fb10521f9445c88c3249e076476d85cf0dc61a24220844d0e423b5c3a8923d07d6189a927c2fb03de3b8c926c76b0e4148d69258eb7056e3b0c91a8ee0a49707cc0d8817703aa078c74891eb1db617dc0cc881f0fce20ac9248e5b009206442f38edd0cba08540fb52498112084c0fa5235836205dc2f587110322004400a802b0092014490c8e5b1dae0cac04482131da209640fa882910561f943f38831103e491c74881d503b23adc76d83a30522481c36b86e3088248d2923c1990be217e490385cb1dbe11343328edca48b207c921c8eb1055210633582068fd71fac420524182ee064291fd2310fed48f61d680510bda0f4291dc3ad00a217b41e9523986721b4a91bc66b041148d63518edca46705dc2f0818aa46323a4414522f8bce0642240c1511cb511ee240856308f548b61d683d50052163421c847ca45715342145229a3b2058a913c0ab1192489645087fca4471514910c58b0a01487e3fd921d91b221b290dc019003e032290cc7110549485e2f58ee0a42b05dc0c4521382ee01442f6818ca423231c901c8d9102d25464a882ad05663adc742818b03aa480a907c67501420822906c32f1d85482e15b82ad1d863aa4770832f0bd61c4415280110321482604492070fca2074414819903ea0b0c14a831b053e3aa2903c7f7015548163f488b50b59480e7488951167e48068f5826104c639b476f809b23ff19c410346a78d1220a447488c28d471a8c2d886a6a3fb05cc02c826b033547ee47c880681a3177c32540cf819e005c06851f98e221c928fbce851d860aec73b51f582fa04f40a082a4a3e7015c2fb819aa3e304fc8f7c0a10af547b6471887791ae21da8f5ce9104ae3a7232ac01d001a17a41e946538caa16bc3294b6f84fe09d45b751e9837a06cc7434e8b9cf60acc74551cd8b2e47328f3c413080614d28f2c6710d9d478e3398206a3c319b436551df869610ae3d0879f0b951096215851d084947761d684fb0bd20f52337c1770bda0642336c66f0cda15ea8edc54d0269476609e813f0051475e452862991e2223a313c6290b4a189a8eac8f11149474e2178450a3a3166429a87bd0af5143e28a850f0f69473e2cb83dd086a134c25051cd87ba12928e5c79d0fa1472621a84768da719c410546d18da616e436851c78f6a471640788ad1201470e3a685caa383080c10381410ce646fe33a857a868b0cd404f820886870d142bc8342a37b17cc33086b6a377177432551b986120d441d351b7852a0b4a8dac083084d46ce1b991aca363163c29c857d0b3d46be1b4829521dd46b60878166a35715fc2638450a3533b7c36d8edc8127024c04b857aa34f01340c851a581e20a8a8d1c16f0301) (ReplayFast.packedGroup 6 0x7e440a8e9d11d619c404d883304160c6c1978ec307420a441c886d70f621b3227cc17d000e3a1410682250446083c72d8ec31d3a0254197820283eb05f40fa9261054507d6414817d01e207d427c80071d0a489c111820f2419489e18d80071d0a05bc0fb922e83eb001c74280f110522074748816f0b52066c0029227063607d4917ce9d065e47da0fac16f041e07d2913c17d09f1485e36b869ca417001c742816f05860b5c74881b30331482600c829ea4030b6407982a2a3bb1b5c32651a98ee61c828d3c5450a6925462ee864e919713ec39448bd80da06b245bc60f0a691e1e02791dc8eff1dfc28f8786916b236445e486d8cca1a7a434c067035d21361f5883f888248f23fcc8eb0ff120f6416882123f91f8e3f1800a9077179c34f482b8be61b7c31048238ce615ea3fec3ad07ab11cc1ea47f782ee469a237c46f08be15ea3f8c8e910751fbe2ba847c8fd719642f987ea831f05dc0c747eb8d0e16b446188e91161063e2f0818e8fd3179c3f3c177031d1f9603485348e170eb41ea46a780da14d20c4c1770092090c0c440098cba05cc044844d00111a3603381aa859b23ac41941918352181476d418b8bd603be0bb818a80131a9c0fc400782ee03bc003831b059a06441069217031e00447708009243208ec1228ea91d3a0c847614657806e022424ec44d244e1a22166c2cd032303bc003831b02ee3b842f581910022013490c8e771d520ac41b28ec2867f0c6c1b242cd81de001c18d8177041a0cfc74e849d1d520b3475b868d1d86090c1228e5b1dba022432e8657058613e2346c31b063e3b4416a84f9a4c20a82166c49d1d5203bc003831b02ee0b3476e82451d860adc73b8ee109ef03c490c42cd9dc20cfc74e820d093a3aa41668ec30486396c044865d030a06c40778007063605dc38882a124ce07e441487e510624994927449d867e3a7410680ef000e0a541908ec30486091472d8edd0112197432b8eb71dc20ab473b80ef041a0cfc00382951d3a0c8476182431cb602241228edd0cba195c75b83231da2060c0c281771ae235cc93b868d03b23b6c2e786e30d12230c3f2882903f2096c12e8e6d1dbe019c30581af05d60bb427b87271ae235cc2e084f90e121f1439486d50eda127429a44f98b8213e2346ce9d0cba06c474891eb03f220a441587e50fce230c40f924f033216ec2e085a50bf21a244268ede8caf3a740d881d503c63a448f58edb0bee066492281f8867f060c10681b101de001c11d823704723b747618e5b06ae0b3475482b124e648d414a8e771d6e3b840ea81e324ee3a4476d85f70332173c37188270d1a0c3e3f888ca859b03bc003835103620c6c0bb830f01e239dc15b8ee11d6e1c440ea81e305423a4476d82c305aa0b32187c0ef000e0c6c93142cd9da217dc371825f116e0a420d2c8e9103903be0bb817102e605d47488e9d1d5203bc0ea8eb7059a061411b8ec3056e39dc77080f124321c440fe81ff06720d0419f81a4859b03bc0ba8ea902e63a740bb920b24e103be0b98e9d02ee0b3407785e70476062a166c1751d5205cc74e8177041a49440c4400782ee001c166820d031606242f380491dba08b472d42cd800e0a5c76b8177059a179c0c5818f048a091c11d8011002a00ac0268ec31cb63a7473b8089056e0ac47708eb71d521c4415182c324ce0b5c9298e91105220ac3f287e7103e491c39081bd0ee63b6a166c00701dd07ee044844d0d4e07ea14bc17700a217b40c740ef9dc2002676e81770bd6062c0c78011002a00ac0248051009a396c76b847b1cee113407780090cae196432e8edf1d3a08dc76182b705623adc754871124320a8c2e5833905ae17fc7688e911db606f412f8ae281df3b7436b86e323523b6c77185ff0ed61932004cedd0baa11341d485eb02ee1a2446388c90fd21fbc43687fd077e13b405580891d3a08dc76182b705623adc754871123f20c54151400783620c3c754920100123adc15482ad24e649ec7618e771dc23a7410681850306090c12292531cb63b74414882b105a19743f287e70fd220c4461881f107e49dc00382910d120bf42d285cf03323b6c0ec8e90800f06c43718edb1dc607649268e910e160b1414c8007032d00261878ea901de002411b9274830f230c344400981de1fac0f18edb03aa3a442fb9201061e3aa40d88e9d24aa494c14b882b0fce207c0cd8009030e3b742e78822830f075474881e31db617dc0d8920101de3a74929882b0fce207c0cd8009000a000441687e9116a20a43f287f7061e3aa492a8297030606143f58245048e3b0c72d82b11cee3b840c38ed723ba110405541878fee17442d686570cc23b7c0c380ab08821a720c3c6ed1dc503be3f581e31db6075474885f724020c3c75481b102ee48bc0078011005601240288187009a396c76b8e77075217441588ec31dc203bc74e924b2492482414b882d088211343f48edd116a16b432b86a481df03bc76b85d1075217dc4a8866b04121a9434f832d08821b5c76882cd0332207440f87e50fce21a445c883d077e188414c84ed0ea21c2c39249519dae396c76e847b089a2542917c17724d522de41a819910431fa44104823a4d2197441785ad0fe222da3f5c177041a1fac9178e9c8fd708340bb926b24fa49e410681e31db6075474885f724020c3c75481b102ee)) (q (ReplayFast.packedGroup 6 0x16ec326532d8b2e0f7429a532b881614d2994c3b30cf211ea993c3b516cd4c96479887f915a21fa991c5e10c9d4c8608a81348b3f163c2cf4305860a1ccc3ac487591c221d2975c5930f2e4baa98fc75b11b623de47c859311ee1ed298ec7970b260e0439d87b4a4d749ac98dc50b0a12471a98cc743062a1e12959c679256513c627184f0a62f0f641fe531581822da28e7c7850c0614d23f6d1cf16d1002e00588a10fd947fe0bd91fea6270ddc5a651ad8b2a0e348d648bd8b3222f2988c0bf16754c3e39587330a6a4c3608a8b4ea57f0f7495f4893915a224a401c8671005220e47c8882908305ec420530b8efa4aec932530989b211ea913c4e5244d4c1e30e854300ea0f6425b83fc91ab235c46a53058a4214cc3c053038e8218ac3be53018a6a1df432183e8a5ff135c8e6524b8b2a492a477c75905e30bc44775249874e492493c52fda3724bbc97dd27b10bd4be61c391c78b26471a97bd2e70eb14a362c9928ca5eb10d42bd52f38f16499a978c3530f22499a96bc54125ad4b4e2c785810f164b4a178c8f111b90bbe177853305e14bbe3c892a2a5974b2c3aa51c7a38e059a279c4e309e54bb61a983a6917b0e4c45e52eb8e5e0dbc94652e9892e033a973c62911b94b9609c92e2a4cf163c2a0858124cd488e2729222a5c70b4c423c327108e21464788850a5c3138c1da84eea5bf00fc05b484591f2211296ed29511b5225647c88950a2d4b6e3a287490b9548862729220a5b3156c947486590ce219296bd25123614b5647f888991ae222256dc595071a2b6a8dbc733060246da969c7b5252e167a2cdc53f0996166a968c4e90af54b3e3a192cd8a9e1e02965c51107f94b163c5928e95b71e2c96291ac915714fc266859c900f217443188f9115a201c4558adb02cd204643388109093238442452c98cfa467a963c7410e7a172a95bc797256e4b168e2928ea497492c0b352c385260d1a960c85d10c623e445688071156059c2aa859ea5170dd49459292a57f1b1424f52a5a54a201a95ec79b0f32172a95dc4e90f321c62280c4e50b12140295cc4e50a014abe272858b255d4ade0879278a56b176c34f52b3885a11fa27ec4e509f94ac645688aaa55f041428052ad81e20a7a955c3e10a69499631b926495b7142c2cf4ad995b609ec56c52a98f220d4c3d452a78d7a1b042e5527786ba49da935c59324d54a9647c88a2a5470d5c3d4526b8b3e228c47c880711ee49aa943c593250d4a868d8929f874e22ac4568862a53b0d7491c529b8a96190c3c252998f1646c4947929791464a5647c88f6a527164c39d83750f694a4645191b0a51f164c39d838d0f694a363da928b91ee23e442e83a6a5130dec2ca92878b0248e493888ef0a1223c4452859ea50b04e43c88595021e0a541bf832710a223c44048166a5071cec1ba9270a503040c07e8028a4ff0f74214527da3aa1ea293dc8f111dd49e62ca836d0272059a93bc7a923aa46c293ac295064d49ce271853909e6475c8d852718b261e2c91c87b511de23c447d526b82ce14543da52678f52167c8ead1d511dd499639f85990c56172c3cd86bd0f99498e272871d0cda172a92ac37324aa498617e83a6a4ab165442e885f11f223c440388ef2366494e2ad87a8901f22b440752518eb2493e45588ad11c9492e1d39249900e23e442e5247822a1d2c17952398f161ea291bc5470f0148d61ec83fa830300f40c0522f8a8a162c27f52278b120f0427f520d812a47fa306c60f0c1a14d2905c6710d9922f63ce874b0f9d22de0bc860f117921be0bc88b705c614d4307886e916f05e40d483190e8222da904c5c10b8a03d415252018b8a16e403081aaa3ef05ec1a291ef040d232e2f488caa3d7176c32651a98bbe479c3284edf847e0d92434c60510d13b762f186a49d6f027c2bd419183223adc3f5c0071d0a0ad476180071d0a0ae43f54edb8cd6081276bc5c10d3d3a462a7873f0f0513de0be84f684df1984137808b03f12366032853484d7022c13581f890df01b40d542e985d214d242cc09b040d20ce0be8711054520a6450886e903b0694409481788c611d42bd47eb82a639da27cc4610af5120630085ca87231b643f542cd87c200a20fac089015506460038e8503ea06cc74881b105ae05f40e3819083eb07d41c8831b05ae05f40038e8524c212040d381af03ba182c76d8edf0ba61b7c27c8e9d065e0ce47618ed10446099c16644f982fa001c742816f041e097433081f7105a236440b81810072469473b448185ae0f560be801905450e460fa82d702fa0e442dd9209035d0e460be82d705410b361c883a1102a0b3414841f582fa3a440fa826123d6098c12f8e6d1dbe3b4404d923883eb001c742816f03ea23a440983911d8613e424083d5030112067708711090113e60be80071d0a0834112820f044e396c74e8edd012a48da240c0071d0a17342e991a91db50f5601c80351cee057472d4391800e3a140b7834f04463b841c88edd0bae06048fb803509010e460be87112402001c742816f1ae235cc2f18391030247dc2ec85d3234a3b5c76d82db075a013c27d91e707a50e462f180071d0a00ac01e8039006a3b5c73b8e5b075a13ec1ea41f59d2207d442c8829103a05f40038e8502de0b0c90582d5032e17c42d285a90bf23b44000800500b23b7c73684f90302) (q (ReplayFast.packedGroup 6 0x4a6c3eb8b7509de1e2c1d987a508424c2426b931501d11fb626c858d00f602042a6857d0a72252c4a787ed0c26190c20b840b16e24db4014859f09d6229c44b87550e5e4c3c9e4c59916e91fb651f87ed025e13642c6808315b201ec2a6853926ba0ecc9b6842107ba2da406584bb1f1607447d2536f8e861cfc9b78b4f071a2dd29e3c88911514f062898486a3e703048f9536596d615342be8539147e4f045b384c70b3a228c4538883112e4d945b8935d07664da4211842709ae184c5b48755018210bc2888486a6d30f7498a9368a6cb229431488a31106153432193c709ae2da4060936926c94f062a6853909b24f0425d8b6907ba108c1d9935ca78328fc3f684d90a9a15f429c859d1146229445391fb110618a444b93b5278e2dc49ae83b308460f749e08b68a78f190c21283b3111d4f161bf813926314f0e39e82a0a78314c41eb91db11c20bec9c953bf8d564ef624584890a264eee2ac8164a7730f7426e51b786fe46da9dbc6650d414ed607c84f2a7674bdc27953b180960f429d7c71723494e069c088fea75b121496a87b2a757024405b537389ae4dca9d4c87507f54e9e39f87dca74b11549d1c5570f494d969b28426a74315d423f539f83421d3430848378e861e12005c291001620da988d31102c94e7606088e0a7371e743e753998f9e1f341b386a902d612249cbc88910194aae03292aaa72b1e2c3d953938a2a1d629c8c0b901d14e3e21b85caa71b155c3d9538b8ab6164a9c4c093016d4b668fd9295235b4b648d647ed817203043f653878b964e1621d86bf093d4e0e32c85cf0c461a2445888baa7032224244537f8f161cbc3d9537d82ca156c3d2536d815e4db29bdc09b23fd221e405888711c14d861c69361251d4de696d87cca6ef1e5c9bac72f0b25126e336849b087d4dce1ee84a0a6e30ed49ae536f8e561cfc9b7536987ae0f749b4536fa5a62dd29b6c43908f14dae39792d2a6d34d345b44b3b808a0f3a433c86716754d9e2f1869ea6cb0ecc2775363886e15ea478c11911e14d86480935f901e05aa9aec57d111e46c29adc629114a167a9acc845236d4d5e24592d50f6d4d562788629114a16729a9c72f26a31e2c2c9534f8bd20f42973d2e709dd1ca621a849e8e471ca42d98722a69b10bc243534b8ab2121a9a4c5d32345475e2be859d23ae13ca9a3c60b035d4d1633686cea6871dbc95c53418e961f3a999c5df07a149760cf925c87f30fe43aa48058fc62012337c0510cdd0fe628883f8a4ef162c27292ef0eb22d7439585110e5e05045ba859924ed4b0630b875ca57f47ec4518298a4ef1e741c9857b0faa10b435486c5090a2da2939c42f090949a602783d0a4cb116c2bd52638c92109292bc7430f0548b61ee8420a3e712845b451e987ae14441ec87b316d21aa425251c18082011427f4edb82322dbe031853491f30f2427e48f1822e00a2475c04f245923a638d926291c3164499941fb8baa07ea46fc58124ed163e2c792c0900f163c40348d782f64702469c7d724c923362be92728013088400448c589ae4afa455c58f115506062ec8180918305ec76d426b82e209aa459c1bb23d122b6010925690cf09ec5b747b5838247ca2d1c17324d105a62ca8168832f05c40cb42998b1e168a0bac1750531066e0b8819a833305c40cc41f982e607e20fbc17303ed0eee1d483ba877b0ea41de43bf87520efa243c591090d16862c785a08b27164c3da416d8b2a05b20b2c59502c905ae2ca816a8f6f164c3db47b38b261eca3ddc5930f7512362c8848c8917164424544858b221212244c5910911215e4338856913322b444c489b91d6226a435c8eb10d520564758814916323ac462487d91ae21f228bc8e10a2d225e47088de90f323c443c487b91e221ea421c8f11085216e47c8896909f23e4427443390b610ca450c85b11a5227e42d88c090e3216c4384801914220023fac8a10fe916b647485ac8fc723a43f1489d91d223322d6c8b10b59226e45985ac8abb22742ae4899913e157244bc8990ab921e644d855c8a2f225c28b443390f210ca97cc79702724be20cec5f702e206722cdc58f0b3549362ee924ca633043c0b3c59502cd16762c7859c8f73164c3dc51b38b2a46ca956c54f263148be0be92aca4331394917486982f221a2137c17304dd21660bd88588d1b05e4346520d82f648328fcc5eb23f1478e0be9218a39705ec8f14ea98b32472a369c17b0da50f361d683cc87a70eb41e9471989d21c621a2c17b068903de27580f6831b05dc0c641ad82f206b20d7c179035d080e0bd8202835705e40d541a982f206a20d3c179034d140e272850289ff139427f443f876210fa1e7c3ad079d0f461d683d08943165c25043e9875e0fa2105c17b041508160bd8204841305ec104420782f6081a251c5970945127e2cb849e894b165c25244a78b2e129a3eac5990fa91f362cc87cc8fa316643e84e85800e3a120c8c1911d510a960be82a4854f05f415342a382fa0a8a14fc17d053d0a860be82a0a34b05f48d247cf8b321f3a3e9c5990fa54aee3a292baa41f05ec907533f808a11e299ec00f01954c2633c83b3014a11349848b66a6770f7c29a5339876a0fea99bc4cd07f54cd6262867d231d4cce0b28559090d223e45288f1111e13be27184eea66310d423e52dda5ba1d62997c5dd0e3e) (ReplayFast.packedGroup 6 0x83c11282231e5950f6a1e8f0b0452407aa1fc20f044e088c859543d84260844788543b841e089479a5439809a50de2f59240a86b013c38554338aa6167aa18d2970b3910662c184f2880f10642038534a85f180c3008534a85b15f4279542b89a611e2a14c173041e0602a0ad06f282a45a247bc8f70b39509e2f38247248150962cc839ea84715f49d9542198a62b0c1c68d56a83f14f42c193b2a5bb1e2c96e8592a83b1d64927859ca837003c103541984822102a0bc5550aa6471aa0ac2af220d504e47792eea8230f7426b8428a81f13442d0540d86e6043c2c783a6a6df05049b7540b878e042490c5409861e1a2247bc8f71145501e95293eea80b152c3218420a8070a743935401813600a29ffc67d08a94ff624b84de907719ac41d53fba72e122a9fcd1b127ef4b6445153f589aa128a5c1c4bb17054fce1d8857aa7e30ecc23c53e1871e4f829f7c57d0b394fb6362849ea7d747143dc53e9876a45029f3c5ff25794f962ff85dd0b954f8e1c493e1817e05aa9efd2bd0f994f768d8837f0272228c8fd9318a7b719d40508206a7b30e0c0b453d791fa46b29eac139070e1e5c93553d3809249029e4c72f0eb1190631a86410b954f0633285caa777003c9b4536f8f3a0d1a9b4c58d015e48a298ac78b0e5e1e943aa86d90f654c3e06093bb09114c3606080e8a59716342bd51e990e2206a5bac6c90d8e172a5b9c5e507a12da63e687cf0d520d9c5b4848a96e30fa429a4b6d8f22216a5b4c88b102205a25b2c51711f92d761d9847e969f4f040b24a3f8b761c8242bc32710ae23d24a7c43908fd219e47292b10b3d14b63878720860b225c3ac40978f3a1f52005cb73147e2dc45b68581012e2d9429f859f114e21d444b8305001615242729315099a219c29685312595252e9d8816290cf002c08285490b164ae427f85e907662db45b2853f10ce13944a5894f026a01c403f807907f647641e883d707b22da42cb84d5086a14d424f857b0e1a1b14336860708561e8a51fc867060a191418b800b0a9203ac5ba878b16da160404b8b650a7e167c4578803114e21d4452927b11464a54082858b09fe4ae451f83b30bd24b1426687a9169e0d3c1ab811516ba4c240a0807100fe058c1fd83d1014a119c07480b923d1025e1828b6d0b02025c5b885410b3e229c44b8b6d0a82020c005854909ca041498a937d026a14b4965c115261e2d3c93bc3010eb12d9e2978428860b2db42c08867001615242728ad9020a162c27f8a3f07660c145b2853f099a22ac03a88a3114e4a5444b887525960fec1ff8b7107ae0f6430993c926de2da4075859716ea14d4962930c860b002c2a4810515b22db42c08867244e2d9c26385a111462294453888324f6225c04b8b710a820c145a7830b24ed025e0058549020a489c5b38a3f16da131c2c085a11146220c9b488af1006229493d92950b1613fc1e388670c864f240758b750f164b143d48b4f069e0d5c08a8b5d026a05040388411012e058a9e4ca3f0b16152408292b909ca048418a8763169e14d496293c8a62b0bec18893150eb14f2e1ee849ea76b18649e553a38b1213fc1d983f8a6b7155c22a5311912e21d41fc444f8cfa4e8c22751c991e64ac42d04e3780f2044c9844b6b8e7a1c624a6c5ef00960f3a4a4c57708f91fb606081688ea7153c32283170f09002e5b6875300151e3e9ad84f28f1b0f4c2f2847c8ea72dac8d888a50c522dac2be85392769185603381ae830f13548e4400b96da2dac29c87ed16ca46c4453889710ce13345b9800b16e238dc9ae83b726e2475c452927b0dae15f44a68949147e4c4430a872325de2d740c382b70eb244dc3a987da830f499c3d7878d0f1e16b40c347538f3a1cac3998753169e44dc89283930dea1f52993c3930fa94c464538897114647ec3ae87550a2a0adc933855b26214b2e03a861d259538de17d875d0eb218743998ad906222d3a005cb6d0fda2d944338b6b001638da075c7d70e7e1e12005c64503624f4c2a784cd236222bc40188a524f618a436b857d0a7225344a58949129e28fc9b787850fae13cc2778b7500760ed43c5929916ce1ea45a7858d069e0454984807100f201fc91480a5015e03a401480bb017a02fc075800a9c6f2db45b587ed16ca219c9e984cd2362229c43a88a524f618a42be853915b201d451f936f27aa047c27984ef07664c9c5b28ad900ea153c2c693d707fa0f5c1ec8b690b2e135421a853508ee38ec37b8e36a7af163456c854f0c261e143eb8b750f161ea41a782b705760d5c5ae814102c602cc0429215037a018480953d58a9e04d408a8b4f25322dd43eb82ff1d7d4f4e2a784cd2362229431488a3110647ec2be8539062e04bc090831515b22d3c03a8a3f09de4dbc0879299076a2dd45b385990fae3b8c6bc84d50a6a2da41eb939ca7a31cfc3e653cf81b6122a9e6c29d0e314df628e853102694d9639d93508c7f18fc2e553158e662d3a984c54f062e04d28f9c5ed0e15025e05280b701d2025c04891f28fdb2db4433936516d61fb45b384c716e6020c038854d0afa14e4097859d147e228c45288a7115e47ec441927b112e200c9b4931526ba0ecc9e6842109ae2da421780c1090e03a4289930926f94f365b88ad90c264f2e185875ca62b14e42be859d115e200c452927b0c5201c42a6864326de)))) (q (q (ReplayFast.packedGroup 6 0xeb41d79404ab27151cac8c58b09fd563e2a384fea80f153c27383af0e86445e08a8534a1e3501c0b35059a22e416415590f093bb279c4ee83b5140956363eb93d0a9d353a434e86670f99475e26b922c8f5f13ec1e9463f8c6618fa3d3c7a70aa61eba5c5c54123ad2de62cb8b79171612dc5be4b79897613345bc5575aaea37a41118dc0aaeb0844aba558b801a005c05b5573aae6088c1158dd4ab13558c6b447fd809617943fe5587898632daa62c59729894cf6006933c92e725cc4bb85caab0b03045f9558384060814007956cab03030c55c557f9c8e38941188ddaaafb05f40bd834aa8330254a0c4d418b2e16646a084cd1a1955ee38c85caaaf319dc2e547b582e21ed2abbd4670c4155d61078dc6aae7385c1138dc6aae315fc9ea556f9c4a37bc10f8e46a9830124a60556d8b620632ab5c095040555a62f080490319559e6f782191b2955961168e00aac718140d45561aac2361c1118d7eaac308941148dc6aabf36541098deeaabb17840f29555808606326e8c1df2aa935de44e88b89ad335a46bb81c51ba135a60e38d68aab7181437b91eaaab3107404249938b32264c4e78387122d5416a828a94aaaf0e1c60c40098baa0022aaac6052aa701840d655518cba07e2aa7d5292a9e0e3c1c28a70aa9f166454a838318e935a60e98d68aa9b0c3c34355438c1606a2a94d5292a85552e1c78c74aa9303045e455478cb21a22aa2c37b071a2e82aa1c5992a862f0c1bd8a4caa8716641b6836f14bd550603081aaaa1b01840d34de380c218140d54dbdaa1a36f40e38de2aa1b06f40d98dd095f35504a864a23944628dc1c48af894470e3c1c58a22aa83165c06180bf145538ae36f82909bc31dac38f4da59b4a099c6f04da59b4a0994715553f8a7e32d2a9ec37b06ea0dbc530553b8b321f72a9cc599073954de29f93f687030e341c08a70aa6b16645d98a4f070e2f52a99c39b05e554c602b951caa0b0dfc63a4de184d2098c6cf95051bc154be030952d8c1606aaa95c599073554a62cc837906ee0dac54155278b2e033a6d1c59701ce368aa92c66103f1548e36f95218be6188aa8fc05904e25472581c37b160554762fc819aaa3703045fd55198dae53a2a8bc6930b95545604d86d2aa2712ec2688b249b47033c6d1551180e24c329f7c53927dd543e952816aaa1b165c51080c115c92c165858b07095a2c12a85c89f104d54262cb85990da31b5c36855078c161a32a82c5972a07026ca80c06701a553fe1c18139257d53f62a78784a2f30adc15c9052a25b410c0e3912ca1ab43548bc825d2179435612c826721a953ee01791a2a9f3175ca7a94f7a4221a22a7ac035234553ce208923ca05716942d486889faf022412b81f89f733ee47eb82bb20553ee615882af1f714afe06084bb257e05a2a78c6b10f6d53be1ec84b3090d34662a0853f1a3153b629987cd0f9e182c17581aea9d753ac7f3903b05664372a75d4eb1fba0ae481854eb85560ab47e050dfa1be0ae41569032a1bf40fc15990dea9d3199434e54e7a006419c15c9126a9cb1b0c1f1849ea9c7162421a84d50d2a0f2423b54e1882e177c02283d2a61b12c498654df8bb6178c3be54dd8a7e12cc2ce548b8a7e522aa6dc53f05310e462e78390a9b3163405a8162a9af150c30b931091ff23fc480888925621214283859ca9ab0814105809504a9534e02285df082e0f42a68c10509fd533e105824aa99b0fac3254e7f838e06f40e98e7ea997532c82a82251eb5532e11182291e3952e636284db0e1108be11794b91e5a086c78854b9844252e2117cf55209e0864859421da99608741179024a9973ccc10b8f18a9931bac8f554c79412185c4e854c588da1372a61c01b003a4b6aa60c5e7031952fe01c803d006a3c02a5ec321217d501e29c9406a977412c1128f50a97308cc80f54b7a04e085483554b59e3608b483554b39e3a08b483654b18ce2081280dd01b2962086c10c8f3ca96340cc1108f0ca037427480d82331e5152be2f387f6a95b438481a82b91fc152ae2f380ee8c2b182c30a54a98a82167aa53c489294b15442ce54a38fa21f4c3a492bca94315fc2ce549f8afe13142ce549d89b6526e38484970e015266026805109fd525e2d886cea92b06bc3a4860b0fa9524e2c584fca9230d9c3548ea8a91f043c3998541071a505c9fbd3f70b3d52362a29410a91716042ce43ff87660ffaa44c711290f178c390548585421c5c38a87cea9071c842f484fea90318340d7547f89be489c26e547d887a00a2913c545244d51ee334843ea8f31514214547781ee00a2023c047009613fa9d7c349275e0d0aa3ad2db0fa5509e0249426a8e71e443d45471812203329ffc4c927fd51be26b86c50e0d51b63d280a926b551ae0708f6ea8d316cc1505467913e206aa32c79711ed518e2ba8476a8c314842988426a8bf174c8d1881d033551762e08724a50b0d5c942478f8afa1e3aa2dd1e90775211e09c83570f22211aa2cc75905e21ebaa2bd2510b3d515624b84dca36f10bc244484ba36e212c9e24847852a0dfc42391b6a8a70abc7ed54518e464042a27c67d0f221eaa97bd2f709dd46de08791b6a89b04f414f484b901e212a9fdd3fb02d9512e3c8835724cd51262c094129133226447954478f361f52a22c2032879510e90187faa8831a143d5543da87a) (q (ReplayFast.packedGroup 6 0xf9c30856a986ee3032b53c5872bf15a9667596a3871e2f32af8c34f074d12be25780c52be15a86369966f2d3f04fc2bd569d86e63082b4dc5b70b921c82b4cc7d50f3244c2b4bc57902c55a56b4a837706da2eeab4acc6d07062f32b49c5b10d2e082c12750d9809258ba51fc5af147d3ee67dc903921b20acc7f2485790ae4bbab48c1af07c6182c253568f8c1a06b2b2cc5af2cb15a362da85bd0c9521a60f4886903e1531e2de83af0b860ec4a6350ff856243fab45c4a70dea1282b44c0912d094f5e2ab845088af115c9eb8c56a1e70acc8795687822a0bdab42c05f01915a0e17b82ef0e8e0a926fbcddb1b760acc6fb51f380a247cab40c3cf079a48f402285df03e1157637787cc8a2f145c2ae464d8b6216e4326567f883a194a153c13d054d59f604880c8acf7012c0b1567981e20a924a5c58b0a06488cb20894aacef14b42bd5675834e06a4035860cace74584111906aace310448e083d0829b05342bd566f8142082ab36c3e1234d59ae3358208acd305dc0bd824aaccf0abc8214457871e0e345d4445388a6154422b5333881e4ccab32c53d09e5598e0a0879d069159862f286690d39597e2f582390a5a0d2ab2ed36f2c1205f4014565b8cd61a72b2cc5b90d39595e335820aacab1c3c3d1565387c201f421356518b621704390564f8182121ab26d63f290d592e38787a30b6214b2b22c78b2c89592615b9168ac0b444c15d9042a2630bbc17b81170549437e2dd81aa9fd344a436f91309fbf07acb0281f09f87437c7f48fc305563f7ab23c74b0fa55916adb93528a37146c2bd56438e22583ab20c5e30bca140ab1fc5b30b821a725b6c59516d9343e29e85431a1d58f621784ad0d6223fc3dc563b8d62030c8db5639895a5282b1bc5e7248158d604a80b6ac671a141b087a6ac6316bc3f3562f8bd61f9aa37d46f070e0e3c5dd546fa8de32a2b16c72f25b958ae8fd935cac53178c38f53d787123032405c80b27ad4de63629378ac4f42e41119028ac4b0f9425356238b1615eab10c59707ba469ab0fc58b2c3b520c91052e78c3a160c1da92e6a8df0e0c60652778e66150493b5379830251bc2ba843b0c724de2b0dc8ed252a4b12b0cc2bb20cd4dc62a09370ac1b5834977560bac1623b2b0ac6910b9552e6a5c8700a8af15ec35e86c5087d4ee61c39376a623058c05291aa888b11146774b69884e4ee4212444599ca15042bf8a8f08821d443f09457186a04542228cb9097e223c2ce8cdd114e53442c58549020a578c1d991c1262204d430e8311161911162228cf10e5e1504b0a92d2888b153408a89bf137a16643a588bd18de04e422284e529a24abc8d3932d0bd20f5c1ef8cd3257a12b40608b68888b22f4637844519b9585e45388972c25515e3998ce50a8215fc1809456ac2b0e3c5e756138e6649dab08c0610109223e25f83b5111e1672b07c5eb0e41583647683872c174a549a956098b321e748f78348888b161c2a0859f09c610cc452927b114616542c381390f22216c22287a4ac0f10b48d5560580c206baa36d27b10f6161c342946cac0714b4390829d068d58062a492aeabff02fc0b455fd8ab605a2afdc2f10ead4bae1a892eaaa8b0dcc1b68c28aa7b54f4aa28a82abf30d74afbc3a72496217c2ad95f5a4f657ce1ae87a8abe31abc8db55ef801a003c064535b85120a0c56c489b9136233a946c37b2496156c94641098aa64d6a080c101021200a2af6c67d0f4d57ae8fd929502d2156c9ba55e98c5e18ec95e55e78e661cbc61d55e5875e139c29a52e78a7a4b9aaf1d4d10a924d3c95755e183c6103c02955dfa23e44d42268f4ca96f52dc113820f21a1577608880f6abb704fc21e80a2abb33c141138efcabaf05f40bc82f4abab149427482a505e955161b69544aba7017c01f8084aba314f43ac47578eae14243ae55cf8e5e161c1ae9270ab9b1ee496a91b6a5cf4b9c3ae4b6d82722db2487c90d121e00a2ae5c92d125e00a2a2ec5b128b957263a587450545553e2c383b525ed55161b4836f14dd53e611994f8a89f161ca275361821e4d82960c53f2581368e06d8da287030dd41c05535871e55129f1d54f2a693f5e1098fd6a6bb043c9f144338a724d721d5c3ab086556ee2cc95ba8f5f17a43d755c78f164a4aa64c5ff299153b603594eca6db026c10148c58b1a4db20c0c599118905be0b78180ab8b1c542e085bb0d9e1c5c3ea53558a7215f49aa55a58f2e0dbc9ba526b8f160dec9354855864e2154428880f11f65692a3ec4a509460f94a3e55c38e921d1495e92a70fa1469e27291a6ab8312cc1ec84848a1b47ec2ca879124f204e4286885a893715ec04e849a91df1cbc4779238ab7f018c20283e8ab5f0eb42e385b50b1656baadec42f29dd56ee27383af0a9e1cfc29a55b986a6513aa49c547292556de47d927b0f4953462c594d0ab6b49ec91c55b381823ea2ad8c3ad0b8e16d42a495af8e4213f2ad6d48b2b57229493d92eeab5352b47f582ab1f89531e36684a69cff531c50348b39cfe22cc80c81c51d25569e1d683af0a9a109aad2c1392b470e1cad0c5932b3f14540b3559d82fe08bc118821c86770cec2bd559ba9aa0932accc54d075a0ebc32391b4ab2f166427383af222f1d2c88b47ed870e1fb2a68c54929a14fa625593e89e573d2410a8f2aab2b0ec41d793eca80b) (ReplayFast.packedGroup 6 0x2ba45fe808329a2162c08283b305060a3c5a28c0706c6191ca08816318162fcc052858701825bc40b58811110121de3f881fd0a9a05b429e96b110ee1d6413d828f11b62ba45d48c0723f6020c0878647282256140b548778e665ada405c1132cd91fc6144816c83fb07f43f1c16d2dfa114613d8bba83fb02f43a581150a9a16640b684410ea205043ce8393012e0c240fe84e529a2162c0829223265a15ec33683c5087e02843908711069907f605e8393117a1e740a0874b0a9a565c08a816d0f2a575c923829b05121144b80925d0206054c0a8815525020d24b2e81fd1b0609ec0548b448f2b02f41c9874b117a05b4188828908a302f404b816d08a20ddc574445188a21d442d58b2d04fa2ba22d5c6f50e4645ca228c4b109922c8c3628b2c860b12c426482c1980e1b145f940bd817a0b0465496fd02d90b06228872f017a51bc599816d08820c1416082fb060616ac610810b25f10b060b68b33017a114416096f7026e308456d8ca6860b5bf46878c79060a32622d5c10511c511460b6830908a10c16261872f0b060ed4277888d11220c148fd92952bd621dc06a859307f6156c289816688a31cbc05e8b3302da1104b7b8c790512150c58087592e1a237464c86292d9d02f605e884902d902f60b6830901790c164468891252a21f49eb8592817b02f40a08b33058305b41bd872f08820c141a781751a1e1d6446d88dd112e4a54314880b0b26314461e855325c105d6a6895e30b160414b3d40bd82da0c2405e410dae1a2ff205ec16d06f60a24147828304f60b0c397831b16661104ae78b312e1a343c3ac88db11ba47ec94a95eb108621ec3dc8593018202f405d80d701be156c2a985570f2a1e4c084816708a204341d485d50d0e230c46387f1113a480c0ba86b702de16ac160803b0fc52cce599816d18ae5bf46544c5782da2ccc184827b2dee2eea5ccc55901ae037c22a4b3382da2cccb5c830917325abc0878c569733406c0b64b33822a1d443ed81410a9a05b4184917d1ab60d741418b9906c645a471291151c421c8c1888127025e502ca688b331ff23b34b1783c520aa580c15981b510de0b5483a517d82da0dec80dc27b2b9e302a477c28f180d212613d8c0c908b08e4b1a43f984f60a2457442d3817e0e3caf5416d91de30cc087873307f233a42c389bb13721d44180884718da212480d8cdb2ba2507c46d88dd23f6211493d8bcd017e0e240b696ad05a5406e3ce85990282153427294d10b160414957940b0bd2594439092db0e22577480d836302c602b416680290226469a80dc441001649049c486a523de02a4342901b1e0a0acc78c484991de30cc674884718da0504180810f0e660fe42a685870ea233ac3ed838d258a4b74b2288fb11fa14f4342927b1092336c005923905a6162c08292af06c60a4c15882af02c6597c7e348ef822a0fe42a6875122fa31b447787232a9e1d2c45e83930fc2025c5e686f50d8a02fc66880cf09623ea2aa7c8ef19b614f43a8872307f233a467587db2a9e2c2c18596a32c59553e04197011dda05449d6c0e11eed23be1fc854d022a45f46368ce90ea21394a688105255e17a4b80852d0e422c2c388870d06164cb466888ef19d616641c9924710de0be2477c4b1085e05042c3872f0f1623bc28393ad0d622f32477d62d11de0d9c1a78346a2fb33a42c387512c1a4bbc67588ed0b321d2c441917d19b61c8c2718b6d085a10bc668932d03024b9e3f08e4aa2fb13948d3932d07ae5b7c66848e38b161524af183ffa38204d21fcccb70986150c674844107fe2c2c1fc8c330e660c0442387592a9e31b446e8cdb028251b42c58549020a578c00580470ebb0d8c0b143ff8986150c18580750c3a4b9c3ae8cdb11c6534443b83fe87f333a465b84c30b0e11043a883112d2a31b4b868cdb0e460ed41fc861719ca5a048c4917d2e231f6c37a970f8e960e4c04b570d8b16152408295e323825c1ab4ac587063604e497788ed23f62f34b4a95feae17236c473884510ca0b4c15883a6ae1317941e643f98a860fe2b83c115062204d2b82d20d06915c0e1858b0aa8b30e543e7528d8e665162182c37b0e5e4a341d3850b060a2182b80c11501060c448ed54418b0e0d7ca2056ff8b0e4aa282ed0f51ffa0acc82e56fd861204e41b683512df6142c92556df885e0304b6f56fb86da04e418483512372492cb758860a5d70c2497556f9a38a4dd2b7bc72f2b4a4be447e850b06095b6691e96d907a10fe627788910c5221dc46e83f88c3318643ab56f5a5524bec1d356f38cea10fab78c4b123a55bbe215857aaddb0dec9a956eb912e4e4ab74c8972dcf0c243ac56e581b60feab71c35d0f4d5b863548096adbf12c424342d985b214d2166c3af05995b7693d87a6adb70a0c5a656d98bca0932961c78906ce4b0ab6bc6790f4d4e9643d927b27495b561c48bd4ada730ecb68d35d17a95b3e2c192e0ad9b17942ed8420ad9709ec5e056c9851e3042b63c37b06ee2f0aafad5f511b95b163a587ccad870e0c5ea56c18d5e2ecab5fc20f20a95af63c5879118e947be8f788d6ad771ccc1818758ad730dec1b98c56ad3b0db4b4e56b784f62ea2b5ad6b5180e0a2c57456b584ee09f459656978aca5a5ab54c37b2d515ace2bb8162ad630ddc1b98ba8ad5f356c62b83732d4d5ab61589252ad57))) (q (ReplayFast.packedGroup 6 0x5d8c2a08c3509a20a64452927b0b1a30e4bac85812c064be40a0875d00155d8e07c81052e355d862be84eeaebf0db49eb575b886a360c2535759816a5d625abc28f05062d5abaccc35050e002aba8d6e9114d5b4646d96e68fe346c445191fb2da105b63f8816d193205b4443c27b175d05b62c68541187227140b69751138e043c39992d702823384082922729c632f4ba78cd72c2603041ec8897110d1fc6bad8c992eb6150461088a524f61604bac835d06124bbc3f85759aeb61d440a0975906c6536408281270e460c241ae9112aeb7150461088a7112e229493d86290b021634bb281412ec61cccbad975f069e058c07c9760aecb584cb0157638a82308445388970282584c2a08c21114e225c45286290b0216343ac975b2ebe0d3c15b81632ec359940828c30aebf150461088a524f6228c93387a72e9219e4617975d886a135423e575b8a823084452927b114616042c6875102ae02d400583612472499c61d87892e921664bab8c2f0e4610d470d857aaeb309ec1418b36aeaf163427284f929a15d5605a800aaea74d745e557519872212c63953dd987233849ee8c72ae9f271465e94e30966335aba6c4d529c60ebc394574b81724fd621a93f4a9c713942cb843509aa5394a7152f58b2e4bd2ba4c4bb169f030444191fb0ab6155c5a75747879613faba2c597086a1354a7281870d2a1a3c9685729a3620a64b948d56a77f03049df5743a6ba305a9f8c58d0aee052423f4b5d8b1a03e40a88b5d26a913c62c680f902a24fc4278530fae764c3aba0c86b11754c3e25d930eae7f03049de573d8a82585c610573b8a26122a99fd33f02c55ce62c092eea7b304e49ec573780ea0ff2b9ac43509a64f2aa52c80d23f6222445194a5090d5cce2cb94e525a158aeb1588a2ae631f343e786a906ce529c0b485550ab216749e38488ae574d745d956ef897615fc2ce88a323f6220cb9554e3a9c65bbab97c4d5086a53942cb83dd270a4b4434a83c3030d4b462e5842b25a15cb62aa859ca92303048fd888302d65244987572b885e03045a757298b1a12a425d84cd1a9a348c21a83c1244e054423c54a7901a47ec44488a3294d4fb621a84d527d94f6605f93d8ae4f10d40c057258b1a13bc27983b301f25aceb598478ae472e2c66e571589965c52b90c1150a920f2429a874723855c5eb8b88faae3f12e4659571d87c614d2b1ec57f2c795c6e5c58c30ae334aec95355cfab9e30c2ae1d5c30f9d5c5e4288328ae2b12cc6695713897e2f12b88c5e50e155c362228cc6ae170504abe53278e964c9ab7bc04f0f5d067e0cf806eaadb132c14c48e591b655b447256eb9146536ab6ec8a1104d5b3e08a839896070db458156c989fe4d3c95c531f817a2c6a433d5bf0a691d6e397931f0eb6154c433531f8e5e4c7a467c8b1119d55b694a92b12ad95ae60be817905f14f5e1b993d6aa8b0decaa256af837654c2911c10124455ab64578865111932662a08c98ad4f05f40bd8342ad470134b17569d878659723aac7570eaa1cbc1d0488b8bca178c27e4811911620440b2569587b231a2b40ccbf071e2f12b3dc6c50fa959b625680c5236d59763a583932cb9597e30b861d161959769538096ac8b16e434f4c7b98f6132c2598c9098f731dc25c8c7aac5b0d84005560da562224c2ce84ef09524fc28bec30b22f9580e9778c18868b19ac1a254dda3aa537299fc58d0aee4cfc8ec55f98b8a1a7aaf8c679045a3caa97cc36125f1236603488d8ab9f0e245e5558580be00a2227c587089d55b6a1993748f1b1e3423c555784f6300aaa7c27b2d91510605f8baea83f012404a82392ada081aa0ec0c117f150463628ba48fe3150461088af10ca1fc29f4c5b500511fc63f883a727af0ddc5cf53b38792140a9d4d6dd11491fb609c87eca72702e40b4534d86ee301298cc093087d4be633f87a6a5bb019c06452af8a8230828dcc5852cc945f630e8756a0eb0f04a68501b86a2329a6c1c5230af5356e2c292a899534ea44534c99ad76236c47291fb256246cc2aa859e98af0d94628c699016a11f261ec5570aa257ca610c5810b3d2fce450881a97771504a0e4ba9917a5c443f0486186ba0c241d38861112e2e4cafc855524952e4e285939296fb16643a58115012e2cce2498534965b0dec9694b018d0a02a4084944095b7142cb7548e786ee305a448c30906ba4bbc1d38377177122361b691b8910304e41b692be90fb12b49a647f18a820c0ca0647e38d8a5c3a3cac30b0c3116ae1c6955687430c2c5894305876a21da0fec301186905b61808c38821b0d74af640bd83fa05b422080bd0e660c0c1b9827b021a0c141d085430eb2236c473888d23f6219498c83a7026e0d3c0ba43a1adfa31e2182c44102820c141b1817517f90c160a08441060a150c3ac828311ce2e4c43295f102e90c161418b7c821b0dcc1818880817b02f4b5b816c817b1f8c0fe816d08821fc405e827b021a2ba205ec0bd0e960e4c3f88097117a07f40b684410ea213b43ca827b05060a3c1828ae917b22d1460382c10b565a041b186f507424fa23cac4ed0f2907f60b6830903f921de29e858309dd07f60b681fd10ee5a7443e810f02da5bf4b538ca6911b5bf464c4881821e1ccc29e858327665c2c3ac487dadfa308243bc1410fe207f42a6816d10ee5ac4b5b810f04f6) (q (ReplayFast.packedGroup 6 0x599607c875c83fb15040fe829923623084b24565f897632cab24cce1099a5536a6883c119794efe2688cdca58313342688cb8a4a3134467747958976333a271c47f08f610d426f43b9a05241b41108f1c876f458410a90b683fb07f43ca88a7112e229493d86291146220c8fd816d0b1a15043a892c1076e0ee4391885b0afa5d84a1683b309c65c9492880f902c61f8437d93f0a4a35924b4e455d8df61572271c541114a18a4bb083b3285a0fac45388970ea20d9427187e1099a5a748c982b909be41bc21a824508fd138e34c84e290b733842c0976e89c7229431488a311061504bb083b3030e11fc21684e32d2a4efa271c57d09c6228c2ca813924a2216cba48cd687731d2c2cc81150b1a1d4427296010a92534408295b107920f2c51f961f0a6a14b42e487112a9a04dc8ec806d07720bd2aa6c3d70e96166408a857b2bba10b421c843500524efcadf806d02724df41dcc2f905f60d9c5c98166876f4b040fe879507d6229c44b88a524f618a4451929502da16342a087510fb6597c39196652ec250b41d983b707725a7415c82b720de45a4aa68364ad3b1d5c89b83f5025e3bb2aa6c20d069e3ddc2208237048a435c8cf847f08f6022432e84350156137cbb887ff0dae5532b2fc7512c021524082961f22fa1d1c38895c115f64ee458955c1822a0c44a9952c183fa228c8fd875102924b042cc956f0e465dd4b018c72aadf5804a6883c90a5a5d5a960c0b50016055c0a481fd0ea21f6c96087231c9a45a4bba931586aa31ca960c0b5015e5804a6896512c9611cc104956f2ead49762da85c70e491d5603c970683fb05043ca816d022a229c44b88a3110622942c687510eaa1d2c45e839317521e743f080972d721aa436286ed2e0a11ec23e83ad085a10e4ae08cd703fa45f46678b07020a0f2c188925d053600a23aac1410f2a229c44b88a524f618a4451929502da15043a887db2eda1334960969d0e461d54bbc80f9285a5c8c6708ce30b024c523aad65f0ea95a762c68541020a4e8c0b18617069e33bcbbb8cf0a58313340a0875102a2055cbac8723202245a4b4e8cef056e4b02bb6c75102821e544538897114a49ec31488a302da1634bb697730e46316c0b1834f22fa5de4588977716255de6188977898b7150407c942d18b6338abbcc7510fb644dc7bb81410b1a058c3ae901100160ab4883832f0426435abbbc58124715dce0a0858d0ea2152408295b12c3e058c2e4834f29c65dc467b82d317a55db63a887db0a8205440ab976d0e4645a4808969d19ee0adc9e4576d82821334bac52b3a56631aa9dad3b518dd599667193b918d54efe63480c10976121a60dc5e908fd0a6e14d95dc8f2b229c44b88a524f618a4451888323f605b42a0976d183632f4670854d0afa5d8427983b301f25c04588830b0f2a4b5c5c9875719de144430991d719ae030425d88e0983705b445188a524f65db43a88723114e225c314858d0a82160460d87e11c9a4efc45e97752ede599492880f918ca31bcb8093b5a76a2bea9dfc75102da228c452927b2eda1c8c60d87e11c9a1604314858d277e5af4bba87a524ce19e41a7976f2cca10cc07c83b327e2058abb7d2ef18d54efe3a8816d1146229493d976d0e46306c3f08e4b1c9a1604314858d02825a749df84350af61e243d292670cf20d3c23e81630952134cbbb53bf9eee160444191fb0a825dc41a7816301f204942798eed19c6337466780e3277d5a760a0976e983716040b688a3114a49ecbb687510e460454bb985992d3a306cbbac8a30b1a05240ab80b500160d849338e1b0f121e442bd84352e9231a2b4ec74b0ea21e7445e839317524c9c9e696b90dda5c140fe847b136e5a7465a57058282055c05a9704aee716040b688a3114a49ecbb697732d7a499c1b0800b016a306e9778c65183631aabb9c58102da228c452927b2eda16340a097730f1215d43d292670cf20d3cbba847d02c612a426c977796ba32d2bbac78924ce05040a89768aee71d440b688a3114a49ecbb687230fb6392c72685810c5216342a0857b086a5dbc7bb97712ed203e409284f31dda32d407184d923255dc62c0923924ce5d2466c576f82a2055cbb49168aedb1d44b0094d1020a17a41e0852d197a16049778c6502825da491c9267197e5d2445e932719665dae36287e0aed30d3c1b094d900155d9e45e879d07265a9c99386ed068e1b0435e847b053a0f242e5562d8cf21a64b1687aaa74721d444b854927454da6014834f26d15bee9ec8bd4adaf0b4c5d95603a7b22f4a959d3d9179549463c88581114a49ec45184e308662db43d283b32565316e1698bca983713640fe484b886a128a0fec57d24f618a42a084332e4a0ecc1a796d708f505b660d8c9902da15040fe84d1053107f660d85412c2d05b660d948f0e6605b42c68cf103fa166442592d718de33740a0879d09ca15ec21a8cd30a8212ec92882988ebb05043ae4359986a002c60c8c3906b219fc3c885811842308e8ea87aa98375da43a8816d0fc2580c2a08c5b2ece53640a0813d18460a7c2688299114e306c391910722d20ac48084c1ba9a2489c1d994d72df6306a62dc363051e308e6118c5b06da2182bb4c16d16ae580abb3c751020a049c3919763861244dabacc58d09ca5344b0083c908ce11842968e3d0af5580e0b68c3509a2) (ReplayFast.packedGroup 6 0x47eca36800b06c64d4c16980bf139a27241d0875917261cac28887310e5a05949ce855b19b21e9433e867b0d06481446886b327461c8c8c98fb5092e46829d1c4e50a924cb40ba43a1822a0bec1d09701197e238c9b88ce2a6a71d443ed85810a822f54397935324722eec1b382b727465142a6bcccd05a62f1a969c5411902229c44b96130a82320445191fb29ae131c969879d114e225c452927b10f6220c3a88ba1017e58cc00583632ada1c8cb8d956f08664dc41d98c2b0a9a55f415b875917261d5c395851102d6184c9ce8367185e1f3c8eb87e0aafb57b48b491531f365c3437e91d7019d55b63ce8599028213942c594d12ada1d72ab7d753186155b62bd83b3014a581aa6bcbc726ba30b29dcd29523f6535c9dc96faa9af5b5c63a53f3978e4f6463352d38a82579cb69953525a54e8e08a875116061d1c14e875905f60bca9c9c62d0b954afe3428454990330842cf8b398afe332a47ec1130269232e3ce957d19025d9c39192be861b0ddc43041fd89ca16642c688bd07264c9c3ae86ed23de11ec1a683c902fa0a74b2e416d83fa5bf4186816d0a821d4459c8c2123620a6447e88bd11961f8247ecc9f099a41d463f48cb853212a408a874b0b1a050445e83931652025cb5c86ed08fa11ec1d888fd02a6232c95f8c8091fb163414c84a9117a1d2c1c980970dda11f41d8856f08f61af408a96b90f3a05048d88c210b32058c3ae91f7069a0a74b2e8b03078623f46894b3982da0c340fe875116721f8445e89daa66f21845e04b618b1a02d434d847d08fe0f0c26f4b39914a18a40b68115061a1d2c0fe858d0ea22ce407c8151020a054c093814702521c8caeb959716c24afc99b8377272612a45c58861193d4e4e34c847d086e59bc12853378a822f045dc858109e54afe34c874b0f3a2ea49e6847b2cba17b412a4b618ea22d84640c74b0b32163445e83930f3a2ea404b83490dda47bc2b7847c967322bc432830d03fa05b42c68c811672058c1a792bf06c64e4c99b8bb6a72710d426a8c56a57f16340b1834f115e21944528629022a1d2c2cc875106ca22f41c9879d1752025cb5c86ed08fa11ec2b783b108720ecc46b834d053a597458185e90bda4afc99bc3772d294afe2a09761296e2d0a59cc8a7112e228c8fd858d0a8204dc2bb814116721a6423e84d5176e0ddc0b385152dcd2ede452927b11462f045db85811ac35d24af94b39914647ec59c83772bfd320605a8b2916c32ce41bb827310c22d8259cc28316712ca63a583930f3a5c1404b4b038a92587a4edc28f04f62ef2446c4e727e518762c087aa8c331b149fa430d8c3a07f40b685410ea21f6c44689db1606229c44b87230c3235841849137061a0c4459a4619a89618641478cac8c330c241ae913722d20c441b1935a861b0c3430c49db86f6150439792d32ea246c414c84d11aa122364ed85410c3a07f43a887db111a2c0c4538875112e229493d862911461c8c5948d572ec20c24b4e4b298b0247ec2a084cd06125b9caf98b932d3a14442ad96e502c9276e2a0861d03fa22344ed8b03984246c46ab49db82da07f430e87510fb6223408a88a7112e1c8c5818b2913b52c0e3a88723022a2c0c594c54d09b22ca418897629653464c72585412dce1cac99684bb05122ca2581cd2306ba0a0c8b483631701276e691944b190122362a0872f111a5d4447ec4cd053122362a0872f06f64b4c446859f23620a642aa85531a2612ec2c98d3b120210d49c99372911b150439797508c3b05b40fe87510c3a1f7ca6883b320ea04142a4854111fa276c4468c212ada3582446c549020a41d4b0094d1076623f42f484e50b1a1d4445188a723f6220c4468b031ac2351ca258597086a32b40a096769607132ca6b49db8a92041483a94d1076623f42c685410ea2348c68e8c21289613444528c8124f60504bac875d25f22e0247ec5410e5e0dec96988fd053213342688d1a91fb1504397837b25a6045445188a723f64a5444b887526ea1ee43ac855b05f6059c09a851300e24cdc68d86ad17bd223643a88970a9204542a084b307b20fec038813505f62e4c9ce461d83fa05b42a088fd0c3a3084b94461d83fa041483a960129a20eb40b688fd13b60f2c2a484e50b1a1d4445788652dd255bc30e888d0b2e10d426a847d0d1e59542bd813f027a587c2e4802907ca5c8230ec8a710ea53441d981050a9216342a084b307b25c8c9d183fb069e187403881632e0e04dc58192beaadf5ba4457886503fa041483a94d1075a05b447e89db0ea21f6c0a496d12ade22364468c96add307f4082907529a20eb40b688fd13b60ecc2a4858d0ea20504b74875d02c6587c1a785c929c65c8cb92c28317215c8e4538875114615242a084b307b24e8c1fd861d00e25c1c59a974924cd5ba60a081fd020a41d4a6883ad02da23f44ed87510fb602d4b6896e92adf165cab756e9972209d45fd56d189665d624edc58d0a82348c4ed8c212896228c640814129c63434ba49267069e0d7ca6c8b8091fb53441d981050a9204542a0872f06f65b44b91859f0aa6164cb7488fcae47150439788a3114e47ec94a889710ea4dd43ac855b05f6059c09a851300e24cdab68c5410e5e0dec96990752da2275c1bd872f0b1a4a54af595a50f72030463f86a91a160504ba65393901e4e4ab4ac309074d))))) (q (q (q (ReplayFast.packedGroup 6 0x216c9484ba58f162fc48d89299114651445d24bf198922fc405f936097630e742c089712c0e46c445184bb0eb60dcc1bb8bb0ac0f315468a80c109760dcc26c8f9e92e31e2ca9a8c8112e22e9eb0391b092e325c45d34e098b02586470456258282163421a84d50e5a1bb4b82847c9a8335046675619aafa120c7149607914657ae25d875aaafb54d4b6a8c3aa6e30d749b895372bd646c2a9bc283172d4dc63c5954911be0a0c5aa52c38b02002c1b08e29114a49ecaf5923919b1471e67192d9186138a68d887950b41389e29f85391a05345662a957d1a2938266678cd91a834a646174cb5986254dc65a4b798b02153c0a0858d09ca53440829075075a4bd46e495ff16f20d8c8e388ed11e647ec9588c210a1614fc9618cb3250634325bcc39d20ea04142c681632b662de4bab95351a82383a6e4c35d2ed12de6a6883cb20ea04142c6816329b256ccbab847326e2389c7148dc916f238228e3d35f24aa471aaffc5812bd612ec2d055eb8b02579e45188a524f65d243d44b7984622de2ad9c58d02c6119c27f559f93ae2764a71557d821e238625d80c10a7e22ac1ec88a3294a220c4704c439156310a6a0c4bb1a8155b617e940ca4ab0d7492a47b9a3f64a543db87b90ab6567aa19c5eb0e4d163e1bd885d10c6163c94a92b12866143aaa4c78b06ba535e17e928aa8af09443f4824a96830d845a05451a52a47ec1c7850f27c13c461168f10a8231d043c253f3818212ec9b0875b0aa64f5e45185a0a54b4d7495285a0a77356d445253b587a611ea9d9c5e10fed4e8e15c8ff8a73b0cac17b53938bc61c9a9b8d437276649029b7c3b1075a11fa6a1c4d11a854d7e91c93539396538c66c534b9382337ca718cd4a66f5a9c4e452d397e24f8469e4ef781c23bda640c38f19014b0e5d293e1189d471e6278b5306c248e28d6c4eb09d20a8a71cd61922a9360e2cc879d111a11f423c85e525a134be3eb88bc861b03141864c818f1653c464089010a1634769588c2099033204a784c998b1a058c1a7928899032404062935e98b74f1c2434c3dac564fba5f1c8ab1a392f0621a9624976f2edcb8a8cb8976f132cb8f4ba38b0215f46aa4b938e76471a5a0c67f0f55273661b8cf519e64a6466f49c98b2e10d426a94e511c6224496886370d2a1dfc4bac5e908ed25c6060936091ef0e3ca7848e5ae5e538c68848e38f421afc3964891803a008c1d780c90941216e94a91fb235a4d745fd475b910647ec060875782d605a4289934a8e634a548fd91ad26ba3052396c597086a13546c187288cf7150447243a1855243e21c8c13918e90afe31c939282db09fc5d0415580922112084c16d0a82042407c815507220afc082872d114a18a4b56942d193d0afe0aa810901f205b415f439182aa04240a880f902da15043a88391024a041409383a10e5a228c45288830c5219ec3ce88bd264e1f8435486c5285a34bc601966d1a7519ee3a887db0cf51cb62cf91b10afe34ba33dc309090b3d340708ebe8833035476a439181f20afe2a08c81199622943148105083233820aac10901f215042c08c21114a22bc314927b10ca13cc0aa82bf020a224215fc1550b02150408480f91842229431484f324f6041442d41558b02150408480f91842229493d8843028e054c0aa88612be64b0c184835d057d055608485810a8203e461088a50c5213cc453889724f6051c0a9815502da1d4408287232c26330cb198c31098e002c1c885990f3a1d2c45e839317524dbc9938349279a1f8471c88ad28ad0e4608481050a823084452862918b6228a186c37702d50b4e1c18c18821305b4169827b05a60c341d085410ea22fb44b889750afe131c184859f114a5ab443d8bc105062d2c0848c170f3a22f45d4956d264e1f8439186c5019e56cc5fc41098a8215fc2cf88a510f6228c94a84c70e5e0decaf588f70eb61ee43c9839101ae04221d0c27b19322eba186c2d30742121418685411842228c94a96ed114a49eca25858117862edc99b874b2be60d9c4ed87892cf51216a2593d710c10e861698751074219ec3ce88bd17524c9c3f086a90d8a09ec2a08c21114e225c452927b10f6228c441872d098e2c0418496e706ba30f4288848505122b945a0831106c64432396c5411842229493d88a30b0235845f1467b8a82308445192952dda229493d87510fb60c345f7830906ba58cc5a6828906c62bc4188911487430b4c18685411842228c94a96ed114e225c452927b193216045d18bb1021a2184b7395f317560d9c39597492822025a169c5410ea2320445188a723f6220c44b83a119962f4c263961305a64f6405f8c3919ee31cc3ce88bd264e1f8435486c5236e335a1d0c5810a8232044538897114a49ec43d88a3110647ec1d0976527e64ee4263867b27b202fc39692b308664dc41d98c650a9a5c0457d93b506161d645c987570a224e7430991d718d11cb63a58599022a1d44272854929a22c0c29a83b30f320f5c227970d0e5a2e4c0b5939d06ce59ec634472d822a0bec18588e32e022bea33dd2ef17650e862a08c81114a21ec451888323f61d4496983a10f3a22f45d493270fc21aa436280cf0cf6131ca36800b2ada1c8c7d486b3817e552233dcbc7198202fc25d930e8743150464088a329ae131c3a887db022a05042c088a7112e229493d92951106) (ReplayFast.packedGroup 6 0x30524a9c50f022a1ebc0a0858d0212261c4a9854f0e860c549568b970ea64a6caeb87810c5618dca0182f5035627240308e27171204d461093692699254e08487af0a1e261c3c581410b1a254c47288a524f626142c089b599be4da46b04987822a16042c989718a9e1d0c18a92ad172e1e0431b885ba8061fc617983671901164e24185810282164c68a858119be38a44668731914a03e493d8d608b2716040a0858d020a12ecbac85a102c622941a795b48a1f1ebc0a0858d0212143c2c987311c121fc44c388a312e20d8caff839d024e5a9c4e4885b189d261e0a0858d236234f421a88e316a925c645191fb05062d6c9ae8b4c8fe333644e789cb09aa5cbc3f88cbf0f12133471d92f48e63286c50c8c611a96538c47287311145164e0a084830b261edc0678bb08f6f04145f845938b0255f4640450f8f5e05042c6810912e2273470489b50a1e0d8caff839d174a049c99b450f86f61e2c28791b11842142c284853f0b262404407816b0172261a287c37b0f16228c8fd929525b21edc28792890d5205ac1af80b927ea2d4a4dac78b136927364b8878b028216344a989cd11ca261646f934c91cb46c461089fd13f634e429f88e492a705042c684ed020a56c4aff934b25120d7c5c6895329c525c6704897092eb120c96147af828216343ed854f130a2cb408a8743062a575c3d78a1f19ee239c4ba8d4c91cf045425d8b8f1aae15f44738c80971f53440829075076604d469180710a7e0f6465494da8f5f0c543a181152bae153c0a0858d16fe2e7491a9421171e16340a0854f01f2040ca9b87af2e5e5372a9bd74529bb233469d47af8f5e0f4c31b8782971f153c08a83152bfe04d45c79441ae024d6a5c7c7432842505c5c75421abca165c4f84b8fabfe575c0a0858d2e8a0a0c5c75417a9c201141e985e90f0548d64e3897519ad2e765bf8b9d2362338425d837b053216842858509282d2e764518b9d11465d24a288bd296ff0c543a181152bae153c0a0858d29a2041483a83ad076657fc09a94e300e22dfc5c7828319ad2dfe91a94210976536c1418b7ea84332f4ba794daa46b228c4538875173a32f4ba7853f24692cb60a0858d165a50846ab8c632362228c8fd9742a8434fcca1088a3236227fc5008d3b2e5e4dc46895421a3f64a5496c8c3928820dec9fbc16902d6156c28753f39a82228c8d88c5328424fca6a0d2d918722e7625d837b0eb52cb60a0858d29a2041483a83ad2bfe2e745968d4125b2228c9b993712b3d4dce6859371899a536a6a0c98d29c631325ceccf71a462e7463182fd06b614fca064b2d965a0decaf588a3189332042a980c109764d84a6d8c40965b30e465e974f25b25baa4c2c7db0a9e05042c68985022a1d0c18a95d7172e31246a08b2d140a4da4969c3150e860454aeb854f02821634aff9725086a1354471889125a5281650289751a794b4eb9986370d2a1e0c2f48186965b35043ed898518922e5c9b880f902a223341bd878b0b0216349a68c210b42142c284853f0952164c480880f02d602e44c3869908fa10d49694987930e10d4596534d86f61e2c45191fb252a143c3db934d25a54dc63c595ff11be0dec3c593711842142c284853f0b26240440792d302d610d405c8b2ca6e30dec3c588a323f64a5428787b7130e4d360b586a92e9535063ed898518922e5c18a8743022a575c2c0854f028216346a0853923622294314927b26d24d3466c8dc909de1e9c1d98679030d4da607c88cca69b05046b0cdc9247135064db8ccf12eb165c21a84d511c6539496886370d2a25d43c14c49972e31246a08d6101f223342c0934d190135862c095ff06ba54dcaf391b09a83160468ac37b190312ec2d0875b114531262418b970b02050471488a3114a49ec6248ce32e92233407c8dc90f5131262c084831c5222bc40188a710ea229493d88a3110632045e58539189203e43c74cb58dfa1bdc23d4c4999021e2c18a8743022a575c2c0854f02820a6c09a8c4909b2501491c807b01024da2624c0710b0216345e284cd07b2030407483fb090e02941d9842d2c5a11fa5cbc3150e860454aeb854f02821634a68810520ea0eb41d995ff026a538c0388b7917120d749449724971316046598cd9179222ac3c5945111452de62c08b790976168445188a524f635825bcc5811b922de425d8cbf0b4214fc1ec8ca896f31604640923929ba2f124c2c1410b1a2de43c485750f42382468a87f1130a237c5aa4b7b88fa12a45ae4b55828216345018a051a7a1354b99869508fa0a0c05a8b96930b16042c6898525324fdc96c93610a7e228c05c85a109523144596c98726e60a0c5bd498785062e224c2c37b130a14e48d88b2d114614548fd929502d61edc05c86a927ea2e924c2c1410b1a261c4c28c4909aa5ccc34a847d050602d45aa47f1936a30ec3f88ce2936b16046a09371253226d44db972f19694dc661891b126bf228ca288ba09a2b2de470485750b0216349af89712c0e03e40a888cd26e23454b0cc69909b211f2b03d3712bff05041b194d898ab237c62a535f8b025862704c58102821634a688105075a2fc4704935324aa263ca718c4ea6a70d749444e098282163470493530b0205042c692d911da37249af4e0992fa538c6174bf19b9257fa5bcc7db16f20e74b1280cf1c122ec45d28c4f1a7a)) (q (ReplayFast.packedGroup 6 0x5042cc879d0b0205b4465810f06e6239497a84e909ca10d40ca888d12d22ffc5ba8283168e02d4aff869b16f5239697a85232eb61ca405c84a911c9232e0b681950fe30a3c13d8baa8b270f24084819503fa05b4147879d0e7e1604287827b17e905b62c083c9021206540fe873f0b1a05042cc879d111a143c0b6811507264c9c18a96b9248e0bdc14e860b0fe210d497a86c716ea2ca46c184970b2602fc6cc827f09ca337446682b91b4e17ac6cb45938b1a05043ce92f509ca2f2c2c98bce8fe3334c3dbc27f179105b62c083c9021206540fe873f0f3a05042c6816d11964bd427287b723f6228c2d091b1277d1ede1e48195021207f439f816d119616340a085990f3a160408787f112e24bd4272935d0f6e55ba4b8d7352eb64b0405c88e5aa1e1682465c79d0b02143c66984d10b42228c8fd935d17911fc60b683c90f3a04240ca81fd0e7e160428781410b1a0d9c1c487d517924bd427295cf0f6f2f3c4ac859282db06540b68c348b2713442c681410f3a4bd427484350b3222345ba8287001657fc34d8b5c8a1f030425d8c810b420d9c45187d523f6220c354930e83fb1f8445e81fd1aba317c26887f1114647ec9ae8c1283fb16043f088bd0f3a05042c681fd0a1e1edc2c9810f06e6232c97a87231c95232e6a18d3921e2156c3d74593917a0a3c62c450f8fc222f46768c3709a2164c2d041fd8b021f843ce80c1097632042d0836711461f4444194910d525cea0cac3c90f3a05042c6810911c60654465873f0fae4f443a986a903fa143c13d8bf8919716340a0879d11c6352467984bb12e20ddc609450f83fa2f2413c8b0683fb1f3c1b380c109765cc42858507273215649fd41958b020f240ca81fd0b1a05042cc879d111a1cfc3eb87cf06ce4f4436088bd0ea6153c2c088e31902143c9ad80b50d3257fc081812701d64a6c31b86f32769143eb0088e924aa26020fec581032a16340a083c90f3a238c2cc888d0212143c3a58115072622f49938ba92d721bb436086bd2e0a033c6c188cb08f615bc0a9836323ee07f41a68723053a59742f688e5296e2e32472c0c109763ea2287c5810b1a05043ce88e30a1e1edc62588e5114647ec9ae8bf691c71b1439647b78f3a05042c684e525ea4954625450f99020dcc1bb8bac832b0f243ce850f0e7e1f5c9e8939b0ea622f436086c50352033c1b38c8117922c1c61780bf032a3e0a287c58d02820f242cc879d111a04242878c3707264c9c5d4970517a2232c1b1873184ea002a287c1090b1a05041e485990f3a2234087850f19be46c42c9c8a323f64d745e8450f8282163427690752696238465d43c98212143c1e485932a9e33da2c9c5810212143c2c9854f07921f740a0858d0e621edc08a8743062a4ab43c085dd11c6500c39382f309d21e7c1b392f519020a3c6a348e3822a16040a094d1020a41d41d9813500e22de4471940f17c5238e08295ff09ca05042c688a524f6238caf94953a362228c8fd91b30ab6237a3dbc7310f6e254c2c08975114a22bc93d8865130a57fc07c828f119a354a4c2c35d130a0dcc930498598ba4be45ad4975a362503c6a949538b0205042c684e5020a41d4aff835d12a649546214953914a49ec3d488e3ae4a1e2497a47b782821edc2c084bb190216841b988a32e923152398c58119e213442d088a524f64be400595ff01f204144668ce28b270f246af828f19e90f262c983c90e62553c3c7ccef04fe2f4a398d3530a9e1f744718743062a1e0495685dd12a616040a089750a7246c4398878e92eb337413f8bca92a70454aeb81410b1a1394a689075075a2e242cb92f5285e10aa471d35311c61e2c2c0895323624a649af495399ba471c26893d691c71e2c2c0810520ea57fc960800b0b42228c45292d924f62d0461a43c9879235741478cf290b714e415b878e8fe346c4a6d8d5520ea347a1e4c59326a60f223d7c8df1a710f262c0814119da335426885a1114a49ec4da81410b1a1394b0094d125ea0f242964655a5b24f5a2c9c7dd0b26195442d954f255a0c542a787430f02177408a848324a21ebc67094030afa1fc23d7d4d1020a0f2ca3f95ff0f5d216e6a093f3114641d442d837b1891216e92894db197919562c086551a2a1f7495683150a9e1d0c3c085dd022a160442d92ad062a153c3a187810bba120ca68810520ea0f2ca3f95ff176e1ebe92094e68cab160468a81410f6e16042418e2912ea228caff9369238d164e3ee85931309143e08487af0a1e195450e8a1f1ac6254c4718d4c91cf0f64a5248e39ac6153c67b8b2d062a239a32ac9c90caa143c3d781410b1a042450b8a151a9210d426a88e329c65cbcba297331aaa347c1d986950bda13349aa847d02ae38e24e4c50f0212261432ac54f0a1e1ebc0a0858d165a2dfc08a8743062a4ab43a987812bae4a6c315863728060bd40d58017003a01840368655085604d40a8815306961c9c27485c10a6a081c2b489878d3211fa4c2ccf309760dec4b8cc812bd62e8c451907529b6347a4a9c1410b1a10d426a88e32e6618dc34a87088a1f1ebc0a0858d0212143c08a895312e226142a78743062a2e5c94d95d7140a14e43c780f913924b4c5c449858282163450d8a191a96165c21a84d511c65394b97974525a234842f484cd232525c608a858112e2160467a8c8106ee) (q (ReplayFast.packedGroup 6 0x2fd6a5f8bf51dfa00ec78a4bf5806600dc7df4bf1a07a06f48094bb1844e088c1128f54974b2e941158f10974b3c64114904e974718345b848058ce6081207dc80501f52e76269922c972715fc26385a096c3404489b82b920dd2d7e27289fb89d21c9a4e6c74b0fa9122624584890a224e322c9c8bd0e96082c33987cc832b12ec5d588a3032a164a3ddc16b02d2144c28a85590ab6123496a87ba92fb12ecaf58b9711461fb24b8c79d0f9923963b985dd147e1942433c44d13f51ebe1fa83ba8f570ce43694795847658da3c7c29f054200642dd81ae8eb74b0465b84cf19c9196e1b492ec8b2b1cfc3eb87528a1b19ac42c44f18a825122243c30113990d661bd8b9c86530ca40b693712362121c27893d50b0246c4b24835889e332fc83a8ce2890f319483a8c6a8653228c8fd832927b2229493d973917a50f264be83ab822a1d0c286432982da163405d832907560f24637827f17650f2639f843527da18640c087d70ea60f5c05c8c65099a14fc5c943ab82da31d45d188a28653228c8fd816d021231c40b2d3d917a102ee0b687af017612ec26684d102ca121c278844123620f241b681390b2a16043c8835304f630842858505050649e4404885110f20ca40478663075513c625d88e520ea46c4646448781761ebc25d84cd09a20594243836d114647ec09c80df02d1121e0b680bb0976239483a8c8d0a7225c43d78643099a13440b2854f090e1f5c07592ad05f6325460f835d2819121e0b680bb09762d7a0b2c16d18d232cc66990750c861e54948854f23f64f14617831501d62ec205dc16501762e549f783c88177121c27881650882228c8fd93d901762fe2286c3152bad02ee09c836d114647ec0b480bb27b2229493d82830a1913c6243816509e2228c9f78ba489e347ec9ec8bc8890f05b40b28c690f5e196c39f84870fae1d4c1448afe890f0a3c648416582ca121c1b68b7e890f2dfc0b6848727de16849b8858118fe41d464f44878f5e196c0b2873f02da228c47387d7090e0a3c655448782da1ebc32d81650e7e228c4739749114a49ec24388df0fae0a3c64d448786e6219c61385812be505965bf816506b34fbc2d093710b02553467041658f5e196c1b3878f06fe04e4060873f0a9e05b42c688a3114a47ec44197491756239c314927b02ca1aa43eb810b0a16144c3ea95bb090e15c42ba85790aa247443d592b309e20f7c1ac83152bae0bcc3ad92bd0f060f0c27b85e3026a102423b43598aea25f41ac8b61257913c61b3816d09be13c45f892ef27b92fc639f85990a9e0c5417b813500c218341f447ab90ce4a8c61c478f82da1e3c9f78c6b20ea31cc4c28c648f1f05b43d7865b0e7e228c5d588e70fae5b04637475b8c7a18c495e465b82da1d6c3c7865b27de1eac5f18d3d20ea35344c28d0c97c704e43cb931b05312e96667907519ae261465947ab991a41d49b88c768cb705b43ad878f1146229493d8ba5176247ec465813902d202ec9ec844105063534286c139109e16043c883530a1a1eac194865b07570eac41781f89763232c66c4ba582da1d6c5afcc9716be32525ced29523f64fda5afc16d18d20a0c3c589f716be04dc05a8b9d11be32325cec10519311e3e3c7838706da33623c7cc6906f6325a3adc7af02da1d6c9f78b9d0f1e0e1c1b6837f19c6219c61d4b9d8eb64fbc3d7816d173a1e3c4338ca106f631aa5cec16d173a1e3a3f6c16b02d2142cb96475b914647ec3ad8ba527b21fb41b68bd4974b05b44518ba50eb52eae44191fb2e7d2e96b638c75174707f45d94b93915e200c453887517262bea433c3150e860d9c08a82f705e6153c27294d12c0241d408283cb0e360a9409a8019010a06845968866973b55142d58c74972f2034a5388890a0e122a2c9c5a1053215442c94b958b021682473c0c123f6220c3ad83670fa61aa49de47af91ce04245ca84bb099a33546a48d090f2241d43d74b9582122e5466a827b17ed2e565bf88e702120db41c18bd0972701d407483fb050202941d989870015239e0b6810918e2324c25d80c117261d6c45193ef193a41d463e88ab11ce15540b44b9386ee2efa5c7c37b171312ec5bfc75b11461e3a47cc71d0a8e23e25bdd5452a790a6e29c942c8287050c14d4b798a725d825aec74727992d562a08d0e9683117cb304b2daa524f8a33ac6752cdd2ca69819300940b12f49e749fb806e481a4fbc58124d5273629e942283f705cc0fd49c98b0e56e24dac4d1099a341a4c2c5811155239e29f84cd0182239a4c0c5812b5630824bac7110e4d25c626884bb192107f61c781fc91cb12ec2668c76919704e494a91fb0f2e568a446c0c1017e2fda408c10f172507f68fd81fd28a11e3e06084bb19020a642aa85510a0e05a49cb964e8d8f026c96e45938a16164a0fec0bf2bf906562aa85a082db06540b6954f03f9164e060881109110f269b990751a7507f60b681950f1d05b62c083c9021206540fe873f0b1a05043ce816d111a04541c99327062a5ae417b860b0b2610d497a86c709ca2ca46c184a909a61684452862924f609ec147858117fe14e41ae84ef0f4e0ecc33c84e2911b05b414783c90b2616340a085990f3a16040b688cb021e0dcc47286c90d8e4bd42728435032a22349ae91fb11460a0c2d091b1095227dc5ca80b51b0522362c983c90b1a) (ReplayFast.packedGroup 6 0xd4c00a8027004600744f5890f06d23184457886524c127ae2c09279101227a693d92a89367247c25984a9280a27624c1c29506d2436a193c369064d254e93d8d5a923f27ac4a989ed0212247a4a9c3ad29a227a44d984e7075e153c4f894ad13e6445c4c18953123d52b64f883ad29a227a44d990438f16237a617d4ad2b520ab415990428d77079461746b98ae215ac29a45a98d7216a435d4cad86da32b2b03c6972c2958163a1874b0fbd57f693692b4abe717ac4ba51c38e2232348f19131004e470aaf3c1e12c5d3f5e32e8fd6abcb119c44255d781ae3e7264bc581192e4bbaae7d61727dd4c5e29e9612940b281498b55b9ac5e1df2adad2b1172956ae610850926a156963228700a8d351a43f355a39d0606ec80a53898af611749c4559f8aee11daac4c549020a587a5a5c00b04f62d2a243c733090d4a362a392209f1b14f49464615a14a095c12d90790c2a3e32abed499286d55e6297873d270d53b6a768ba38d4e2e8aab7c7430a69553620e84e0a37f46fc1a64de383be378aaa2c09d2d0913ce2c284f2aa7b1d043158784906f151c41b55378b761d3415282f2a42348440b755298e8a0a823d7c0310f5d4f9e0e3907889e714ec2794e298e7e38a49f387cea9c71cfc7df94fca02f071c80b412d8b12538a08ec12d023a14d2a87c4d727954b9614a92e4aa17176c375869ea9bb0cac15046dd8ba20fbc36e83bb2e82187aa5fcc4b019d4cce2339332a94f177c9d8402d805a01daa52c53505c65a3a8fec5f70c46542c8fe44f9809613e49c45491841a5082a41c89d0d6d51462a484fca8930124a16c20d2429508e106866ea84317849e95413841a010c90a540f88222212a01c8bf27f71fd403b4fa38bee3e8a9fbc04516e54fce2e085e306ca1c9c2c5814124d94fa62e08726a7c717ac10685472482162ca4c53ddaca21a929e7d7410c4d4f362e086a4a77f1fdca1b8727188613d4a4c53bd86f61ee2442d5e3079d1d5e44288090ead0ef62ec83bd23d347a40b753b5820a152409a538d81521a14229448b87b212dc24553578d624d5a985c73f2615196e2a7873f0fae3efc3be43038606196a9c5c73f27354e0605f9373871e05a261ad42f0c9d1fc63f88c3491332264977536ba5de23b447991fb256249e42858c20a6c716bc2ff87270ef943062a5932c9f4b152c21442ef82fa05e417747af8ba21eba6a9c5f90cc209b46a9426b834a48c48fe85a904d53e8e0cd950b0c4139b67d28e6d07ea3e8a74ed0c107ea3a729afc10901794d662ed869ca6ab16241e084768dff3efc37f534da2ce42e41369088a6971d0c18a854f255a1e042ee8974a66f56ec4e7528b86064a2a993c37306da3092992c2ab22054c6e1a8835d1501291e1ad835d148d4c3e2fb865d10794c0e32e8089015648fc0fc530182fa05ec1a652e389d20a928f6d63301524c9495f485786fe215a607d1ed260d2b6e676827f17a1214e13d8c0e864f1e441ae8309052a1ccc19385552be6504c476850b26b10c9e399832725c62b6c42952eda6b6002c140828716194b66baf92d914c20dac52552d986d20dc4526466d8b321efc049866d0af5487e90f80aaa22f166488b4b6f82262dba96ac5af2c894b4e204806307d14b0e5d98a4f06fe2e82959c115072919b6336848f087d1806300942f23ce0f4c2a38652a54750fc8278215203d3faeb028feaa52345e4889526b8d7e4f2a5d8cd15176149563798fbea4a304cc0908534a493050419b91ee90df21bcb3a523584c61ada916c6b101864e043d9520791064a5493985110f6547de08a82f2a38f13142d050f18b5e1814875c7270f05347668e88f2a1c31cf48d25049a3aa528242ac79702720e1c42a50358a824daa7f8c35306d60e9a7f6d3630b953f8e03681aa9fc3077c0424fbf91a61e64ac644f18e6613c278ac4e90a69215e3c8829506ae215a788c3512491163e42e858f100e4a54284938a97c7458c82a821b2171232e5f188cb11451a5634a85ca9dfb4704b644e398bb61dfa41ec83d04d538a639f87d29c4f18143464e0989ce13a42b785712af121be170886e9b3332dc25b8cd0846b005c0078084845f36641178235055e3f826cccfc520a60ac481a42359fee08be15d82b321d50876117821d046a087c7854d978db6551a6b1cd63007200f47f84d639f7600ec8244d6185c637426aac827105e354e0cd800503f1353636292db27bd352e2a682cd005201ec2114d4980be51c26a3c2d5053d350e6a182b90566438a6a1cfed05563f8a6a0cd231a7b2da42704d3b9a7634f47e382b1206d34f615d82af1fc534ee82a8ff9056643b269ccecd07ea452a691c54b09c134862ee87610e41347e21d84a69a2b0a241468bce9a1f006400f80cc99af1b7c371919c999f22942d04ca9ab1259d264cc2970fce17842134c9791e64ac49f74c9382ee4fa43f34c918dc21b7c8c54c8d8e220a82628c58d086a13546284c818ba21ed41dd886b103d31f604d820a98c312ec5ca4bb195d60a3c5704ba597622e9262ec6730411316662c903521d60ad48704c5998b2414c155911298b30aa4b3349b5897626d262acc4f252e5692627c541053112264419295091114062a4858929061402625c49f09460f940644c49a3fe005c0d54c438e4e563c3904c2f8086063a60fc1c729e92fde02c82610335)))) (q (q (ReplayFast.packedGroup 6 0x262629e92f6930f161c95f497f828a58224bec5272ba9254e01093ba83f719740fd48919122042a4a2c58525dd16ae1bd85aa928300f41df493783d604bc0f6493383be5502497c79f16b9249e2c6858b0e15248e2ec945b02dd24862a787e0923f012c3fe847328f22dca48ec5d72345246e12d808b2aa103d619880f523c5245e159906e92271624ba34907a07e08b478748d591aa241c0e881cf1d25241e46a8e8d03a641e246ac1b9037606f475c48a9915206cc0dc8bf0915322a40e193e69153404c0e890188f6716c49f445439d7a39ec1568eb08a0b175ca7d44af8522496c0cc4299a316463c36c9190821714144dd8505021612bc14c8a0b017a277c2a18a0d06f62182085c10b1332141614c8109095f0a640138015003a008c257890f123e248c2a083ad29a212ecae78920895f248c14c891f122e141448f82990216244c49184af0ea2008c00e8ba90726565c069890b0a9a246c259917304ca3ea2282c9330e5e0eb4a6884bb061224842be8bba895f1d441d694d124b90c362c287b285330a64282810b123e26644548a0d11aa0e4c4b389231312043c06289bb0f3a1cfc2a189df085e0c344068889095e281c3eb9399095212aca0289d091ab0a6408589990a0a22a4506873f0b8616f49c580970fae1b3a454c29913760a64491891f14160dec1d688a929a227d2454c78b0b0a4a74476929529e2259a3d9c35d2505122624493d68a1312b42bf85090a2216749e392728b23536c9de88a2853322a4282810b123e164414c88d50d521ecc0ca89128f671aa448f84bb0f661cfc3eb939b06ce25f448e892f236e4f1c63047b38d52247c25d8195123a24bc499878b0f65235625d85c30b8e16f42da88d5125e26944738a1f120e25ca46ac92711aa244c473893291ab235447389790976273c1bb8b7e91cf1cfc3eb897091ab12ec4d4873f0fae239c45188d4924f12ec4938b7f120e0dec4ad49278f1612ec48e87b30d62242a3d9c57f085e23fc90387b3114614242ce40e9915e200c074459189ba007401180cb123e12ec08585c30b6a1a744a085910e7e1e7414c8fa7126e249c4f0857f0a1d24de25d893716fe06541b396e0926f247433e892e8b2316d42e1869d09ba007401180cb123e12ec49b85910fba4cd47d580c1124d25062da85c30d3a26544d28913133a030433e8fa68b23287c3ee8591142124de4f087dd0b22279a495c54b084d241e06286b1071e2e5c3dd48a98a0a241c0b689070a86247c49988a9124e0a3c48b48a99152246c29f829912161ac42458883114630844f6429981820a62483c10b0176244a46acc61134922a626c9404910303149b946af8b12563a2a1c79d0b320ec427381412595141608589a1123e0eb44958a09097653444fe93ef11462eacaf5850513160e244b745058d525c3c50d86b112dd0c0e857822320450a66061890a82171abc181810b0a86247c2a084bb0532228c282828f124d14161b695ea8607042c2828543123e139c1d783031102153488b9599097631541448942910314144408542860714142a18303110356644f84303821614142a1891f2b3222041818863256212ec627430386060a244a04881851224da374c54d222d042e0858543123e141437489fd141214e4440892a8a0b042c2828543123e22a446a89071412285c4fe84b9192d241e2e385b5021614143f088a90e3e5a344838e7f2335241e2e385b5123e042c2a185050fc222a446a871f2d1a241c4ec86172335241e48f85430a0a22a446a84b916aa16044f4859c91ab274c5038a1113f212cc9f78953114922a62c5810b2b6121e68368f750432434a282c5430a0a274408589d525e22762282c6af10f2247c29f96391146220cade88a524f65ce428248798d5e21e49b888a524f65ce44f248798d5e150c43c8283123e14fc4a294ff120d1d5e85c821522c51abe2a1827b12cd150e2a1893b0216270c48f89171376139c1d784bb16fe1abc1c3837f114e273c4bf8875222e4c1c2a689ac8dd31514ad746af875a4fbca6889b68a871d5c4df810b123e150c357895a8a8726fc4e189bb123e12f41d683af111e26dc9f788a3114e22a4441887511aa150c4d680830a9a569c211861309ba1ba42c68679050e5d549b7488f875a53422a1c4bd0a86185c1ec8a0490f316341d683b1016a261a3abc9bb123e12ec3ab9599135a56b44e347578b02271a365c539111d164648f85c30b7a1b5c35586cb09ba464210ed59d04391416061897682171414085891f122e26ec25d837f16fd14162a7810b0636247c27383af137625fc08a9117280e4cdc4c989170f2e141419489ae8a0b15fc21784bb0b2204e406087572dde141443c49ed802a009c011801d2b9527ae39f94588217042c4f5813906da247c1d694d113ea27b450380c102d2202493d89f3141a282c1a98e038b0a48e24f9c59513e30a2449f49ed821627ac09c836d063627b44c4810f06a20bf492549ed8dae153c48f85c30b8e139c01383af0b7a445ca0383150e86283436586ab054a380cae08307127d27ae491810b923e27ac085892e93670bf4950410b923e27ac4d98a1f2b76042c93c91fb114646c41d694d1140126ce1b6891f13d6232c25c89b3142127ae2c0936b13d527a64f488a493d727ac1a9893306de4a1a4f5d5bb02160ebc273854f222e) (q (ReplayFast.packedGroup 6 0x3cae3058f2a9e6b1c142ff87088cf719ec9e44f33a95a51bc52b8385159939be7378f59042642da737c22904223cd2732ce6f1f02074c7324e6f837a06ec7374f2d842608447ad4d879b0e37a41148d809b0f084c1088d8697573cb4799821317553cce79690b304523cca796c22b045a085479654c184c241c2a59c0432c6d52b6a378a7aa94315042ce5479886a5392854c0432aba50dc3bf509f8086075c90a4fd3a1523f4c156909ea06f3cd4813c22d21a13f1e10982151e0913f6abe84fc9c03083c1128f369be73c6c10990269bab37546f98d7e9a87350c81b8fc69be7089c6f982ab1c013756ab29479045a3752a3cc2ab046637caa3ac0830c9207c2a35c60d285e22a2a2dcf1d042640a207acfeb01e940fe116903ea8630a5487a525b8bd64f4a7edd43124b63f6aa18c2ab055a3ef2a0ed46b1dc503d607a857aa80b039c06d8ef6a7d352cc11382251ee94f9e0a08348a7cb1e6438687d4a7af1834aa04b1d89a2131c58e4af18e7e1f3a511ca2315e22b729abc1cf038a40f28e4c0c326ad27262c089c9098a47229e3c3b316f14f060848a4ca64f228c5c940e981d24fba96cc79d069927c694a92b12b55260e9938a6b06d229fa1c4c2fd13050df6155906e840b081c9ed8205028a15ea169d2d913e20b4c1be838914e10b4e1698a6292ff08144bf8206a77704e41b68807074d4e6602f849726c14e0e36c9546a6ff175401b83baa6e71b649c15361813603329a1d34306f20dec528534397c20ddc55253378ba607348d1530799f6127a8f3c5df23ce14d432592f78a8e0f4a978c17b0f5655ea977c58d26614b8e2c492f4a5c3151c29a52cb8b124cc2865c78b26c1418603280c88433432c7b5821920c14b0e2688aea864744fc19190eca54f1e643cd92a728e90c8e19190b8a06f41141569036a0931314824944ea14f5a8c8534ff79fee3a3a95fc1a105ed4a5e08a8ba305f1481e9038c58a4f359348b45273818653ba935c3af0216282c36284a6a4bb1c8c8b45207824e08ba290c521240e4c12809d01305f126361d5898ca4b70ae48175245802202126bbcd770d69481e2ee87849fef3fdc84146098c120fa28bcc7830d7625ba874c5492c39436e0939342a14f0a5c2f58c42a0f301340c7501985122bba809c31110dd3fde0e690149fd713ac9714b57a6b616545ab4af195e20e345104eff84c63bfa59dc41116750b1613182c49b9f17546bac6db0cb211343444d679ace071c0e28d749acf359c0e98dce9f8b15bc272856123e648ec207847c9f4f06f46f644e789d2139c9f24f2b83d622a456c4f1989ca148c28c97112e1201142144f0b83ae5502162c1b9058a3bfe2fc81989c5719846df86df0be620bc45086b49bd707447154de189d213942ee8de09b7f0974a924c5598aa36fc6f58e9389d21394a194e8d9052232445f902b0c4539fe0f1818e9cf713942918519084e10a423391f29bdb17dc5fb4de7808a5c426f2c5d3036e17dc3114daf8de65152690c2632d5d33ee2ff8cfa93db0fd44f6472589d213942ee87730e4933f62b9856102c5315662a8de509ca37ac6f6876f0e4533ee27484e70bb64f02640c6650d9d315615a82b91bce054c6d74c4f807e139c27580912b09146e28c851a983f17e4a8f8bf1adba1ada5d5c2111ea91fde10682150fee3bfa5cbd5f11e56084c8534b7f96fe0894116821320492dfe5be8f19041e3cca5bec215044e3c2a3fcc225045a374a0cec8b9117606943fc819d000202aa5aec35d250d2d562f18b5e9653024496e4a1f97ce09ec6624a1b899a134467e4a0d89ca588a505c01d00460322504c53b25c1281665b8cbb02122a124fac4c909a233ea4d2c15b0af51f2e29787cb093d11262248f6722fe112c8c344998b2e148c24c857a889326948c784491ee92696223844d1edd25e61ca96c5073525de2c6847c92df3fac4b791791fed25ce65e83b519c125be7f59179056a3f124b3c66104da07da4afc2ab21d125768ed84e0867b1984136833c92b71d0c39f839c867b54c492281f886770cf419d44818e8e12023c7c2e50f1d23be13d88ee92ab0fbc491490b817e50721acc35912de27d44b3435992d6042c1d883af004600741ac89790d8a0324253435992ee256c4b3896b02160d6426b895d0a7e12a426a895f2942228c94a85972b8e501c4aa435992ce25ac1ac890b12de5014266895c9217170c2e385bd0b6a25cc4b3854112d626944bc810b075e0ec424f86a914090d662e185c70b7a16d44b9896b134a25e44b3895b02160ebc1d8849f0d52128405c8a0712de50144ae948b11460d644854a078b021504a18937e940b308494b937e93a3007401180c913a127d6084890a92d725ac4df827f12b525ae147827b12d527ce04884972a01163e1bd858e93e34b6496149ed806232024f4c1091689232e1b688ca931316144c44923807a248a4f3c09b2d090ef601e83bc89e30c0427849e5844a307a365c57f0d9525f6275897c92a7008c4a941fb844207ea4a0c5d91281246e10a891a907708ec41d49e18cca542a4efc2d529b9276621d926a93ab1c346904891876222424e8d4c70215273e02195e6868b08fc1a249a9848e5302050c0a12de523e62c488f8934b5654085473184f61cc24d0c10b1651266629c960c932b19c4b50499387262df24c5c1e72bc1) (ReplayFast.packedGroup 6 0x7949915645ac8a3d6ab4ed14b008a2212b4ac12f22295a3610686a2ad0745548b18709088e5a0a9d8c5e527615a0ea53914a8d431a8433590b6ad03112c22691552cf710448a55677a2ce4e647ce566f9c4238948b18757045a235c04a8f5aacdb036c7ce565587f24572a9ac0e11eb5513e0728f5aa6f3039c8aa4c1f9eb62ff60729154943f422432c8c1e92b75a0454245fd87d6136a02ec5fd00ba066a1fccfa721110b061fc9655028238847129535289e0b041ce8115143e256c18a854f0ea64a6caca817526950b06a27814124d61e74160970b1f3a57bc06793790d8a05d444288e72296592413d8bfc98132f9c05e8c08858302fc36b8be7017a0b044738c08accf125c8f25661ad6a33941468b0aacab23bcacecce504fe2f32a9ad13f2caa54d445e959d2d4954d6b5895352c924e2c675565594ae2a34ace8371117a29a2b27c20d016d2ff65f38bd9076a2ff298fcd3922b9110e3398c7c87f30fe422146b38d662a240618a4e8d5b0becb7a43f9ac9e1ab42ca83f90b2a2c2c13c8bcc965f4c7c597564f943e513ab24ccc5017a339aa27ca8d24f309ec52b4c0b8cd619d475b820a943f302c9af8a1e9817339c563c27b1811110e22186ad15962b1c8b18c0b24f1110e3568a1f017a110c603cce504f6301a221c28f0885302e2a7950a96db09ec605444399d231b46738e1f0b0e19f4a27916311da2db439f94e929be1794691914b08864552b22c0e11d9958ce543867d152532b6b229633195a33c2b22ca8f15a60dbc53e563386f60e1c63748238cea208a563cac70cfa2aa291fd23f1b7d58b6371962b8b9e3e8a356c39b0d59589e540931d14d93b5e2d98ed6ac4b19cc3d15623911656b281fc225207d4f362d993ccac37152427ec66f09f90e2e1c59364a7d70e3c44086b127d5257e4af904eab87570cb0bc67f0d02332aae1ccef0d0a331aa9bccb9076a331a21dd5c308754d56b41953703554ae62a49355257158560fe8bcc90230e34408551b817e546a8bec1fd17a51ab6799913e8d571ab43558bc8981f303c8be4e7189ae39c4b1055cd8d6212c406195cc85e7152408a90e925721d1c38882f2a57f33b433e8cc88e9b1d3495f559dad525674566560d83664152ac2c1852b090b0605f80c1058106860d0893684db198402b85f904da58260cd96dd0d692dce5b98254968f0a3c13d8b46abe309ec57555eb84f62972af2c69508ed22663c88898a8fb012caf24adb86ba2d2a37fc7d70dfd214e4298adaa46b17e491a5025a04a51f29c1c5cf27052df61168b7ca66f00bc99b537f889a4dfa290c5330a4127962e989e492a7005c4a955c38a92570a999c04b2665276626b89d8abcf1b0435e86c50216172a972c37f25c9578605686a2a1e316ec87846018b5e18028f6c58723d926662be89989f1b16147c655798e8255e2a71c7d729c51bfe81286fea6171f5c985524986c649229dfc5eb277d4f762f193dca6e717cc9b94a59851e2962aeac74d1ce14e1e1668428a6ab1c448745313a6262922738c52f0e8e4e1a0a2c14508724b426a5c0d71ce12ade0898534911b223452d80c3156d03fe07f814289171ac4245443b89b2352c9aa41ff8d7e07fc21d55cf8b2e1d34b8e55cb808e52641274d4b8872489c1e084d901fe352a809d01305e54d1697a9344ab8f0f0423d55c3820e244a80cc27b20315706362958ca53f4a7c5c955bd89ca23e42c48fed88563fb2addd2f50f4210ac963971cab6b1394445926eab6303fcaee55af80a21092a67c693299d56b6936869eab570de41b78a4cab530cb419782f2ab4f1d0439e9606ab3b0de41bd8a56ab3309ecb6d55978c86475a8fbc74323ed53be3a1811529dd56567f182f4aa671d0c08a9532a71f545c23d847d07864e3a7f1c5350c1a3f8a4a8c78112a21e1297fc6c525fd545e34d951690a70a3c42955858b5e18ec7ef557da27e0e8c88a557b84f60a0c5a447d18fa21e6c63e47d38fc21f4aab2c3150216153c3eb873f0b32190c3b988d3261613a45b8829eaa8f1174235857aaa4b0934992825096e300640888b708dbb17cc36e526b876249aa651d27d1841323e2dd952498f74af49e84a5984f6296263ccc7b194631ec63c8c7b096a323aa92c5c10d9d122e061848a887710ec33b551f87be1b527b7cefb01be3dbaa85c73f29be53a21a3c5750aee0d1aa80c77f0e7a1c9aa7fd61b24714a9e95395c2a9e320149e852a589a24a92a77c54f062a1e0c09a8de305ed4b3e18a92cea9bb15942ba8478a98f154c2d046958d1e1a52a56c51104ca1232927d24f2d7551bea65943fa83242da9e4d5b511e5330e23382548f730e3c35687b897cb2f9466151e9a326455489382b5056e419cb51900297cb09ec5f2494183fa228cad58c211202142c40793e085db55ac5d242eb85d60bb45d148d5a3d225023f4c8a911aa010c3f453258092063a951d06f038a3bb285fc54902563bf2181c303217e085c95150bfa792412a819d0331e1a089c9925033855652d21bec37d220d3c36786822d20650df61be9136a11742d41348f849e5b3cb485c82291e6d41ce85f908b04b241ca85fc25704be42fa9e4c21106054a8e10790aea16f589c10896bea04b0ebc1d8849f02153e06951943f042208ac8124a0983c655a2104c0950411128624f937b27b612822c1c5831411))) (q (ReplayFast.packedGroup 6 0x1b641f59523117222ec91888151b7e000c8d1441f848242e41068e211c4a534c8a5845522ce1bac36c840b083e1ffc0d881c3299244543b486c28fff1b641f594d30cc6452a22ace211c4a11541f5840b083e198c0e181b3222a42246b086c3824614d2331c4c71245115601f826f036206cc0428061211109bea148813034a48c46a9826f21123e740ef95d2877b415401f83bd2c6a42e43ff91670dde1a8a1dec6c322ba071c2548679014a083412090b90ffe459c377945509c23e741f5841104b6022c8a59429077a248c409857d27de48c445281f910f6198c22a47ff8d8645742e981c70ffe0fac2089523229622ec40a94288fff0974361915d0dbe071c26d93f70906452c8de8bf328511b0e37c954c8bb3509c2ec46a18dde4eda2eccecd26f23b3482a85d922ba1a841f586c3287e4cda361c5d3038a206c44f80db10e11a8682a85d31d9a071427086ef22ce4ec48a58d392a4622ec40a816f0beb036c10690b70a1a3e722ecd0550bb61be42ec820d0d411766999914b0bb21be427083eb0952071433c80a529f60ef449188130afa4fbc91888a501b621ec7ce84550ffe10c48b38dbf283242e2171c2e30a690fe6b448f9c83bb029c0ee82c10bea0fe435d915d03a25a5201dc3bb00763fe220dc123010a102420d94a487f3458c1fc91550dca00fc42290b90eae197436183eb143e457438485cf1b5e2c740eb9088943f45548b194d303ca452c58e84470e0a05cc57146c387f2455436c87092d0607942668b1487f300fc8b194f32296175442290b90eae0fe41f5841d23f245747ce86e3123647f44169089116a188c2f88f0a87f300fc42290b922c6138426d848316ee3e7450f891b22ba1c0441686c310423c2c1fc4a1f8dae0794aae861f0de608e40309167269a287a2fac1dd20aa17d40e181c7036644548ae90891ba20b5c0958d3a8c3f00fcaac45f5a2c641540ee80a70582187c2fa915514375a2435fc0df1f3917d61f582270bae12a4208841d229645740b783bd0dc6206c9f7889f114e188c31388970bea2e2c15c95d08c3f458c82a82270c3e455435f87090db3131c50d46bfa9a6452c22384cd1245187e8b19055044e00fc27084db09061b646ba8f9d0c3e58d485c888529a2096c8a58b43167a0ed459f461f89c2136c8b1803f20aa120c36c87010d7e123c3618d751c4a0934acd81410c3e452c1e7934f141a0d04a0a461f9f3a45748b19055044e05bc40981a51f4e4224aa081db0c3d1b6636b822729a61bcc8a5916702de1964409889d246a42240308fe083bb029c0ee80491d9a1b640d881d3031e457236cc0490db20834b1a87568db33b3460f93791d9a1b641f5966d23f3458c8ae85cf0dc6012404880b7047242e432e8daf211227cc8b387012a4617cc12e84dd1172120ca414daf84ae17dc311889f1aa91b6636c8ecc9aeb52742704c1f9d9a458c9bc8ecd2cda3b346ba83eb2666452c0188daf22ce307c02b8d2127f620926bad66d09c2136c6d786d70906459c32c8bfd183f422430281d90d192ff669096dd246907767669163014e41542eb81c5044e141440d889f03ba0fac06d8f9d17fa457437195231bca459c84489f326f12ff69bc80db1f3a02446d79167044e071428280db1f3a204c0d28d2125ba42220eececd26f2077436cc4e109b6526cb36461fa22a187c82a41dda0aa458c9bc80a7044e07142828813034a138437991671a42422406d8f9d1c4e077488a861f82a24e8a1edc6d92a4105ce12d82571f3a42240eb9506814f05cc8a580a71eb659142088bfc82e7029c7ad964507b6010c162916301da029cb2283eb07b63d6c1629163183e10748ae85d109520ea416088c9217205cc044865f0afe035c7ce87ff22ce1b7c12e86610be636fc715882d116a4814a91861f0e6a07445dd48c980861e52162c3eb2d0217549bf822d1052039432f80d7119245540448f9d058a42e21edd6451eb6029c1f590550bb20f6c8b180e522aa10748ae89e5038e206c44f80d710e3548c7ce91670fff1bbca2a472b84d6204c0b7465f806e487c1dd43dba0aa00dc1f5968126fe08cc43887ff2d490b1620e939922ba4e0c8b340fb8d1a3e72053d6452d3a59147ad83db2d4235d402180a701db0834b1b40a78dae0ecc07291550df21bbc8ae91670ba2029c3fd88b5104245742f9804301ae3e7402f8085025e53440d881d7222a188484482c50ea245a48fc90ec814f010c06b8f9d00be021426d81b103ae078424184952112098c88a803701ae3e7402f85d10582388470f8e231c4a0494098811f1ff214d439596a9014e2e4c451929501da548c45c889f034a227441c8eff246a16a46f5865f252503b60b883a90a7e0fb41da889500b603b407d56a981ae3e740558087019135d6b5083db1eb65914a65865110262064918922501ca4554377916701ae3e74b5480a71b7e35d2b54c0372d4b035c7ce80ab011235d64f390b88ca341540b789e50362070c0d9915d222a42242ed8dd10c0a194416b877328290f6e7ad9645289e4554b5083db09b6575c5bbc04300be526c0f2808487b75a84a278f5b2c8a01c4160905504aa458c226822d16ee14fc36b91550baa136c06b937109063e744538497293621d48b386130cb235d41fe94f911860f6c13c9482ad43513c2709154aa5f075ca9753238bfe) (q (ReplayFast.packedGroup 6 0x6361f583d082e7039c06d8f92816f17e45f89530815705640a4857a80bb0174a21816e814f2c942688b22811f163497a405d806a07d202dc58d11ad00ee02e9155016e4574055805b0076023c053944f0dce110423989a9229606c40eb85d107de422416785f72172188c0b988b911760694435819b00020eea05bc0b7015700eca379055031a45740e3805d22aa00ec05384410155063682a803b00b6063410689e0831b029c047803b00b601748aa81dd2172513c0c69089036611cc8a5816f102609ac1fc41dd80ba455401d9419289d06362ff893280b700ec047805b041a52cca37405b80ba45548b386e10076023c053805b016e45740c690b90cc2513c23989a9229606c40eb83ef0ba236bc844418d80b600ec464808e80b701748aa803b014e110482a805b22ba071c055c0e51eb611cc4aa914a80b7415402e91550d7e01748aa91670076023c053844100b642240d980e51eb611cca0c914b2172248c1f5826e80b7016c047405d8076029c2368f5b2bae00ec02e820d014e11b40ee405d8076017404780a708da3d6c232914b006e11040c691670dde02348ae85d1058a42e404480ab0cbe1fec1f588212a5e42247d393fd1f390b16047818d22ce00ec053846d05a23d6a0c6c03b00ba179c0478043014e11b47ad8465229600dc234845b088238847128087217208ec0c681e105920cec9b695d6810f022491f80aa80bb00ec053846d299641547ad8465229600dc0478441010e457402e89e4810f00ec053846d29963d6c232914b006e023c220841d0ca2017640c92252d49016e0ef8e268077016c8aa944f00b645548b182cb22ba173c371805d011e029c220803b2a5e42240de85f7077a037c0cb8f9d217208e49bd403b814e00ec106858d2cdd00ee8b191670cb2016c165915522ba1b8c047805d014e110404393831186227401d9089037a48d425b93728077017c8b380430882075c04283eb00760a5c8a5405ba2c60b2c8ae85cf0dc6017404780a70882016c7ad822d058a459ca979089037a17dc0cb90b905a34e64aeb42c5a2c6029c047805d0596016c7ad82c5045a457437184410cb217cc9c188c3034a48c444e82d1211206f41318fa71aa648d40cd8f9d2172120c02a936085a3010c03081d701090b1604782c52cf5016e8b1915d088211ac233805b05a20ef6106920d0ead0b462e786e3088254bc84481bd0bee065c85c82cf8472483202dd14b22c6457470f8e2322ce0b3c844805b041a59ba02dc263037a05c42f986590752173c371937327060fcc1f688c3118e0c3c0d2889d0b5a22d441c8eff03361ad439b87930c420a441ba805b16ca4dd2167c04322c601840eb808507d650b401dc5cf26e64e0c0e888c7222a4874095803a8597017405bc6bb011d023620e80b680bb01748aa808d289d065e32e825728123552046c05d22aa286c04740878d7e455202ed16320aa089c053844100ba3d6c12a8035011a42240cb915d0dc6071c4f294f91032196432e922522ce42e4055808723fd023601a82270bae023c053844103662474409881b24620c3c7eb808c832f378c047408d81ae365cb3b90b880bb458c82a82270bae023c053844108ce452c01e805d22ba1b8c0e3891d11aa206c276830f113e40ac310875124b9017682a803d22c6089c2eb8e1f1c46184c07d90890366247449188d51026206c29d81a524620c3c6cb9167032e42e4126825715b2554402e81e7000a023488a4197895201c470f8e23012a4e647ce826100b22fdc02e81970bf60ff4439889505a20b3c89f87ab21d903ee03081df0c3d023e0478ecd01f64de2160c257033503ee053846d2a69023e766953522c60b04047820d0eae48348b3866f2296175476680a7088250848ae81d31a721ebcba083da811f3b349bc916305823b34053844108ce452c2ea808f22ba1b8c0e98d391d1a1eba047d16301f6459c0bb85e10de617fc04742c9aafa002a047c45d08ce11ac7108e2501b63e7424b810b27e215ec95e91e0811b19742ea88131032206c0d2923110520c3c0cb95510b460efc34582cb0592023404785850f22145a07dc467229617542208d971186231c0d29231243a34843d7908922ba18140ec9569047242e448d80fa85833b3405382c12a6a41540e2844108da11cc8aa914b07e217d449142c19d9a54d4053844122c641542eb82271d9a00bc0e2891d10360c3c6cb91670582455437286890cba42e405a920c8583029c220916320aa175c1138ecd005e071448e881b061e365c8b388191052204c918846722960eec3d783eb22ba0b041de93fd1f3a246c90690b8877b02d405342c18dae1bcc344865922cd07762868f2c816f1bcc99140a78582029c0ee85d9077a091caae915d1352075c84481b1007e211405b90b90122578412b8f9d0dae3e9c41388a108aa126e06f915488ab55748ae85e729e61a848a591670ba246f48fe841f890617f21dec5d9077a455401f841f016e024435f441f8bb20ef48aa9055007e083412080ad2172107c8ae86e7038e115433286c307d6198c8a583ad0ffa179449387ff2112126c34e47ff838e095c3b4449b9c423894030849b0d7d1da62e985f71bca22e445d81a5102a066c00091a2893705e430591d92c0e488c387849a8d87071c9fb914b07de198a22ad15d0ba6071c8aa91670e0e) (ReplayFast.packedGroup 6 0x1b644fa8d17098634c2875c58b01620544b644efb919a2ee220fc41f0d6d2a5e26384cd152d352e6a580db01c23bea3a0c0b50e8253624a4c10914d91d0634c89488c6716ec319874121d54f7e0f590f11fbd208e411820aa79f0a8464687150f014ede3199410a76354043c24a0b875e0ec40858a0b2d154ceeb0597389c3f152c99d4c358eca30d2652c70d0a692eee2bf8bba990b15fc2be8be48f2f329453d80bd19091cee70f94688a771e5c39d853aa74752f487a53a18aee159c23c824708ed4e5e84881c123153b56a4787f099873b540708f628353119466141a78352069c2dd83d49ab32b2c69980bd1ab12cbe5978a2ea64f02d4a6c9457009a092a872c1fd264d32a6a868ca8a08f411c15990e4a70711dca0c847889ef13dc8f1924502694dfe29f8ca2a48b00649225373851a4dca9bcc287179d12260618488a6eb1334b2f537384fe2b82995c4bb19a51d963b2932aa6c7010c649534d83a244329a2c6750af54cee3a0933aa67f147c3a2961ca5c71394971448989761ac42444b73a47a2dca1ddc3bb0cdd4c8eaa195630e01308e2c08c22a47f152491f4955836e25521dfc1bb077d0b460ed82d08ed306dc3b44b3b808a503a3ffc20f0ffd021e10980868fef08b43fb49e5ace22cea3d0c31728e91cde15a89e487b7083439b419f8b9e0f6a08cc119033d07fe3d081fe9b9f08b46e751f7862a47da331c73d0cc54c8623993b0a633165cadd52f18c5655928dfc67125e10516010814496e313ac5b84b7d8f4246fa3fbc7f716f9473e3a091cea5cb2d549f950f18e8243c23f4c1b10fd137cea1d8df29c57097471550db8a8e436a970c53325661f3a2c7c37b0b1d1cb62c6872ca5bf2a540848cf4a5bb12ec6604e019c02516a4f8c8ed13e223ca1c2c36f0709217679b82332051163e42e858f23f64a542aa85532b414aae5248109173547868f088a2a52714e4a9f527582ae2dfa651c581194534762c08d1c92671f5ca5889329ccf16349a24d1d9a3a51ca580cb9323aa2e4c26388a510f62c02658c4cd098e32c2611cc23255d398e7a6822d226939867318e610566399a92fc13924e938ce7198e45089a364292ec3750fe1352e6a58e5e9db33b6472f844d1dd548fe0928efca46f191c8eb52258e86045418a82f48917122c9cb8880a447052c97a4fb581ae3ed27d5c0d701ca3eaa8ddcb7b2375487e7b180e522e93fe62c28ff8955719fc3428aaaa43b0decad552118f120d32902c78b29ad47e6adf8828a3c347ecb014f6d88ee092423c4ee19eda03847704f87abf63e1a8e1c7972e2d46ee1c0950518750e161c383848b571394b1143818b560e028a0c7332ba10e061c08a62a1db0c54990508b86d6297a742ce851cee0acc0c85061841a0d92738c3c51ce10e161c28a4ea05b1e2c39795f52dcd3fe62c38be49c9f037c0728e4e9f0f16143d44eef9f0e3cc406e8eee9f0f03540718f869c472c8c71142e3815a47640a8947685c30b841714ff788da1382255ccc5095612fc2568cb29d4b3a0c73a82b31d493f8628e852f29bd3f6625884c719a13efe5e3971317993eee15c910c9f4b09046cb4eff8b321f2435f4ef381e60a7a711d14d1d860fd48a04de39bc6388a746c2131ea138e62c696b29c473bcc06f8f509c3f004414f4491892202826f1c0e501ae3e4a6e8c58d267d365e04a92de9aeb37141128d849ac349ac7df41b9837206f488747cb893e1f2c1f193de895732dc2558cd09aa7178c71c4d398e1a583a1ddd543077531260ec841d0086584260fc2691cd12fce3058c48840f083410347718de61dc2138c2710cb217ea5f8cf97042a3e12068c3c101a11ebe1fa93cf0f5d2e9e1f584e08ee317fcb334761808658ba0cdc00103350fce3b0877126560fca5c5c5672b3d2dde07792150b62506a3f7c5650fdd2d962b293a09293159c4a44b3f8a963e9493f951e967b005c45e86d2964b0f84a3849f5899e27d2591cb2322860fdc7604b2387de0fc47624ae78986131c58b4a1f85aa0e5a50dc9e5205a0ab47dd49e585560ae47ec49e182fa470a4aac5f70ba61884a3394f4836b06d47fb47d19d521f42499c8e729e106d60da81b703823a0a46ac90b14b923262e981cd2aee4cda44ad2ab28e106d68268ec5036a420a439c4e525c121c61ef83e309b521ae70680aa8cbf113432f48458bee18823a7d2192376140a389c7130e9d20a6098811f0a69198e38d92368837198c20d48198b76181c9b147e58fca1fee13c8d148fcb57c458647aba1ce412c1598ff28e6f4d6c398828115c11b0e4a995ff04151afe19d89948d17056434546a18d8a042c36086bd0b32579c96d92bd09d253b2345d319015519be3378f8504ae3dfa337c25b2981198e07380e11ea11946506872282e705cc76180df1cd117ee2fc96088beb032c03287e48bb314942b887cc8b470a0c4df453b821e4b9228bc51d0a3e18449ef44558136418220dce5701ca001a1fec3fd1cae035c73443fd81b6038477943f981c23d521f9c0850a9e2dba1f6c1bd1d1d019603280ca87a348c46a943bf9a42098c92f43bd94422ba45728ba715cd0eee845825d04b63e62168c061007e106a165c2cb1d06074c82642cb838e071476242c9ab4607140d98e8e858b098ca8e41dda4220772137c5f30bf2420a0fac5d729ee14120eec5d71b2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c23c6c5c30f1a0a3c509478d82724adc4fb92eb131a285239bc36d06de24c2325c309133e0eac17e897a8c2f043c5f145c78756263a2e1c9b904f6258a2dec79d2e150eb60bb817d075a3ee22dac9172021168e0a9815106b113ce69d822f07631dbc3ed43ad82ee05f41b8c73714350d660bd81772cd250f4005424d849a3e04005435586c20d544d142538b5e525a0c0c56528c5042e00a817b2801009ea5592150092094200ec36300150056447801d02160ec442280150b46271c4e189b7135e1b2c4d682530302543c3ed86a9004d094e2d189c7003a00544d785c70b6a1c7c2e1869d0fc24b244df4027802a211400e85c70b6a1c7c08583ad2312009c8c98a0709ae2772013c4c71089005600a83590216314439840158b8616d4013869f0cf2211400e80150762163405a83710f1a12a412989fd142e270c4cc88f32dc5094e2e3801d0b6a1c7c2de864b0fc2466c42282530a821674452862924f6185c4df8a1113f2274c6ad84f32cca267230bc617051e26b2129c57d0b022802013c253004e002a422c9bb0b4709ec1ac45919f6a3dda253c37513650ebe1f78ed284a702d4129437182160eb41d8858d016a50aa129c58d26dd09465d582510015009e14385a2804732142d0401d803a49ac4b5401d803a282c4e8401d8046007444840238a9e0eb44e894d10b6a0c5c32293b0803b042c2a783ad004600544e895970b7a00742cb9407035e009c649801d002a0214254810b07620ebc01180c9094e1aa437988b3127624fc48289430b2224f210ec253043a002a1b2c365149a2f0c1bd8bb286cb21141bb954a867f0cfc1b28371108b2a0c1bc8a7086e304241bb838f19e90d969e08bbe867f0e1496f81fb86da422a005c00b108a0cfc5a2837111d227a48d888a7112e07ec51d81fb1f6e2d149558b4511d227a44228365128e07ec39191b1114a49ec1a78b4b0f4e19e43148b79076622f45d4970f0f76033c0ab847b14823b848b9812f07463bc2520cb45088e2e0a51dcb4516b204247c541fb86e23edc0fd8b5716b507ee9ad884511d227a45a288cd01f2055c3a18365022a0c54ad4854f026a251c17b81fb1f6e077c98980eb168d07ee422909f168a23a44f491b1114a49ec1a78b4b0f4e18a45bc88cd25420c1c15c8ad920423c4c0ef81fb0dc6415a4a3cfb707265662474c1050b1613944a38371108a0d3c7db8b4516960d946108ca30282228c457878910ca23a495c8a41061204241d38367069a29242cc924891d3162cb0d8a3b11d20e4c13d8b36947747eca68858b1f6e2d145ad8115062a1d0c0838a492e922d345c896211109251e1b888451f6e2d1429b85390a8214fc4f484e5020a53445a583650b0229044a38b5b1702045418a874320ea5c0409a8b8715b2105420884c7060e37fa4a3c14129a20eb42c588452c3604145a285990f3a1cfc50688e907260cac4a38b5114765774405940b005210f42878b5291d31cfc3ce8599028253441d6810515e2025c98088e8948321141b28141020a162c2728fb725722e6c5ac85990726492496c4371968a0bf4523850b0a7214fc4f48845069e2d145a5858106e228e61b995f686e321141a78b45148241d45218a3906e24a7a523cb45108a0d3cab682fd169630844578865074e0dc451c48e98a8e4884474876f0ed63caa522c58126d528f62a0924f255d21165228a3d15b621141c996632e1e4dec5b18b4500162ea4084920d148e378a522ca3d15b62114b8786a9117a2d8c5a28a45032a1eec5c64845a17e2d8c5a2906d16b228f40b68b851726228c8fd8844a17f41b40848b44a0db2d8c52290bf147521169ae8844947b2d8c5a290d3147a41b452250d396c62d1400581092af52d8e0058adb26b616545a34adb9f6e2d1452490d3114a21ec314927b23862e1c2bf800b16c627a429c91c5076a2e0446680f915b655b4a208b5aa38b2d1429c84ee96c72d142bf8fb70b16534408283b316965bfc1ae8b630f5205042ab9310a387434c45191fb169b3edc5a2816d1699434e7db8b4523622e4c9b889e9170e41d45c04b4d96c64f645a648e98b1623a491050bf968a5cf45a550298b1e0dec1d34fb7a17e3edc4f48b4500162d2c523878b2052328c479853f256229045c99075148542fe5a5800b26a62d12836d44b169540a65a285812539404e29c857d20593ede0058b4520862d2a7c5ca3b262e29127a2cfb7114d2f8e17e8f1090af04e442b4b458e622d121c3c38723864dda1cfc31b073d2d2664293d491ef16041a993ba8f775dac3ed455191ee47143dd448989760de424485530aa24724288922c968705b45c98be493d3002c13d8b42908b27a45a447578eae084411590d2882b101420a8534843f06fc422421797c6085c836821f2051085e10b823121a536f63a58599022a15242729012825715242728dbd116614d485f812b080a13fa0e6cddb1c8207346bd4c919922466437391909de33bc406b80df1e893bc67c580e51de112ae9ba84aaa81f2a1c0848cc88b7316e4ae7843ea813559c6ed53fb886e11f2083c549020d0ffe9748d4a85db0bb47c04107820e0ffa9f9c78b19454e5e2c0878b13e21e927dbc897262d32a665488a89a2f533c12a47379f721cdc15b82a91f6d197e2ea865e93eb152414b94992c5e5142408c55310211b669cb8ee28987) (ReplayFast.packedGroup 6 0x5043ce850f19a62f3c9ae91fb114646c45c98cdd25c6331a4e0c0f9020a233466e49bf94b22a3a4ded22726fe2a7a4ddc4b12b9a14448e449b78c7e25a43c149b398aa08441078dc4935f084411590ce935b1474298852f2b290f460d283d082bf025402d958a829b057c0a6438782720e1a4d5c6710b9523c63a188f105ed005600a938e934f005473842e3802a0b8a3e5c0150f95268e00a8dd08a2f005428b499f802a528a4cec01518f510ee00a843a933700547f64999802a57524cbc0152bc9263e00a95a6931b0054a8b497b802a56f24b6c015263125ae00a97188d2b005434a4969802a4b1a4b1c015237d256e00a92a6890300542404959802a581a4abc0152af1251e00a8e2892870054a71465b802a196a49fc015261524f600a9254927700546a642bf802a0afa49cc0152e8924c600a92d0825b0054096492d802a5972494c0152bd1040600a810091e30054478463f802a18fa320c0150c81249600a8b74922f005494048d3802a234a489c01525b5244600a92bc921f00549144879802a4762215c0150855217600a91de8b9700542e54029802a00a21dcc8790772086c42e490d96463b0a481c5b72bf1222e14594b48d472af405e8d4e8617414c115906a85ff0bfc1858c368c9f454c15a9064828b00542c681448b570fac3274363870a5b0c54a4035802a162c44584e50026564c5a080350fba54ec35183630b5632348f180f5022e1e6c3e092bd0c1a27822d5c58b111600d4a9d86a30b56052cada46a3a5ca1a7a2d5c0152b261194a758913244e00d43b5953b0ebe1f745a0871b00260d8ca8b85ab0d4614c4481860b00d61ca48ec8c79141a1f0448483890fe21b84169905892132edc65b8cd1096a3392481c5310ed61d7c30887bf02962832351c01509ca004ca3588730c1a0f8c1f381eb18f2476450687c12cc22edc1c487f109722bd22d5c4e5022a183417a40359a861c6c8fa95931682162c00985ab06c632348f18743022e1e1401a89032b6900d600a84e52a2e17fca17856b006916ae00586a308e616aa482c7dd1a85240e7038ddb057236ea474c5e312e922460d88ca8911f38146eb82ab1be9217e1098d7e908b153c3c1480782a62d823fccddb044a36523fbcc55042636422d5c88b0b561a7c33594088f1b162435794870a051cde84d901d05663f2a043d34312b500d605a8441141a53646ed8d951c9208fc01a80871bdd1ab600a953d2c0d1a066c082251b810a5655582948c97085432582ad0fed192e1168f288b472e5c2e382ad0b45185e2e096512b261c9a2e4d133201a0ab488145c79e7a084c84e45c3855a3cf22d1cfc71fa1163e78682251e7910fe2a395932d92101443943c99bfe0ae46db428b844a0a2a1d6c7f91af90a565688681155d0a2e1138f7284e730bc0ae9033207e3d2a03ac27300ea12c425d8d3084e712f426484d11a4901d669f84c71a4d006e9728edc802709cc4e2801b00260a2c4e083c90b8616040bb817d122a168c1d68d43069e1f5ca7f89ca803709cc48a82730b860a2c4e089c5137a0f242c092a512b1004e139828b1382004c4de8317051a24e2009c2730516270414a86430ee60c5c0938273135624e40bb801302fa006c042807506f33a2c758429584e60a2c4e0817902ee0c5c49c812f11650a2e13989150212170a139c84504e50a162c08541205909ce1458737069e170c01280130042006c14a8273050a24c4aa492f306f2185c48742858b860a2c5ae8273052a24c2139c2950b860a2c2c08737069e0a1421f8273289605dc0be89290fae1ab46a14273852a1cdc4888363001609cc484443f86ce171c488836b12110a561458737069e170c2e481770b6e05f452282950e4e30bc17d843f0b1e0d9c1bb89570b8f05ec0be814125b1163e95083a7132e218c9588b42887f163c944843e8b1f05ec0be836706f6280c4d388df0282484214ac5c30b1e0d9c1bd837706e60a544c781090756286214ac5c30516291414282950fae4e2c4ab42958b860a2c5228109052a267a2c7c5c3051629142c08737069e4a2421f82950c961e3221fc861100e286417e85c6852b16640a0879d141a162c14285c30b92171401090e92b8205b421f428b8e6e0d3c14285c30b920a544d18845125a217c145858b21d2263417e810f2ada0e9c925853f10c6163c2aa89d72562287483a85a10f3a278cae084ad13dd217e0a0817b02fa0d9c1bd92d914390a5614a892c85171cdc1a785c30b9205dc2db817d0e4e27fc1458c2e908b054c39bc5c902ee16dc0be8737020a1c9c9034737850a17240bb85b702fa0eb41178d3b09e61f5c390467b8a820dec33d428b85f64a82142c28b050a266c13e8956850b1cdc422885f0fba0d74142800b06c600ea42fc5bd06c60a14005484584f625a2403c5810f1b0e9c42f880724f6494a39bc28f141d185e1d5896c8517170c1458a4505290da60a98c2e852b0db42e18109142a185c4c6428b8e6e05e40be828b06ce0da4486874b022a0be2145c92506360094009802102fa006c14a87e10756243c145839507110a2e18b828b12050a562e1892d02ee05f414a969b12520df4278828b121a0c44481429586360094009802102fa006c1d5890f052a0e5487a47378636170c0128013004205f400d87dd0e6e1e344968931267624a41d5890f0732)) (q (ReplayFast.packedGroup 6 0x36ee2688cc6956b2ad49954da5980e3314b9a8ab49a8b13442668a9e945f28bc17b8b0a956b134425e8cd0896b12ec6a244b392120bdc25a8c07153e12cc55a44b59b76369425a8a9c9b77132c25c8a989b4b2acc17b8cd0981b2aa417b8cc495bf1c8c87494d10e1e13e214ad5c305ee0a52443c2fd061229aa17bcc0d05ee2b7c1b6834f1b4a4a841848887186b09ec609488795be30d44438c0d0636139caa74da59b4a0c2461a8887181a0bdc009955704f6304c4e2c1051389369656f8c0d05ee0db41a793bb074e15fc43192b12aae0bdc606827b17da41d49b88bde986b303461a8d5184f6305a61acadf06360e6c4438c0d069e4bac42a829304f647dc6094887910e303617b8a4515bd28e61ca894685ef0bdc51c96b690c31bdc3ee42f785ee2b7c18d839b10c2139c477474d9fd6153c8f182a5186a4b3217bc861158e0c5408a87430a9e2b7c1b6831b23ee0bdc7f580610e9a3f8c9aa8dfd24360c1c57c8d9e8e9b045443083150e860bdc563806115be0c6c83091f71fd60a4c0ab854f00260d3c3a6807f03be075c43c925711de1c448f184e712b2007c90d824f02b619d4369962510aa15ec6d28c0c958f0c5408a8d5090c32b7c1b68ac710c22db25bbd70f0e962ddc96c4db7a73a0bd26cbc043142d221e51c888695bf2b7c6c0c28300392b7e56f96ca978704148744adf88a204245e18a39002609ec56f8105173e27145df4adf88a209ec56f810920c22f0c51c8b9f069e04543a58311177e2ee42a78595137a23345de86790cfa03e45da81352e0202d42c6941709c52b7e144827b15bd2f0e6c0827b17853606228834f25125b2a61ac8450b6630d2351c6a317c9329e93685e50d4928e66c0834f194e0a0c00e82fd021e0dccab692a1249614fc2aa8d971472327a6cbc373021e492c2aa83a710c64ac42d08a3918fe41d42638c889b030bf408783731e21329e17e810f06e63c44141801d05fa043c1b9834f194e492c2aa8a389aff1f5c5784d518a9e353e0a981349a9b16642a78b5f12ea26b488b4d3f8bd2505c5af84149273004c49c90609a63139c1cd46338b5e18ca693d42308fd34968308a1a9a3303dc01444e78e96166408a80130b2a153c18a89430fae03ac35e92cf2536139c27b959496ef045492382f906222dda68bc5cf0bee07043114ce58bc228ec1284cab8bce1a7a654c98d08fd324e2f5876f0ed607bc02189ca96fb2df41024c7b88f611e42f384370d3d26de28c84e9136d31e64b4887298bb17843814c51876610ca55fc5472b6926f69d491b08cf71fc4106cc07041a2afc6a8935319b908363d887dd0a920414a688115137a33bc33d8d5d255a0c5409a8ad129a6105c0b68d1b041a32aa33dc3090cf62b424dec7b10fba26f46288c5d088a0a149448ace98bb1e2c83a8d19194531461ab835d18de11140b68a8e937b58042a4810529a2045495683150e3604d4a6986bb1a8647d46e4878b0f625ddc4de89f102da32b2465c54f108a495c9e14445998e1114676420d899a232a104c20d0411057e106815e90db08344364903841a4f32356c20d1205002e356800a804f0834013401b841a006a176c20d05d92fce1069444802b00540054be3a1d6002a5d5cd17001513f610684fc973758640054b91ab0a002a5c6d3a100151d063a0800a970f4c9c00541a98352002a5b9cb7300152e1610693aa926708344994b83841a4b525c0cf6d00150b8e171800a96ef08345f94b75841a2dda5b1c20d1b2d2d6e106955496b3083476b405b841a016a5abc20d2c351b0e361800a83ff07fc0054b53ab96002a4c7c98f001526364c6800a96a30834ad64841841a21025a6d525001528261068a08894308342504b4b841a4eca5a3c20d24b508161068204968b083484f4b43841a42a24bfc20d12fd2d0610692b4966f0834ab54b23841a4bb257ac20d2cd51cc6106873095b70834afe495992b2002a56cc20d24651436106850c955708349df4a49841a4e22523c20d25c9290e10693dc9483083476e44f9841a13e20c5c20d031528ee10693d2943b083462e4805841a201250dcc510015286610693da942f0834a1b4a15841a4d9a509d5ff00151d763ae800a94235b640054a0fad26002a505c20d23dd281e10694ae918308344604a03841a58d2500c20d2ab927fe106956893fb0834ac149f9a9b2002a4fbc20d26f527be10691fe93d30834a5549e3841a4db24f0c20d28712166106885893bb083490649d7841a484a456c8ad0015274e106920e93a308348e546938d26002a122c2450015091e123800a8307060c00549cb841a4902124c2490015090e121800a847308e4005423d847a002a120c241001502d605a800a816302c4005423f847e002a11dc23b001508de11b800a8403080400540ad815a002a077c20d01dd080e10682028d231a4400546998d32002a352c20d0d49095612a800a849f093c005469b8d36002a0c2c18500151a5e34b800a8497092c005469f841a1a7a46bc20d11ad271eb7c93809387178c2e549c1887200a2277cce5137e1f7467785810e7e004c2a789c113861fc408a8315026a271466e8539236226044528c6f0c520e4c0b684ef05ee54dc87880612e0206aa4e2c54f062a045409a873f0b3213942c59601020e10fc5b7871d017621e4ae7891125c5270e2c0928518de) (q (ReplayFast.packedGroup 6 0x5bc04480e51026448491886ef1b7e44aa192c013131e392204ec15301390be62e991a31036227c31086270bee0fbc7914277806a1a6425d84c7096a330204ec245064a2d5401a809d0df209dc3918385290e1c3437d86970a5a15746a183cb0a920484188886f05f200741cd43cb863215249288121126e0cfe036948084ef00d41928697047e091413b801d067d09de1c18035013a1bec2548679069e09dc9e487a684ef0bdc01a8013131e29743a982771469027619280350d2e1a6411f82450cf2007404e833f05ee0e0c27a8aaf15020f2c1ca8a6d098e46ba27ac34f0f4e23d443283cb069e0e541698fdb074d0e0e17b9278867f0cfc5468c6d19d24a141e58c32867f0d3c19f8bd318e62a4c1c184f5073633dc7ed853b079630e227ac01309960f2c1ca433f8796160433c8013072a0b4c9cb84cb067e2a52265c7d712b50f2e69891f6867f19e41a796bd0f5a23b44279295067e0e5c9478c74872f0d3c92f433f974241747ed86ed0ede1cdc12e9058813b0074122809d0fb60e6c19f905c82570bdc502812b19ce02f4606412b821214fc638898119e502761228035070a0c9439186970a5a052c50694870e1a28fc5aa824900265344aee812b2816202c014809d087a47e4198c397280a037c742412b806a0074192872329a209141c286970a5a052c50687b10b16521c3868a3f0d321a4411f82490026578c9fb800f2bde51ec36284a512764f94298937d0dee0e5418882dd025628bc1cb940507960cc405f8a96879706446fe82b31ced0e5e73080e71ded0e162cc87db1bed0dae2af853486633efc17b8a96864b091401a8013064a0dac95d89590d2e1a44489896b0b3230bc34c801d06620e141b382df05ba04cc097960106220e5c2ec8871285e1c1a1cbc6f70f42184445983e3077a09ec58243858b32004c4ad87d50df615c42ba94e524a204cc1ef929686630e54169833086d71f6c2da4325848a00d434b801d185e004c192896b0fae256c49f8d61072a0b7428b432587360cc412cc36506c60e141b582f714bd00d601a801d064a1f8412c831507290966192803504b20c543f04259848a054c01a83250fc21dbc12c8331003a0b4a198cd291ff50c9612c801d02a60914192905d05a6091401a8153003a0964192833120ba16d42f1823f072e13fca43852d0e4626d438687cf244e32b479984cb010d0e5e2da8b551bee1dd4189886f0fc90cc62da963f1b824e4a192c245006a054c00e8259064a052c2da87750ec6178c5aa8df700260e541cd82df0a0637bc29a95930e36489c34984650b9626d41f184b2864b091412c81530b6a2d546fb801d006a004c27f964d290e1c8c4da858d0e1a489c192857717020e5425984f507960b7c29a83e510f10c960a9824504b216d4b268723244e163422084ff136a178c2968b5525ea242425a88ee84b3007401a823f1fd61854198814b2912096416a89df072e50942dd87150e2e58fc73387cc84b319e41a790d722f609644298b2d13b62ecc192889093b7553ca2589da965b23bc5e6489197a6308c5e8433f867e3cca198c035003a185418a83308fcb41cc5d843319fd60cc464682a10e2e58fc2c692f5191e4f441cb82d322f5185600e80350fc21f740a5815b062a18523d0c12f1b99185615087a12c7d13fe27f964c87d3166402ecb2d073638ba01ac24500ba0fa40a98547006a488228dc1eb115228b21f4c1530c2a23a400e805d0a363fac3ee873f0b3221142a785db0296056c93787a1022a2b1c88b94ef285e102c3e083e88f433fac1ca82a12b8a1e6497a461582a6146c3ee805d003a08fc1228c2f1a6e2d54745876d0e1e16ecb1f87a10c2a0fa62c6873f0b322b1c88b8edb24460fa230ac73f072a4f7c44882d30faa598430a87e48f4309140a98d37185e1c3c28d805d0eda3a2c2f18b550fba1cfc00e823f0f423534b3087e5072a224416987d50c2b28b47ed92c30dce185228dc05d048a054c6418d4280bb091428d805c9c931c34a43405d8fc2007411f824504921c8c5b0837d1c9a053c7f596790e2e58fc237913721ae41bc8c48f770882070c02e451b8fc2162c0a98b611a86590492c45038e7e53a40098b55272616642dd870f1cce267227fc465088208fc122824909fe1c8c281918921ae41bc7bb816f0112248c40983eb246236fc8d093fd0b21140e39181b120de4a8c0e3967f233513fe22d846908ca1a6c0a9850309fe14b40a5851a9c83392436f8e409667165c5994e8b8ed61f82738d2bb13193746234926486630cc4a264c438e22310a6e6c1ed1ba10f261e48dcc9c53419480082b9224938168dd839922e5002e34b801312ea1c4492c8547001521c6009859912261f342ec925110e224426fecf172046417c8318df5811238aa6f7d64d0ede1dd4a854dd1916628b26e4c7790fc137062c584e502a6052cb208df724dd354e0a985b4945b28bc51682f716222c2464b8afa945b28d45168c97144934de6a18c2f0fc21db401a93928b6b16d48834d29a1e6416a67cc1d326ad320e5b08d5312ea151c01a4b19a0ca43dc1599000936b419c80182b321f112d633c834f09a212ec58c8699136a12d44de90751a6d2c6625d84cd048a33e400e8d2b1906512c69487a105122c6255ac4c72b0d1d6e6d28ab50eb5369626384c9180d2ad66d28ab52e6a) (ReplayFast.packedGroup 6 0x168e05a869908f50276687809c8a370d04b1244f589ea374c1158dc489eb088c1138e148997039478344bf943227bc625445ba39a491481243698162060c12a434d869a089c1158e82869b3a241118ec6868b2bd411d42eb939603b462e409d8122019c014402b93c217ac50b8b47008612fc5af802b06d250cc3878345013a39e46b282eb09e902764f084bf06d257cca1985c1013a0bec50b800f168e0d3450a85c2869b0da4a1995f3097e02745a389e1069a1104265434d8c2a062c32286d7068a1d4425f81b1284627841a68fff0f5e40121a6c6150316191436b834506d250cc387802b0bd62d7c3a881b128462d1c4f0834d0f5e36d4780821305d63f321a6c34506d250cc387802b0bd62d7c5a389e1069a36e4175434586d250cc2e095f3097e027450b800f168e0ab41a28a15040e171a1a2c9e1097e0da4af99433013a0ab41a28b4708b6132e48180e10a35116e0c5809d0c2a1914a1183692be60ab41a2875103622d1c3104345868a0da69f18614868b00ac2f58b5f097e285c0218b472be650cc7568d6b1ca61c3c1098e9705d70d14265857a805718543a8809d031606c450b80430056003ca118b4713c217ac2b18c431556168c1b489030c8a110422d82eb055a18843f58eab1d4e394c36e82131d5e27bc74b4621855a1b5c22080e11e761ebc79c42eb8316285c021861513c2508c2d183690c8a158c555890308b6110436b87510362003c5a382eb0e0e27bc1a684f50f5e3f341098f0089eb39cc1098e50869b3f3c1098f0285d71854a118a170086062c2d185631556240c22d926313c210d42dd85eb188615dc2ba856916be003c830884105d60d32003c4f5280a001a2d1c5630bd62784a118c43097e027417d8b471432168a30ad42329a21c8a2e1c2070b45146e2e18f04897f146c50b800f097d183e17b8a6714d2410c53645b998760bdc537451b813a2d1c2f5864b13c21c44a1185068a2f3d041568f088a0f50ccac9960e89ff1ed4413889f0bee17441fa82870c4512fea1189e10bd6185c103409d897e2d1c04e8e632846062c4f0831702665644391409d897e062c0d88a170086003ca118b4713c217ac0ad94d10c2e310c391875126120c5c3b59461172e27bc42c809d09fe141c75d80db1f1d141ea118b470a0e08b47a145078d0a0a0c4b944ff89fe08b472a8f430f5e3d1a27fcebb223a1ebc89444bf8296062c50b8043001e508c5a389e116aa0da42658aab16ae12fc38789030e461bec3b792f52612019477842eb942e00340c5876d19260bac0d744f5a80a393a1b4c3692d1a2d6435793928997157c2c6801a897f2aac386818b16ae1d4c39144ab8bfe26aa1b4d65114290cd60f09412866731c4636810914e10be63a188448583286423e4277866a2df2124d203123909161b48c58847f47ec451880d111258e4283887c834f298c0d0d73d1521045eb518761026903d607a86e10dca467207ad18f0db6464204ec09d0db61b8c80390fd055a44aa04ecfe9013a0ab480286df2015027687d86df220100d687a8ffd055a4462005c0350d2202740d0871100261a5c005948909960ccc4ac88e90a8e2d5434c8249003a162c64691e304b2006400f81170b72573c07a80d31b3e035c6c441a18016185404e80350d2e1a4412281a7003a09dc0d0823e84ef0c5c46541a18026244c4ad86ed0faa1c5c48881a1054108fe12c87db22f5069e00e800b0c2a027401a86970d22091400984bf0df61bb40d389130faa15d438b891129ca0a84b00823f05ae04bc3d088b304ee28ba11fc035013a002c00986970d22244c3ea8717054224442ba94e52cf23fac34c823f048a44c4714860f0dd212ac17b827721aa295a0d3c4bf0fb6185404e82c1034e0b5c46542c184b200d425f86fb0016185412482c122e203947af42c184b200d400984bf0fb6263c3a886fb0016185404e86990dae08fc122824909ea211418a9601245e0a7c70280112e222fd428b85d305820be427f451781ca3c4a17cc95505f113d60de9016897f00d400586970026256c31043cb8a9e1df2005c09d006a1a5c348801306563fac31585991226002c4ef82d51a8e1c4438b8ef300320f2c18c87d72b82153c4d043cb813a0914195878f0c2a24da005c09d06561e3c30a824503d600d404e862b0016185412284bf11520f2c40344bf85ca069a1e5c62b006a1f5c04e832b079612fc57d8b0f1616512c58844bf85ee0c2451943cb806a1a6434b871b013a0cac95984bf0c561f5c37d8615047e091412485170a360f2c51744bfa86a5c246f391da87971a6436b83cb09ea0b046f284bf07de2b8c12b90a28e3718ac01a809d2c02002ea4487d7001518ae04e832b0735185604e86150c561c6c1958a1e8e3700d437b82490c2a1be490f801d04b118ae12280350dee0274009862b12b21c44403462b8c2a00d437b809d0d2e09142dd862b0e420074b3c82a116c20b54310c25922f50cce19987a28c2b00d437b86eb013a1a5c34882450026244c6b0895b0aba1f34a4487172cf2277c5b045178a2e40f22aec91312e114ee48887d48a2f40748228f0f0dda1f6c04490410f6238aa281c01d072913fe41586fb0dda423c0728f2489eb41dc0728f1e8583174c45c88bb034a20540b794f523463c8c79780010bee0b0225ac1050e450f2e88d8f47214a)))) (q (q (ReplayFast.packedGroup 6 0x5042bd8a1929a22b7c10c846f0f452d0e5a18fdd057640c25a1c2b1055e3f023f6c58d0e2247d40b187ed13f22d1c4a9824d2ae613d446b4b2d89ea0934ab98255012a241e0ac88d684bf02544e98a1d015508ce119825f09fe2d0c0ab8153165a163e2c78fc3120e3c3411682ad2bb1163e11282271e920aac2c74b4384be08cc4b54b2da7d22cae3b787e089ff097c11984fe92d749d4197906089ff055c44542958b32282a12fc23302ae056c3d6825f11d60a5212fd0610466055c0a9802b28461eb4197832d0b920cd45ba85c90362078c0ea8ee9232a42548c2917704be13fa3d6c02b0f5a25ac10a8f72962f078c56c496b805640da3d6c213204d08ce83082330282055c0ad883b195600ac3d6926d1b1a084c62a47ad8b321f74aaf4233a0c205040ab815b046637cc830814102ae056c11987ad1bae08946c647ada0c2054c0a0815702b60cdc50590610b321a043ee832f1bed08ceb468af70bc61eb45a8866b0d01086e3e587ac8433086410d823312d5086e78b8f6b04363cc258ac09b01221eba582c02b168e094257bc56f16be2d5460d4277865a0cbc13b4af58a9e0c5c9db4ae386ce2734169406d80da01acab79674957705dc0bd824c956b146c2bd4aab88da5a32537c1d72aa5297e2c686790cfe02d42714a47aa7a172a521d1d510e115461c785509483010cad74a1f9f2e111c7c849fb80922e1240bc15924da205c34549ed962e131c58a49db9fb22766a078cc4846338846ec82311c89271e5498cf3021233a24dbca81021232ba4a4c94918bd26b648987cc91df0d6c47742ff85fe0c1c18482fd15ed0bfe17f8b0f06022bca299c5331a9d26ae0848a26934f14e42be859f114a49ec1a789bd1c061a144c58329199926860098ab5131e04b46588c0c931f4dd46cc498b952a380c5454983a5be33aa4b5d02304423c5a492c92513062a441bf8c3692b3455c4f69144927716ccb0f4925930631c2477c36126290dc61b88fb885670acc4778db10576370a477c2b1055e36b23c2c6bb139e1e12444c889197a0d5c632488986ba0d4463f47f7927608a46ba46778cee1faa246c889091919de33886650499197e05a847e856737c46e282b31b65171e2e3835d0d65190602f80288a4b045444895e2848f173c2fb8196802b091c27291f3002a508c121856f0ac2002c23e84111f8a2e6c14b85ed09d2149428c87270cbe0c5c3c14015802a139412385ed13f500561239423048e005427291f30ae6049c4fc401589ca091c8f9856f0a4a158428c80150f06190433b8e7b17364b9a33bc083052e091a00ac247081e13948f9817709d21584a1182970c6a02d400a462b89ca315431587fd12d51906a11824683b307644ff4527815a00a2289c51305120a3466e451396120a3c59542478a26091c0218527142e03b4721822d1b19149e28983eb0a4e3a4c005823718aa38c46c686411c85149e33b851319f9091e28c8523084e178421186770a26149c12389cb15b2262c8ed424782ee14642918427084617842b085130ae619dc0b1800b046e1fdc12384e909ba197c3188e0928aa24943ee8d4a8fef1bcc3168e088cef144c2918519009a04942138c990c8e192432fc7e11b2203846bc46418112197a289d4270092091c0bb85710ade13a429185190a26109c2118c990c8e178432081d9147608e433b9455015a170a289c2470a2605dc02484eb015a01ec014451382aa055c289424782ee13ac28c8959048e0124a248a3b0bc2594c477424792b2091c26c856f0a46158428c847f01da27a402184270c921fda4b9cc5512d7084c1088d848fef20ec3f087f692b305dc2b78561016a11fc005823b0d2615cc27485230a322e1c32091b4848f15bc29185610a3211dc23c842308422804123493b927635d24aacfd30426217e4aa8f4a8d031a04107885e92ab3c1c1568f3e9277088c6be493792de03c462c490b9d1a42ba484c4c71661240e1088c5488eb2d4423a968c91e302cc477c0af005123ae50c87951a4d23562d88a3a91972c7460384c9163506fe88881bf2109170e293852309d6170a454d51b1576030c52f489b94320cec10148058cd6179c35242039432201475b82028dd31ba485b47959082003c3ca47ed8bc611cc62146ff95b227a43804553871e154a374c757284e3cb22a9c1fd114652a42aa8553138d1ade04a82068d071c74b0045139366509c315449f8cfa1964341889b0d6d0ddeae085750fae1b1437f849f1fc21ba211fc42f095a0ddc062823f02d61fb42898c5a9123276427285452c42573c3a389a7057e475a438c57f238d02760bc809c90df06f4b164859802626da429c5291359213e05a8be285df0bbc47844e79a5e139a422c39316ed185e2d88616904f1cfc99f471b8b161c6a3f5d4d50499006e00d800a8fcb0cd45a147cb948e002a28dc7170a3512ae0bd84aa83ff1a440ff47af96fe093a3d6ca1500151e8e521800a8f432904005424ba87a092a3c7c17d0e22172a3a7c01311d5065e10a81968e6f06f46d7473180264bc2171c0b105c51c6eac9874e8dd31f2c4cf46a182f21a822a8c0c50d62154212acba504a91b761ce93ae8d5f16dc0bb85c50d4a3e02325c27b17b918ae62a8211042a3852310c1410259171e2e388d4814702bc051461585061cc45e845c7921656022e1c06f0051) (q (ReplayFast.packedGroup 6 0x45413983150e862b1c03d808101065ddc3d494730f4e21e4b1787890cf20bc43eb8c75003a56a493a42f1834e16043ee84ef0cfe0074633850f0b1a2bdc97a8c6885d7069c1a78c2d20ea30c47018945187630643eb801d25f213ba16bc1a7069e08643eb84ef0cfa290c3d342198b020d3c2638b93114a49eca36977728e6007463a41a799d22a4c0a981a719ee086465e82eb18720b5c194801d199655c463942eba7f2058467084c720ea332a16bd70105022c4210cccf719d207ae26694db22fa228a0d3c7d709de2a4c674801309a208cc00e8c73034e30e44e28ce123c246c20d3d3c506fe20248fd88511146531c1cb412b938e1f6c3f0834f02ae04ac0f581a7095208645468ce71866336c05e83010e663e344ec93291311086626684c7097628144ec972701762a220d3c2eb003a08645ca88a528da27640b681a684330bac3ce814b02b60d3c5468ce71866336c05e853d2c2616144ec88db11ba238c93d8cd1169e1ea20f5c14b02ae054c0ad87db0b321f84272960121d2209c51f87990af607ac10c801d05ae27642c382f926be0bc454642d78a9253442728a1b08b210e48fc85f5280a3a1210cc14b09ca16640ad815321d21e642bd842d2572534483091ed16ae086422c89d883d7052c27287db0b32056c0a990e90f3215ec95c95b1104e1f8400981eb20c2268483a940b1016276c21e802883d7054c0ad90e92c021f6c3f0800b003a07ac3dd839527c907ae00989db0876263a095c15b02a6055c0a5832b20c2002c3ed85990fc20574095872309ca534487485492572445c3cc857b1b7a19d43e28b530e06100422c934e8257056c0ab814b0656418400587db0e9616643f0815d0662093c09587030f7e1b14a8a89950d66369a095d6010666054c254812b03d630bc188812f145a0de40e981c520d107ae25481151fd60b5c098812f105210249698ba328d607ac51642d7822a0d3c6e682d7026a07c429b8a2d1a3a44b4b818ce6866358040ab814b0656418400587db0fc205741988703070a04ae8308a1b09ae04ac3d14385846e055c3d886b3019e3ecc7d68f891bea3be2198c6f50d8a1acc0678fa901ca3be2195c7db0fc20074b8788450dda0cbc3d6896a85f331c45488857186d0bc62c0834f0a82167445288a724f6225ca39927718310bae17582bf19b50bae1758c6d19ce30cc4a282f1262d0bae64b93ef18e23d1460c42bf99be31ac2788c3083d70c440f542bd9d72071c7404295aa0607b2145c843057909ce18a82f8846b2b0417b8cde831f0d3c93041618caa1554408401f803a002c150829f0b82007c105861282bb055c0a582350ed6058439182730fb61f842cc858b2ca2063c2968de1001600740ae857b2b620a2ca68858b00261aec4fa8051276a191c442811313810a2e0498b9684e708d40b0876b0fb649343f086f127ca16644ea8a3f0e46378400e94d1024246a41888394846b08d4139815d0ef21f8437e828b02a60a52145c1610d76090c1458ee0852b2c640ab812f0517039c72e4273846a1de43f086fd014a04bc0728ee0846b054c0b0815d0a8630ba0c7c1530bba17842d8816102ba30bc3bc87e10dfa18e431d81570016093c00e820b18fa08d4198416182ae05740b08b1700562d2c42f8955045a172437b883a82c30574009816110c2176c37b8b59170616646e490612d1a493444781410b1a266a0b0c15d0f5e0584445876b0bba378429687232ca20e142c5820482c3063c139828b075a1de40b0814f20c21f6c3ce829484e71de425a418f82c2053c0ae82731baa1dac2ee8de10a5a282a0aec15d09c6063c15f832f06561f8437e86f10dee025cae4801105d62e9215fd061031f138c3f086f1003a0574009818f125227341b38647057e2e1cb0086fd02ae132c35d923b1dc2168c09587a3152e1e5c6ac8ac91ff24bf20c7c2bf02ba138c3f086fd02ae132c35d818f2bde001a265c14b02b6054c0ab86fd001600745c3824f1c521ef45f184cb1de1184e0ab824e857f138c3f086f102ba004c15f8319125200743b242bf85f62e1cb0084e30fc21bc437e801d02ba004c30982d5139a15943c485750f321e6c62b82bf025e055c1a78ee102562a5c6ac86a31f0e2b223dec013134a1ef43cc87c112520a847139130934b3fac2cc93448ecb0e544e644e382ba16643eb89a5003a002c0a98feb0ef21ddc5c387650d76138a3b2cac71de604d2271c77902a6056c94681570eee538408f876509c613845c04b7d96fa0a5a4d2c15d0fae08ca0aec861170e0574197801d0fb61f7431b864501de52da0aec9a510c22e1c5bf922f02ba1ebc3ed86bb158d2dfe12c839b134a21843ed928d0fba1b5c378864302ae1ebc91d90d522de45dc85e80091ec126963ed876b0296146c7f58b7f1349132e15c84ca97c73c6c06c8f7c9763170400f820a934b19d44d24ba582ae1eba5cdd20904152e1e388924c8127024c5c34b978416093a5c3d1f1049d0cfe19f85349703130c7144b7f8736096471649cd8faa2734a944b7d8c9248ea5bbc0e11d61150e121885f0d7603842a1465f8b1a197a018c6e300ae00c41fa94031a2d26d69f489b516eb08b411491630056467a56fc0e11dd526d67ba822b1eb600ac7bb47a3950e2a1454586cb151908663ce859916861eac58c94eb136a1dbc39184e50b16) (ReplayFast.packedGroup 6 0x2b1c98496cf075908060958083040214ac2cb875309be12cc71e420182560804150875304650a860a9831702ae1cf409582010fca38dc009807f10f2020c57a906105424e4c4b5858e854325ecaf142018a9e04ac00e82010d761e14956873f07320eb2100c083062e054c09582a1040214ac2cb875309be12cca7342a1862e054c09587111a85080600581531c6e004c03f887902562bd418b854f0542577401480ad049e08042e5863f0e3a4ab49ef42a1803a002c0a98e37002601fc43c808302562bd42a782a1054a055c0ad8743255a4d2c127923f16e218fc33992e2875f463c371918a875b0c5c0a980358256153c9e782d3025600d21cbc73f15e21e640bb895b11a617ac1e54391824e53f21c6c38d1da245ac1fa9170871b0e3476783f722d90e361f883ae871305ec357438583c22d6a1c1c09500b50dfeab984f500b50bc604a8a490dea0bc43ee43798dfa137a1bac2111d410cae37286e322990c9e8ab86df22bd0c361db822b04224342185c58d27050be637b86ed2d561a52053c0a72a2612f460342eb85d659ca178c79d14390bae113830a85af13d4ab989068517082c3699446846b28c417b8b0c84333fac55a41af852e5a8cb178507001a437a0d3c3d5035d063e32e873682ff3f64662415d88de329a0a1c541255e499c45188a7115e155c441889710ca1d64a5683a6825704ac0a187db0fc2057414182f715920c24565801d14f60c9c534818f1a4a069c55e817f1ab5069e559874b159216642729601020a53442a49075147e47e454e9707181e28ba0c7c2f715922b2c1848aa92dfe05fe47a88651fe2295a0aec12b031e05740a187db0fc2069c00e81412e1e2114376829312d605fc30a834f06124abc14588a4834f0bdc0d3944b04f629320d3c58105ee0d3c53f8d1d255214e429f88f3046a2a84958907517262ab20c7c15d0b02050c17b8d81034e29ac4928a7f031e4bec95441a78a82260451e8a6082bb0bdcaf5414385ee29640ae87d7034e054c276854f05ee0b5c0ab83150e862b1ca0b815b028657ac17b904324f1050e17b8013069e2b3456b8289043214e44de8a371a3a19e43aa807f1506253c0a1802885af0bdc1a782d7159a2b5c29c8d1d1b022a0a16bc4ed05ee0d3c16b830d0c1d0b5e56584a714d908665668aa50d962ac20d3c7d702ba054c6c082f7034e2b2c566830d14d25c0410c41a785ee0d3c29c91b111464a5414481a71a3a410c54141a795ae28d4b80962682bb0bdc52c854f05ee1f5c0ae8ac315962b5c2729601020a162ca6883b10ebe0ecc0d38a6d022a2b1c083807102960b5c1838a352e0222145519371099a14fc453887507f60f5c1ec86b925c62ae216bc07105ee2b2c16b932d082a104455c84bb1bfd0b5e1d982f715960d3c4428aa326e2133429f88a7115e21d443283fb05060e9c1ec801d14360dbc64a41a785ee2b2c1a782fd06ea063c94f8863155e4ac483a9371154505763eb8d8102ba096456381a716ba0e0a10cc289145d069e17b834f159a2a0c68e853f05122a940418a3682bb0bdc5bd839902ba58041d88c8d034e55241c48a82834f0bdc1a78a69250e16e20aec2f7069e2b149028a66825704ac0ae81a70fae56720d3c15d19d61f7454681a702b6055c10c961511d908661a78a8d0f161ea43d38e030aaa161c33c8cdb181a5d7483a8cd1196e122c5e6415d834e16040ae82190fae13bc96085a1114a49ec314834f05ae4be43d394732c02007433e8c6718d64f1c52f42d784321f5c0d3815d09de0b5c39f8581069e49ec97c87a90f4e51cc00e87890cfa319c05a814b05e10b5e2c0834f150a166c452927b25f251cc17c421982ba069c2c0834f0fba0b5c1758219150a2a5426693b9291508662c08013069e08641958c3b197e3334087885711c231d43108cd886571e2c1958ca30a7e30aa175d29306f23084452927b0c52228c1a7821919465ddcb5e974919c6333400e814119b22de42c683b312710b5e0ae81a70a9e0d3c56382eb25260de416b8ca30f165af40b68ccc86f30d3c542898b099a4754a4542eb820a162c77e8329150a2a5429f93f282bb069c2a7801302ba0d3c175837f14c6045413983150e862b1c04080832c5e0de43ee8385020a162ca689075112210fc59d8a871fb20f221bcc081034e16643eb89bf09a20de454581050b1641d421f437f85d6069c2a7815d06fe1f742c0834f152a0e14a68907507662a1c91c84c711da23cc94a887f263a4e3417c43859516262c47992b111264fbc5bc84bb0766475c544437f8fae0dfc119801c86ff0bac3eb81a7137e13441bc837f2c662a1c538834f0f22290c30e437fa0ea2a2a1bccc9727de229493d92f905f3007453842eb834e160417582f906f21f5c27784d1254a2e54452927b069e57b45e34379869e08641958ccc86632f94263816085f3069c942907505f21f5c1988c7527f231aa198c34f003a0cac4d38ce28657160491c838d13e10be60d392850b0213bc95284d1172a229493d92f9003a2eca175c2d705d623cc95891b105f230b483a8c3085f3069c2c088f3256216840ae8157022a09cc18a8ac70102020cb1782f909a213ba17cc7430b0223cc958859f0a1623b48fd87d705f209644f8839102cd0be600e95a924ea1a04194801a85d70b5c0d38581002605741a782eb02ae))) (q (ReplayFast.packedGroup 6 0x95c109800b011202940f0800903621aec0958093232e035c2fb8fb1033a07e46df85a7233a03d422080bd0892125c26d83eb0c4622e444f81a51072053a0cec82d24622084418814f83320bf414840f58bee03d414884af106a0c0445a821e81eb0c2417e819d043d02f600586bb02561104a7987091b4a463a049c0d104ae084c05281e10012075c0d886bb0256024c7eb882d105e48c4410830f10620a4417e81990b4a02f481540d18426002c04480a503c200240eb86bb008604ac84990970dc6173c32e8093017a1a244619231123636fc7c1909900165514974815b010611f444240bd8cba0884220844b247a53cc1f5918b0e6e4242049c6bb044204ac0d881d70126460c84685cf1fae095c4169231116a20c410f83090521024e110865d0baa195a01bc0432c5e024c01b849c812704ac8c44009805604ac85582130016093c89a80430d7644bc37180930fce0a5c2d7911f0012095caa0907a812744d42e786e30cba06c40eb907b0bee1cdc0cb83eb088248f4aef405d825626d2015c02b003a034405e809305ee017407a8a7d0036512c56740f5851e024a068c09305ee0174603827d14ad02f604982f700ba2b4404982f704fa2972049c01b138e08cc10c801b017a053c049802b001608f4095834f0b0203446388c190a8203d43d488f32562166ca4f859d18ca319c25495c681eb1e249a096bc81a308cc10c858b09ca006c05e814f00ba00ac005823d02560d3c11a8c37046e034407a8cc9257e412472385370a7e32ecb0094d1178604542008ca481eb00ac00580f50cea197a07ac02b047a002c11b87910b020d3c1e08cbb24fa522a068d18f01ea1b8c95f918b08f617fc06842378952131425c8cc92596335211ad44b017908ce10c801b017a0174015800b047a33b42228cef18de1504b9c858111e64ac42ce84a9259611ec1e08bb68433006c05e805d0056002c11e812b0e46467c10c8ced19de512c63742198db64684a8a8590817b00ac0a78c3318da024c11e81f302560d3c00d8ce7151a02f41c38c0d19d616343a596470f9e54543cc8bc30e4616420a7c14f19d231b400d8ce7108e2a320a7c2c3029e00ac11b801b065a0afc670414f8586024c0158237025613b400d872322f608cc4929485090e03e42da4093803600ac11b80930e46053c0a9812b046a2d820a7c0930e4600ac11b812b06fa054c2da829f1762277a049c39b02a6024a04fccd723321b6c8cb4093803613942c5812b0cea3bfc4bc879921d1017602e802b0016027c27285990b1608dc00d821901261e640a98b0280bb017409e814f066d0176095839b0036027c02e82590cea2834b25917a843300ac11b823d002604ac3698a0f0b260e544cf409f80361c8c1d6815b0432027c5cd4219825600ac72582770cea0864411857b0f3222b21d6c12b005608dc00d87231aa50cde015823702560e6c12c917b23c64172197c7730e462754472831929a2045420191a684ef04ac72640ef801e03ba015c32f07aa00ac3358edf0f422d5419b858d04ed00ae197802b07590f560ab812b065e00ac3fc432f865e41821e5c0130256198c2a38a46876f1634475432f865e04ac11b879516ea04ac0ab8f76865f04ac1978d5286fb04ac1be8b61065e48ba196c58b0256041495c832c85430c444fa423585aa16d2100c51f16cd06b604a81490156551cb7941898bc600d2077c7b3040d00d6335869e803f25bc0958b608037006c09580352696045418a92ad0e86007c100854f158e534420b804509ee58446db4035803e080400d8c8d003a20cc008962f0541006e00f801b0bd60804077801d0069052e2b2870f214d00d600f8201003600d43b98763062a153cb17800d0bd603bc00587612d460a5c095861729a2141c5af85bb0e1e06b4090814b02b608d40c487010e12516459986d483130624007800d00160a5c09583b71a7a4bd41e4c0cb1a950ede0958a4108f6130c36c4235825628bc51684a909a21c2411a401b8036007401a8127062a04ac196c39505a6417200dc035024e00d4100832d003e0eb400d858d16aa178c83081410ee61d8c18a854f00260484097925112da22dc4598a2f01760a0c51343ad8256055c9f4432d825637da01ac0350a9e04ac00f8201076e06242f5811701de1d8408a801d23760e6466140358a9e04ac01a801f01d6177400989430e7e4a6c35092250a9e03ac009812b003e17744a389430dd6055c281801f0402062c3d7832d126500d61d6854f025614cc56394fd079200d40a98904806b080456c9079003a0e6401a43c9875a007c095854f0a6653f42ee8ac70402004c4a383b715b2140a1dbc12b0763054c6a143ad803e08043b0854f0256054c08f89050b321cfca7e85dd16be473c1f9808112a10cd67ba86e31ee10a968c386e32305007e0958201003e00741d68189054a27a419a8b1709fe1bfc1ff8708875b054c1d6801f003a0a86095832f02ae380200fc12b259e4184150801f02a60a841d6c12b0b690a962a7812b259a1dfc35d8532854304ac967854f00260a843be85e1147208ca150c12b259e1cfc119d1bb073204ac8bd42018a9e04ac18b815304021dfc982813503ca2d82100c15302562bd418b854f0026080498485330a421d4c119801d0542244497042a1862e054c100812b0a9e14cc3a98233003a) (q (ReplayFast.packedGroup 6 0x3ec76380e11eaa012406d8f972c621a32085c00916521b1c12840fb801200f40bb80fb04a2042c90d80928217002407d90b3007a010c0208f970116042c84281d72c2231241f5841122ae45142e89523117248c45a28dbe821700247cb90b30cc2010401e85f9107a2c148b040fb801200f407d82391eaa279c06b8f9681f700248b08d970079010600481b1007a0104024962f22c1010600480411f2e035c7aa4041801206c402081f91d8d010600481b1007a017c02180850216455c20e8009007a06c4020810b22ae085c859825d0d5203ea085c00903a2088207dc1b11a2a4c943814041807a00240d8804300be02142a68e151c2e0944085811127ae42140de86bb22ad00f6004904f007a010407d81c51d8e017c12a80090362385470b861f22ae06dc0e581df21090886097911082bf02ac1a0825e81f70024110908504aa093401e8e151c2e5a24b3e8ec702be03ea110c009007a2ca412a40fb80120954020904f1a42207407d421f88ce012c5c240418012087c763812f001200f410f8ec72222002402f904f12be0ae40098ff5008203c408580930439087e004820381ce453a01ec0091f2e00f406d8ec681f7002499b816f22ae4ccc8a2403d801200dc82780fb007a0154030908503660b1440f88150462002401f821e807b002407d803d006e3e5c10191570be6002455d803f10f2413c0e3824d012a00a448b8ff52bba00e4110934900561fb4b2742218012385470b8813034a2fdc84282b903bf0b4488840fb801203ec7cb403d80123e5c01e80fb81be453a01ec009006e00fc827803d036203ec0ef91570ba6088405a8b3b228a05bc40d889f174e548a110c009043d03ee004803d036200dc01f824d012a3e5c827908500b20b1440f881501f600240b7914508ce1044270403d801200dc01f8f97209e00f4842805903660b1440f8815044208c60b79145082251f2110c009006e087e126809501f70dfcb27403d801200dc01f904f01f658448ab83eb0822174c0e39523228a22ec01e8815165a468a10dc31b23c508661f596f6842f27fc11c420380121bf48b141f9801206ec0e990851c4e455a0fbc00906ba454a0d1c009034652ea0d7c0092995056e004815b13c2092c3358a1529961bec2f186a50fee55842c68a190066282c185870f09f64e4a0d1c22304523c5a0adc00902b62784a0c968d142a55d44d984630cce05320cec00909d226cc0bd866b0b95056e004815b13c250fa0adc00913c2178c37d94192aea26cc0d786a5033a11cc2dd85bf03ee1d7c3b681a3118a056a0fbc00913c25064aba89b3035e06742dd9486834716fc2dd82f9034601b20d7c6670cd205320cec00913c250644d995750bc61a94231814d0e1e057600985ca82b704049c9415780122d0c3d5415395ce27b42668b1a829f00245f8413b801252445a3915a8257044c5b7813481eb00243ab40d180120bb2018c009006e00c404a89d1143208c405580092afd017604a88d6806f002412a40338ace15cc0a082028063002410b402b80120baa00ec009049a025416b401b9d7a03847a5400b99f20af2004c153001204ac07a800b00622b7c018805d003603d401b8243003a0a5c015401d84860074015c0e100160024015812b1d4639f474a8ed904ae00cc981401d83c6060c00e85eb001200ac09580e11d4639f474a8ee70cba095c01985cf0dc64c0c39b8441031900c602e80f5006e090c005801b001200ac0958e5f1e6e3dd4793865d037603440f183351ee2173c2fb80310e6e065c4268f6681a303d401b82430256002472f805d1e4e06ec0058f751b2a006c00e8297065e3d9c0188f7080bb006c07a8037003a07540d7401d8486053a00dc157003604ac6a18b610e22034200dc13b0256017409d801d029e178400d9258829f0024095814e803b0024095801d029f4eb4776401d803a04ac0a795f32c8620dc646414f8256017628b80e1001204ac02e8e7c827700240958157090900de0ab803681eb0074830408987d649a200ec15300390176004812b1d7e0ab4759401d803a0504015812b0036017439184e50b1653445e18b5725721c3c6fb84f902ba0ee202ec01d005604ac86b815704263dda004c157025e0024015812b1b1e364c79b8f4d0112010c35d805d1ee2002c7ba833501ea3c9c0eb962f1eed03d62e7865d03a2095c2fb819d1aaa065caa881f7061e10c409d86870b0e2262044c009025e04ac7a68d9500563c7415c82ab1eee3c247a080f123c602241dc801c81131f2c2f180890435024e01f80910c8100de015812b1c0200da004c12f001204ac1d880930e22054c068c15b003602f68748722812704bc004812b100d0226a4483cb12e900de005824e80130024021962f0d7602f401b86e30256466a01bc093017a1974044804300121f9c2e68297014a017401b40bd814a010c02e80092c5e002c095919e812700ac0958043001258bc86b4009814a00ac09581e10012024c0a98fd5055a435c850871101a202f407290cc81a31c440a98506817b53cc208923b0036140202ec0ed00b9024e35d812b0426002c06880930dae027c05e86e30dce463c00580a503c2002409580d71f62054c24b900f28fe0ab48cf95f3220902f636b82130016022409591971fae1b94918918b01ae3ebc24b84df10ce1044152409381a2) (ReplayFast.packedGroup 6 0x33cb3e848307ca4fb402a80411c323b24073810b011503ee3ce84428143002458a82550066093400c803d2d0a1b1c00480fb210e196480a90890b321ec436b80a11d1e099c0fa907d08821f040048ddd01ce4204085c491015503ee00486c52a0e35248448e8f0dea039c84040418cb20102050c009012e1b5c8449087202a3a3c32c850503ea204c44e85a90d6a09bc25886fd2101025e00482c8811700248a886590115023632c85f90d12233c35a40018d6a000412488d080cb00248b38f9d2112016602c82708033002401b85990032093401980650cee1e741b480b50282028450680fb011a1c2c1e7863b012e1bd405580830a4648aa04bc009012d03ee004879d0b321f1404b408d801200dc12680650cee006401980b501421e742cc808d012f3884055408d8012019433b879d1afe006401b8033157609342cc80b50142050450686f1011a1c8c2f7408d8b32050436086bd02b224c2032c009006e0064126808d029a1c0c0328033012a2aec0d887b10dae00f41b480b50142136c1f5809701f61044085816f9ef2036c741410b8012042c7ca80db1d89042e00485d70cb217cc0cf88b91176227440a86b529f6307a07dc00907d62aec01e85ef001219643d8810b04d203ec82685f31aee067a0a6cd490529042e0048f9a81f7002407d816f229103ee00482690cb216643d888131036227444f86b5033e17c470889110155025e00481b122b2414404b8d4900fa10447cc8029228e24dc0b781db1026421c0d28dec812f00240f68ec9013a036c7cc408d8012019401b8033003206c401e8647011a459400480370c8e00cc05a94a7003209340508abb125206c42cc86d7007a025c07d8e0b015503ee004844710d5025e004865920a600242eb8689118e480c48e816f1ac6382c0a6408d80120de499984db20aa459c8a5844103b9019603287d72b4901960048019049a00dc01980b5014202542cc806504161e740a0865080cb1664339945d09ca02aa019c009049a02542cc802b13ba286459b820713a200cc2d885c1141a239c38f40198012019430c92ff0d8a00dc55d824d012a023407d87e30f3a042c04b8ea90a3e14bc3a48745094a5a2c68f85cb0dfa158c1a381ed234a525400680192d9220cc4a6410b801200dc032808d049a2aec30c92ff0d8a042c29787490e8a1f0c68f85cb0c7652e2085c09501f61b142cc897102161294b4586fd0ade49440f8410b8d8a025407d897106721f8c2cc851d0a62148c1f2833f03da1bf425f82e281f71b1410586750ce6347c251852f07ca1f3414586fd03da07c416e9690811b002412680950c321b142cc803f16c6023410586750ce6347c29180aa811b00241268abb025e0232063c9172bb9023600481ff0f3a1f8c36288e71722244c2ae87d5067209141b887210b763f7c37e80fd2049019600480370122019455d824d011a5a143f186c710d207b40ff85990c5e18ec48985cb09d259f41f29250811b0024126803701221b1422186752d122ca4a5f81ed0dfa25e43e8408b80123b0c8a88bfd21010196004803700ca278c126406581221b143ce95ef2c9e0504396404184c617ea01ec00900823e5c06b8f55021602d400480411f2e035c7aa8065021608e4859808b04b603ec06d8ec7007a457c046915722c61bd470a8e1709ba1384a79848309260fac8a285d1036a421402c8fa7104a2004063812f037e17dc13591fd11720a3c312875126be27620dac60b14de5814414410b801200f48af80fb22c61bd413a828326f1019600480411f2e035c7aa80db1d8e00fc8b180fb007a457c70a8e17049a0254032964f0b1a05241784065801200f48af80411f2e035c7aa80fb22c61bd470a80650292056433687dc80cb00240208f9701ae02d47aa4041801200f48af80fb22c61bd424b945509be11041f5810b209e093412a80410ee24e644fb8467036a0192085c00901f600f48af810b273227dc763823907f1042e004803d22be03ec8b186f528aa125c12880b5050e0a0c6038cd3032a2a3a07dc009229e03947aa80df1f2e039cb448ec6816f1efc3ee406592464512020c0090c1627ccb33821c807b00240208065229e00f435480e705063b1c50087030eb501060048065229e01040728f548083002401e8239216609743308065229e1b8402086a9016e3b1c07d91570e0617cc08581e103ae444484283d11aaa20c445c88a11bd646f418484b70c4d042e05a88ca81f71aec01e40b78012080c032c00901f63b1c06d8f9700ca042c8424065801203ec76380e11eaa036c7cb803d04c601944fd821f088252444ac4065801203ec7638d21103e490c0e5803d01c23d5435482392166259c18d81df00ca0efc36b832703c64acc0a880b512b9019600480fb1d8e036c7cb81df1a42207c921803d01c23d5411c90b312ce0c6c330826303960104147826d016e1ec42418399012201941888151016a476c26d41df801203ec7638d21103e490c01e80e11eaa08e48598967008244ec0ef828f06de09b20efc00901f63b1c690913b22c6064c354803d01c23d5411c881f248642cc4b3831b0396098c06d8f97012201241df86d7064e078c88882c717420bbcb0296990fbd072e00480fb1d8e072c842826301b63e5c0708f55008200f4570941f051e42cc33080b70906033a0e5c009007a))))) (q (q (q (ReplayFast.packedGroup 6 0x2427944af8012193a1acc00906b1129e0048bf2894700245d5449d8012598a24dc0090e8106a600481a8877700241dd449180122dca0dcc0090371122e0048de28597002416543fd80120ff2243c0091d49121600489a284df00241374173801205ca23ec0090d85118e0048f2c88b300245a6444b801247a2224c00912fd0c8e004832284a300241284447801245e2181c00906051116004866e845f0024117444380124a4221ec0091a7510ee004970a88730024b4b4431801256ca20ec0092d4d0dc6004837082eb00240ba441b8012252a20ac0092ac10ffe004957287f700243f543f980125052125c00904950fce004895287db002448743e7801221721edc0091e410f66004901487ab00246e343cb8012377a1dfc0091b090ee60048ddc876300247a943ad8012384a1cbc00921050e4e004904c870f00247ac437d8012454a1bcc0091c390dd60048e1a86d300247a7434f80123e421a5c00922150d26004914a868f00247604343801242b219fc00922850cde004907e866b0024705432f80123e4a196c009228d0c9e00491508603002476442f780124562178c0091ead0bbe004908685db00246e242eb80124142172c009203d0b760048e8285af002481c424d80120932168c0091bd10b2600490e6858f002470742c58012383215fc00922710af60048e24856f00247f242ad801239d2152c0091fe50a560048d6c84ef00246fc4271801237ea136c0091add058e004816284d700241a4426980124532133c0091d890996004910e84c30024765425f8012444a12dc009210109660048f5084af002472b42558012412a127c0091d8509260048e8e848700247e4423d8012443211bc0091b3908d60048f94846700247bc423180120d2a110c0090685087e00490b4843b00248574217801241c2105c0092161080e0048e9883ff002475a41f9801244220fac0091eb50796004915483c300248ae41df801244520eec0091d99076e004916883a700247ce41cb801244fa0dfc0090dd106f60048cab1076199c3348d8712e615ea0ddc22b06e906d6004822d1ea506ce004837102b631620cdce9d2191064e21c969e82df0024125846d04990536004814d208e3fba0a6c14d1f7a0ac4817414d8576514a085c00905ba0b941b8406b87ce14d4035861081430024050903b056e412a050c00905763eea04ec00927e227e2045c5f7240620840cd934880cb0024a374059806601641f882111d45016610890c680670844866401980021b1403286f500320b3c00480591bc5006600480650dea00f40198019042a02740a74019801200cc03286f50de2006436080010dae064c004808b1f0a027606f90ae8117002412880490362022c840809d01b63dfa04ec0df0365022e004814d001200f432e85cf0bee1cdc0cb883d07d611047c98a11143d00ce004800104a2012403286f50de200640d886c50dae00f404e803301163a3c0b78e990b9e17dc10a865d0e6e065c1f5883f1219022e004825100ca000400c87bf0dea00f4045821501ce42ba045c6c50d7a05dc2cc81852bce13a40504065801200643628001007a019485c808b019e3e72045c0091236036c4168ecd1042075c0f2965480cb002436282cf019e575c7ad401980121b1435e80010b3200643eb8e2101163e7408587c9072d0066362801900ca541c0198009036a074c1f641b5801205bc0dd90890de2420a0b7c0091d9a1bc4762406580321b0400080650de21bd40b741939e1605ca0b7c19302dd06ce0048f7f1e1639a20c9c009037a05cc0c98f0b1efd064e00480df02e604bc9a6416f801205367ca80df2299019600480190d8200047ce806522ba1bcc24d40658012074c0de8ecd1e16422200cc0090d8a00640458f9d029a0194574414d8012098412d908921724c8c59e952c821700241ed80d71eb6028605a868a80331b143608001007a1bc437a80cf00310166004841b0067002402f8d4926c2094200cc0091bc605cca0f8f0b0cde2b845728ae909763e4c840914d215e0a0c98740018012000401d80190de20b2c0c94019801200f43d880190142000402c803b04aa00cc36b810b0bae05347cc8e690cb20714a7d8813113a05bc35a81730be61bf47ca416f84f62c3c4d58b0a829b0024000814d01b63b220a6c0090032028400080590076053416582690365053600486fd02e5042e004816e8077002401d405980121f5c01d400180320004030952d0215000600480590002028484490151efe071c84186fd01be420202cc0090002006402c90892a1a480445e87ea80b3002400080a100321f5c0c9810b00b23dfa085c0092a1a4804b8787ea80b300240d9826904ca421c89e950d24020e4c3f540018012028400c87b10dae00f40858255006601643eb8193029a000413081b395d22bb40848a20800300247cc86590bf201041318000832700243eb82550066028400c85990d7a1b143df80b5165e01946cd868a80cb22340848a21018628aa02cc0090326028400c87b10dae00f47ce806500b209843628ae915ca0654510414d80123de402c9050821703ec08586fd014200240d98f7901be412a085c0092c1903ee00481bd03664132050c00900aa006458a9685012e389c165405580aa022e36280ce80ab002412680fb0142064c58a82550b321ec436b803d2d0a) (q (ReplayFast.packedGroup 6 0x1ff42f2926d005214c41ef80f70835073e0ac814908da1beca6281cf0ffa1034ada41cf88da1bec1a540d3810e4c840698ff70011057e0af83390599071648987da812f26a404b82cb2ab61de40e281cf03860b720e2c1ff038a0b5a0dcc1b9028607441cb40fb81f60d241cb434b9a821f82132c0d306dd050e1a5823d07de0992069c0d302850cb6180832d07ea0bda19bc249066e0fd41cb4009884a0024043455187ea021a293c3ff049a13d4505451b8a9e4acc29a450ba456021a279c0372cb6092a03ec07d010d12ce1ae803a891b41d4043447187ba021a230c02b0d31116e8608086882b02d4937429d9b4a36ec66242058d321f620d9c23104d60a741ce40f78f1e03da032c08500be116a015c02b0ace15cc2b6857900ca11cc3479423040a092a032c06502b7508c01b4065829200aea11802b08c210542798065059a2302032c06502b61184015841509e61f5c28d831703650196230942300c91186a11802b006d056e01589d702b6119401b415b93ae00ac0ad8415882a00dc281846e8683152c97b415b80561fbc4eb824b11820d0416681af0672049c0ad43a58dee0192015d42308e600ac2f4846108ce11c427d83a488e311cc01584610bd21c3c393446188e6118427a801589ca005491d446188e61184238857b28460ffa1d2c2bb16be004c39082bb0ad61634068824d13360d0419c8f3486df109404343538fc2118c4da883b035d0a163af876712d217b4285427d8106021a11fc3b5010d03162a8855b018a154444093eb0aae2034288848c832310d49e5808682eb093c768831d0321050e25f86fb001104b60f88125003d021e0ba823f025a050c0438019096629cc550854115460d4c68e423f847e05d62bb8174847f12cc09680190212149a0a1c577028605d65ed827b010d050e0968087096605040a1801915422f740b6817519fe344411f91b104fa228c3f191fb26ba30fa096c087025a09ec5f0412d850a04b41b742858b1e12cc096808705fa0e9417d837b250e1ec41428c7f10aa0a4ca998c408b1f021c259812d111240a22bbc28f010d04b6096808686df021c539836f09664c6c9438aa2850b021c14285278c96021a21ec98d16c9021e043843d0032281221eccb904fe2f12043ccbf150a12cc65e8bc5010e2502096c4b3025a410c21e8576825b05043d884b30a4e162c08294d102ea058c23380b502da2464551812d06be1f746a281e48a4f2a6c1bd8d1316ba12ca142c2850966149c5514285850a12ca2bbc4b31546346c5ef87b9114621c42bb443d802612cc21e8aa317be43942bbc16d1a0110f61ae878b11be4a24096c141153610f4096817482871d442bb84b31546050c283973d14c915de08484b28a4f154c5ef4507917a1f8c3f044b3896632da273c0b10a4d12ce13d8bd8887b10f454e44898fba00ea21ec43d051e2a7a21ec143154209f400c8aa5091229420a1c27d09662a6c54e843d154a4abc51e88a514ca49ec6ad8a732e1e2944354835d0612050a259c27d153a162c2c081050a923184452927b25520a0c539884f0eb910f681a87b1010d10c63f0803a84fb341454c843118ee342c084827d1a1110c621e8d0d08620424684443d9a1605b4659814102ea410c681427d8b0232cc9ea827d1a1910c6659827d8032341c13e8bd687cf186c26797368723148c42940d38dee1be40694377868e113412b434981f6071c1ec415b82b60ce6117876f06e10b363ce87db0a650aee38b870f045d0a9e0a082a6841300dc104824c856712cc1b841f58f1e0f9a013c02720dd062e2c68162829703840fa40eba3c610f2069c34903ba0fc40f2406b90f23462013c2bb202100662ca80eb0a9e1f5c39f80130032196c3be893f0d8a18dc3758027128d006627380eb0026153c3eb873f0b321dcc00c88e72b1a17643808707191a15942bc879929be4e4c03594d1020a10c4653812105c610e200cc0eb0ee61f5c39f83910d7a1b0400c80eb0ee6153c3eb873f01a6537c3c7843c81a71b1435e859900261c242838037049a4e6c0a0809513ba11f419c95dd09b602c415982cd156e00a200cc0eb0ee6139c009854f0fae1cfc2cc95b9052e5a8c0c585eb02961e14006800f2b26256c5af93d12b824d1c069925106ce27ac3048a13084a12a437780190b8e39942a183bd0aee2c2c5138c3d161103ae009854f0fae1cfc075878111a624f46b086eb0e220ddc2c790d92c5e1e1499e80068b1f0dc422cc151006d009e3988339049a009c22c458582820f9a2bbc35d16422cc45778b27047e28d20bfc17f098e4b722aac35d2035150e579827b15b9062608986a681df03bc1258189006d03be4f094230a8603bc2c488ea81df2784a11854301de285a2a1c25116b21e349c9453d8b3217643e6926d122514de2bb816280d71cfc2cc806b133909168f287ae82b7056c122453380ca00c2295c095040f235410340098012388a290c0091c710cae004832a86ff00241bf438980120e22186c0090619147e00489728a2f002455d42b380120aca285c009126d141e00486768a0700243fb44f5801213d2280c009121513fe004862a89f300246c3434d80120d3227bc0090db913ce004943c89e300244fc44e3801226ca265c00919c9130e0048e6e897f002498f44b980124f9a25bc0090b79009e00480268967) (ReplayFast.packedGroup 6 0x6d4a8184d700b901de0a58054808303a401e805501ca1bf402081c10369015e02b968c80e703841df405780aa015c072405d810e48f41fa80e106d1015e37d814a80ab039412b8143044a084c01e82dd0406201441d800588ca1be437d8004805b0a1c13a8283179e0024016829504da077437d803d069a085402482030706280a016c2810012036c01d80010df600f4113821500aa00b44fd86c7049900b626a84d92a0600b40434055869e08d40a7823307ea0554017c4d9010d007e0ee853301b627ec0e9400589b212fc0434003851e4dca000c041003e1bec001824d02a2052400084f108ba0ffc06884f502be02aa000c01f0006010437d8159049a025400083ff09ea235a000c01f0dea1bec0018041000200f436b80050492099c16e83010bee1964131808b0ed2234420f4005807a00141cb82f70726348440e8504800b001417783d904de037a002c03d0bee001406f826305d5001602b80f7005e0baa001c01f0dea0104001846709b2021c196833708d61bec36b800500aa0a54136820300ba08e202ac263007a196403985fb0f6200b411c813b01a658aa016c20b07ea0d0a002c041003e119c26c8087066e1bd4196826304de110437d803d0dae07cc0cb805501ee175419f40038082007c37d803d0dea1b5c0aa808d07d603ec00182ef072e085c0cf821504ba054445c88bf048648c43fa9551000a00b2001c0770cba000a03bc20b043e098c07b400380ae085404882f7067a0f4400187f300ed024610a809081f7092413382030b9e08540c7408d810e48f426d8337065a120c32c826f17fa080c1319235114208546aa4041803e1bec01e86f50dae00dc07d80e90082023207bc6590b9e015c7d180f70bf5010602b80e107620bc42e7826300823e8c07bc7b101a502361fe86d704ce023402880f70922135c06740f789aa033a046c3010cb217dc2e7826302e20d1c1bb80f70752023446188c7061e16b40d288b510721e4c0cc882b25160a4207dc01f0df600f437a80fb010e042c0a1c22d04ad042e37d803d036a0fd4070815b06d103ee01e81b50b9e1b5c1f5815b01d217dc31188b91176069445880f704ea1ed207bc34704ae373c18040e9849203841ed40918b9e1cda00fc00902e603940258091003e05dc074923d23e652342a28d0f270d03a600480e5284e00f436b8441005608e402a80e704b609a4123821c80ab092413382470405007e0b980e501221b5c0f6801f0e06093402a80e913de02d2074c1ed01ca007c126867102e600240258b8501d2093c0a98b3f0fb503a6073825b04d209542fb80de81cb039407380e104b1039612780e504ad037e46480d38ea21f6a04bc89b089101d65898ae10d622c1a033c0370bc613ca032c28b04a100e637d87dc805f06dc032802f0072022c41a8151055a1b8c4378291061204bc15b40658bee06dca2f401f8292056400f86f70bb654ec03284750bb61bdc20a40658dee13941ba876b265d007e4d48067003e165c1ea83ad05a2071c1208b2305061bec5858b0709760b1a00fc067003e019403a8097164602d204bc9a91f4a087410582e5038e232a03ac46d1fee10247d28c5501ed019600f8067012e034c0e7817300120244239804b2c9e232c120821c803f007c37d80d304ca05cc1008473123e3c6428e83dd1129007e37d8151135200fc0098075010e04bc99080852c22574c0dc8371003e534438880652c523e943af82f880eb05640a486fb0262037c9368151135204bc08f8371003e178c03a878f265a387c0e240df8a4613943fe842080eb178c0ac814924da205c3c7857507be387c8e887da80cf037c09880df007e26a403380fb03e601d409793212ba6004ca6880651fee042c0744065888a021c37d86ed028601941de83a315c103a606f803f00ea021403189a900ce03ec7fb8b232cc202d458e82c501ed01d606f80711352019c07d81f302a2029403a84a90df6104420494c5243203dc1dc833509c60bb4b3085130e5603a207bc829014f4e9c3f040759352019c07d8159029203dc085807507ba5b34210847302f101d64d4806701f603dc0f98075016a029c181407581ee0fac03a41799e3249ba03ac9a900ce03ec085814900ea0b14134825504b6205c3ff87dd0dbe1efc193410b8b2e029c16340f787d6019c4d486d701ee0f541d687ff079503de06f815902a205244d480f70842475c29183df102e49b415d812f0026270c00f40f781be26a403380fb03e605640a8814908e63c646f385e5080a49b420d88290ebe1f6c489874b2d120eec49a40df81a6037c07b8173085249fc59240f78df653140ac814908da1bec5b495b50ff9037e069854b0a8a1ff400486fb086102c648989690fbd019e0bc81f300ce00fc03096110262047c05886fb08122c8ca6284e705c613ac174968e816307cc033812f02a226a4058823d04aa0ae415240b183e6019c030811f026200fcb08812f02b205440a489a901be03dc0588473016a02bc5ce820f019608ca058c03f2c2226a405884210a5e148c7f140b19e3202c207bd527046d02c620285e51bce01840bc968f24da31e408582f280cf05e40ac81510292034c05884a901ce05cc004829504da02440338473009603da058c0d302b205440a489a9039e05e40b9830300120b1c162809100ce02c405a80f7923e))) (q (ReplayFast.packedGroup 6 0x10cc1d991b1115e200c4538875114a49ec451857d0a7204c4092811f066601c45388991098e1b2c13e808115f621e415280a5089a058c0fc87a50abe5af4ba4873f18d209c429a42a5a61a0a34634829f82da0854121429d851e05b400c805a852b153c87642918d3205b2145c1d10a6909de477800484e30f5c99c847083f315842b9816280035b2c1ae8000825702d40c6400184ee04142a496010b160b0c0098c8d000204ac1b8949913ea0fb403c8113276904ae13b81050b1600040b1813f0ada07e4272812f025649440eac3fd01ca01a424a80ca825758043869588800307e4161827705fa004cb008c8d020a152449d94d10b1613940a480472bba04ac09783190242001417180b5031a074400080bd817a0acc386859924a100060d8812f03aa39fc2188d3900020af4928412b80260dc413889cb09ce34e409541f984ee162c13681f915021604941828f15060a1600c816c83f30dcc13782c30732072c86d82fd03f109de17e826d051e05b413b8a79021240a464e8019194109de161826d0a724a848d8940d2376229c00c8897228229fa137c019051e05b208cc07926fa0462121c23308e2090a136c45118d909a62c5816284cf11c4252402d89ca00b20dec1c708e2021a0cbc2e70e2a0a8a0b6c16d037a26fc5e78267114647ec9ec935d032e31ba133cc07037a4dc45c991b1198e123466e41978fe2065c45e41bd837a09ec60842658b0e4e92131d52b0a350976420837e84b739b41b740978b32025a012c025050906ce3cf81b2829f053c162401d8aca00720cec19d09e906ee0dd8004832716340c9425992060b12051c13f014503de02580f6810b0fac042425787d6137a127c3eb079909261f583d2848f0fac1e7424587d6194a043c429010d090e2108086847f108c0434237878e021a11ac4d3010d08ce26b8086845b103c04342298822021a113c3c1010d0896209808684471024043421f8806021a10ec401010d085e3238086842b190c04342138c6a021a107c62d010d08361e2808684170f0c04342038c72021a100c631010d07fe205808683f718f404341f3882e021a0eec40d010d01ee03d80868103020404341d38a8a021a0e8c3e1010d073e1ef8086838f152c04341c3875627120e0c4a7094506f60cb84b283730d7c002416d837205b460381c1038606f45698acf041a497481a41c3838205b46038a8f19e233b41068ed48383301c0b681c1151e042467641c1837205b460381bd15a6404c56741bd980e04240de8d5e837305b46038d5d02122b420b6c16d2a9e33ba0b6c1b90fba12cc67884b3180e16049ea81c118de05b43c584ed0a72233494c8ca30fe20ac418a934b21c507063c58c070b024f5463781c102db08343f8816d053a05820e0c53910b6328a0ded0432a9219ea0dcc7dd151e12cc56841b7824a0fb20dad03b055240c207dc0fb1dc506ae36b87e0834b1924043406d80da06aa0cfc4b12c75031635880c4833332041224197832e13bc3f041978fba301c0cb87e1137e004c17e87f1060e271413d8c1115d62ffc29c8433119a260407c8bbd02da5c0411f8be8832f1f843ee89bf180e065c13d816d182223dc5de4197832e09ec5f44197832e004c2a78c070afe36945c9818f115e219413d8c1106ba0e9c1b987f1062a271413b823d1936264c26e41978e7e166413d8be9032e0d7460841979b4a301c29c854f2ada1fc418a8115086609dc29a83b3076a08f40438407081234f20c7c351277503767b184191f41036606e8e5901b239aa06ec0dd01c63bd20bccf9f1eba03547684171865600f20afc56d02c50286050815f1f820ad4152415f81423f9a0adc2db05b105564d7803d042a082a0a9c50104520844798414f8446372a02cc0590009052e74e83ef07ee3a6a0a1d0c921860fc474f413ba3e648ec232922a82171194b8840fba3160fd48bf40f788ce1c2a079d1971dd60fd48c3403380660792063cf651cb63da42128550810704142c58163109e02b42738083018e03cc09a40e995c6016a06fcb2f1452042458f40db8a9e1e0c92b90e081a7009c0ed40d1968e26d204cc4b706a902461828877010e0ecc91b408d8a9a021a045c33306ae271a005c00b03a24d5c0e18e8680ef1f840184073849a1adc01b40659dca0fc48c0405d871a0dba02dc05b06c60d9202dd21d03f60d9202bc92b010d015614f839500ca263464087e127ca2daa016c54711b2040200fc24f065e037406a8258803b15c42b5857916a1001600e8005005a1ff4272932108e6012cb46838900aa007c48f86f70c8e27fc299401f800a00740168473003d01562f289270a520f8443c8ca68083109c043402d805a002400e85db008200740028057003a001414a826d00a9015e07382c7058a01560a484748083007437b81e501ce0772016c01d000a11b400f80051556007200fc6fb003d007600e80052922508c016401d803a001602a814b00aa01cc02b804101ca11a400283fd0a1a092c27c80ef0fba10c40de8b590e7e02640a389210bea12549289117054e2552020c05500ae01cc1fe825100ee01043ee859900b5010603b825100ae0ff407284d52a06010202dc09b00b5015e02a807307fa039402b825100ba26d41a984dd09c21f74691873f08aa4cb202ec057006e094401e805507fa039403b86fd0082) (q (ReplayFast.packedGroup 6 0x179434886fb031a011463e8d4a83af050413441d5825617a4b0041a9802a06a20e6c1cd15f236aa0c4c01503522e9a06acd911af203546d44171820a0922095c04b025504ee02580b5048d027e648816c80fb05c402883ae80d71b8c0f0405189921344699835d1989005e09d8000802b01442f68177124e01f403580b50d32005443c83ed04d203f4124802f0e9d00560bb829700d602d4150807d0bda014415d8015002e044c04f8249020a580450980791c6e000469c853503aa04ee1a8808a813f00bc10b81d680d717b4028892705760a5c00a817723e60634082960104fa5c1c09d8239015a04440a4826d257234e4296806b04620a2c00085992a721f6c165407d8bda014449382bb052e00540bb809f23e60634082960104fa5c1c09d8239015a044413687e108624ae469c806b00fa54e4145413b82ee01e41f6828b1c6e34e204fc5ed00a2249c15d8297002a05dc05a82a1013e0924082960100f20fb409a8e37165634e446c8d4a826b23f41f6409f844e05dc14b80b5054205b42f68051124e0aec0c48a1307da044c0e88e37026a1f840f18d4b0276027c1284189844e05dc14b82a10bda014415d8015024e0b6c5be93b105b207bc3ee875f286616643cc81890326245a16dc2270fc2352c16d8465045a08d4128950303dd0b6e39180e285b31dfc74887dc85af08cc0b64221819e352a04fd515013d07164b481c482971614000414384f60a245768a2126be037a02ec36f0286002402e84b90441050e0a5814285a31a7c05a869c859701f419141758bfa1bf4020407d859601f206cc27f051e0d5c5e9401f82ea007c06c831f1ddd085610a823303790b362ba85710fba1e643f082d704ae0b3416842d78ae253743f7804f0bca263412483410c020a72168c7e10fba071c8e842cd843a073c21e40e39eee3bb40719192847f133c11f428d851a0dba165c2cd274505f60be817b083a000419182cb059b0c7c18e90a0859705f40bd841d00024e8c19142c7830a00da0cdc19b00110b0e2579124857b09f414e42bb811a152412442b983120a2c0f786fd04ad0ade9be8040855b020415642b18a62047c04342ad80f600a2145c11305150a962f38b5a84cf12f425484cf04ce05e614787b681d3052493740dd8af215cc0a080dc81b303640bc40dd81ba1f743f0873f04c61f5206ec0e912f20372088c113022109b671b930902230444273419b86de0174267826d03350a760e78086851b133c07d4271813e1c040b6426f8bfe16aa136c367063e088e24e800084430c7c00041d783a2021a0e1c27f178d057e10b816c822f0d441ab8b10810b2424590407fae1e000203ec221000101e62af815e80c708540b640618ac614da01fc1d100fa08fa000c26d007e070c0008270807f09bc0eb8743062a00fc03080632d0e25f4131403f84de075c009807900fe049401f8879010a1d0c18a81150a9e070c14184f10446045c2234223851e0a2414e816d144a2bf45c484c715fe08cc050407f824a01fc263807903ae1d0c18a81150026153c0fc84470ec202841b891e3002202141f6822306d501fe0e182a50026163409283ed07e6010c0e0407983ae004c0e1807904fa01fc43c828d05060ab405a82a0855b070c152c27b17690a8603f80790b1a06da134c10504d10a360e186cb05060a3418a80130a9e020c64f428d862a004c2a781c31602020c13d8bb883af0a3408a82a12c0204142c585492c3e4ae43a3812f05ea0dc40eb81168543070c391812f136e0d7412f830904f62efa146c1c300020a82137c1c3000209bc14682a1984a0424530428d851a04540e182a50afe2e4c452887b24f626dc1ae82ad020a53442c592b9276a0ecc15087a9090e155c07091aa855b32740848a78854b0a344db827703860d7421882a502124abc9338a7514f2228c2ab8a1b29a2220c53b8a4d24e6089a146c28d136e09dc9b481c306ba10cc21889bd07660a9433c8109013a29d2152cc8714fe286c05d428d898e4da48d888af10ca13b408a81c30e461b2c0468135136e0bec46f835d03ee0e9c3c4843103b61bd4074426f84de0a9414a80f9022a0c549da828d03850a960e18001184e070c000857f1726229493d835d2bda4a740b68019185109be0e1800104de298408a8315052a4ed407c88cd14f109be13782a5038609dc05d828f143605b2153c0f905290a960e18001191630746448115062a410c9da8be484df09bc0e1428d84f63bea138c27b173d070e53881c3066609dc1468c67065202ec05a859900321cfc0b68c7309a209c45ca8127062e229c0fc8afb10ea49441eb84710a7e0f9a146c4c7066629c41388317062a2bec60c8161054a31d2138c2710666153c0e193b5026a4da4635427194e2045460c828d18ce09c45c9428d8242046c08a8ef306e2070c13b81111322044c273833314e20ca42c6801907da05b40c1828d15f509c645191fb2e55070e5388991025e0ccc092813104e253442c591c10d06070c63389e5031a131c050827d13e9070e098858b238258042728125023e0ca41f9859903861cfc6468b6f00d509c61998a7118d609c403d80790d962bec6338329054b00643fd427198d631cc21983b32362229493d8131024a0ccc0978a71132209c463383290b1a006439f816d088e4be405a809d07da23a4021837084e3) (ReplayFast.packedGroup 6 0x13a414580791af638d46ed81271246072470340178036023401281130092002c0e88041007200eca688723002e051c72580431b2a03846bd404380921a4c34d85351ba250bc24094c30e25005e509801680730124005801b011a00940e880410b1a023401780490016029c3f087dd0402166414584e90ade32a201bc01b004a0234024800b29a208d4017858d07da21e4093811b122e253c34d8693006e00e43f0859901120b346e885230136010201bc58d07da006c11a8096804b163403d8081002606da00dc58d0092002c00d8257086a11fca6880130b2e00dc021814702520494093811b00da1f84012808980921a4c34d81530c6624446e8406d80921634005843508fe1a6c34989131a96125424b86b90a79010e00d82570b1a0124005843508fe004c01b869b0d26244c2cb84f1142610e40fc813d008604bc08f8131054220a459987cd0faa1f843a683910729010e02484f1027a10e4509801b04ae1634005843508fe004c01b869b0d26244c021849307c64df43e687d5131a2cac6a392ba80870124509800103f210e42c6800b086a11fc34d80130d26244c2cb92510086125c364806d00de0fb409a811912425162037c18300a501b61378d4b07fa1f84490811700da1fa2021c1f900921634005843508fe1a6c00986931226284c21c87cd0faa098c3f0403780361634024800b04ae10d423f8043091200dc24b8495017200e4a68808b0d261a6c21a85970b1a02240a38129023601bc49885bb285e1c9c725408b891202e4349869b086a165c0b6858d0112051c093806f1262000c9cf84f7047621a2037c00100b6037c09c806e811313c450981370002037c03791bb06da0a54045406f800205a48fd88a326e20d5c2aa8ce8808700dc2c680490016006c12b843508fe00e4092805f09e2284c00983ed027a010c04440378b1a0124005801b04ae10d423f80391a9604941f98a132cae012400d82570b1a002c21a847f007200dc0be8d4b024a284c00081f90262165c165806f17822dbc3038715131901be01b858d0092002c00d8257086a11fc01c817d1a960494278813d07e602ba01bc58d0092002c00d8257086a11fc01c86930d36165c1cd8a13028200dc0948125020603f408d95db00260354014893107ca183403740af9a9605bc1509362806f0cec6c880d71b51006e024800b0d32197c21b85690ade16344a7809d09aa0d6412880370cea025c37e94d10252049448b8127019e0ff405787db0e462ea406d82ff0035036e1ac82c7038a0ae2057c04d015e58bc3af82b8815f036c00d82a916ee3cfa04bc1250441012604b80af012e0124076825108c61bec07784c281db025c02483b6812f05bc076846d08d219ac2818097007206ba076c16f006e02540b140af815e14ac1db40af81da02bc00281bb04a2119c1438211045605b4862802f07ea03d437e815482bb16643ce80aa815f057423680af02c605e40598a17061905e60ae80af040e058e12e816e82bb16340ae8141024a058a0aec15b02ba0944152816e82bb27f4460803682b70d64150415396be21620a6c56718f62e320a4c6990215051612882c10215050e2ff8c808243094c64785ff09563204090847a827f068c41d8152825b15842b7847882571de4102410b821611ea090c0150f5d037e18d931b06ae2a4a069c6f7196a00ac085409b89d208040ae40698b1a212c39484350a4601a41f180c90b96026c09f8193028a1c5c3cc80df0002016c06940eb8b1a02d434993fa803309fc0bc828f003103a66d080d71b15037e2bd89310f820e6a069d0ef057e0c8485d40c1825609a204fc20f02d9012e383809e808b244c29d40198182293a005c0e9003201141138237041a1394025800b045a087411481dd095200541d980132c0203dc090812d165e037c18c8b9301d62294119887b01a6029401b40d38afe474c0698a2a825b1d8c3b792512a4e073207bc1050b164ed4088813481d30064022821d0452077400a80e881d713742cb815b0a6a58143a3872107f103a62c59601020a5c1c07482690eba04f41ca82d310660532074c0e9002604449da40e9862e0414b00858b09ca02f4082858b25710066022822d0452005407580f70b5e16cc00c80e903e207b418881a68033006407580b500162cbc0698143144d034e0848aed04f62c3a00cc12d00320096001816c803303ac07b85b702220114096822d01a609cc2d985b1001608740ee80e9003246b41518a23073a38b48bd80250a6904b60698045045a005418b812c8217005401b40eb802a012c01b40d3802a012c2f480d281d3012c00a80e90bd2116411740e980960054069c0f7006d012e07484650ffa0114025823301a503a6022804b046611942f280eb0b1613942cb80e881d70114025823308ca034e2f2801509e5012e23280450452137437d804b02161394022822908ca137437d804b02161794116821d03ba00540678d4b04821a440a481510836034c2cc81cd07d206cc3908af502b9034e6a583250a6a004c088404b801a003c02583c8801701141168229002a22cc00a804503ba08a410e822d0362002c6b48d6705c259d2044c0eb01a501160c481a903c2162c02281d5002a00dc3ae85e50111078600a813b049e1a5c01b404583120054022812b0b621a5c1fd40458352062400a80370496)))) (q (q (ReplayFast.packedGroup 6 0x2c5c053400f850e003c003812b016a001c097800d003a5072007c007006a006401a85990bb61634003803b0bfe071405a835919f6244400781e3049606a402a400f807619942ed8035038a02d40038359122617fc48887cf0b3233ec0c9898d001e03543b9871912c6092c0a98038807700d42ed803b0b8a08cc1ac403b8bb200d42cc85db0b1a001c4cf803b0af224443e3815509e2180c08e403b8bb600d44d682870d2500d62ed800701020a440218097014e0e14002809900a60782007c00f0102010c029807e801f00d400385db0076003c16f803f0ef205f44a3403f800e00ec00782df0e9653240c4403b8e96176c003800d0ef600d410e81bb29920894119807f031206aca6e8178806b0c44003400f8e9616642ed8007001a00d4267800f0a6a1ae42b782c50006078c0f3814f1ae2004c06c80b500765012007c5230c06003c1898220806b176c003800d006a180c0e88471043e07fc462803f23ba1de40098143133900fe00381e3001a03340a1817300fe081405a81b6806b1d2c2cc85db000e14d4274800303c6084c0ce8013131900663bc81aa800f00640038059001a0a1c05a8359003a507402f812509090076147827f09a22f3200cc00700b2003414380b51ede00347d5400780b201cc00381c1030600d421b80190146007428f84e3016628040ec85c2803b006402c808f00e6176c003801d038a099c0c18437001a02ac09f401980b2023c0398007006a070401f8018811f1664017403f801a146429184ff0a3e0964627823e803301cc02c85db000e07040e2858d001a055409e80cf03221ca426783e511e204fa003c0730bb6163402c800d016a03ac1ac80b10032092c00a814d118a04b4a6e84790a424bd42b4808f024a17d40034019807e016400c80b5001a0364072403f801a163405a80af08f201cc11d805903e6133c01f40af81da0062047c777035501ce0068049050e016600c800d0b1a014c02180d3016a00ac23b8437015e132c104405380a6003410b80a7052223140ee8a0108c601640af89a880a71634006814500a602d44ee80f4803300640068073016a0522039c58d00320034015808f0086058c23b8437292201ca047c0370a6617840478533001a26d407a82cf00a5029e1038290811f28ec503818a8033006414380558bfe00342c680b501d600dc0908055086a072409840198032133c0068191019e099a026c00d002a08ec23d403b801a00dc01d897680330a1c00c40358bb600d200cc0b5003100fe006803f03ca08f412a84af055617743b59259059100fe006803f224e40ec1579125170e437201fc00d056a12bc8338b87036900660858039007e163408f80370bb600341ac801929ba029c02782010182092200cc10b06b200dc006803b1de200e401b800d06b200ec074808f0916003400c82b51ef500ee2c6800d019e10d497a8499260d00e62c6811f006e00340bb823b002a013423c812d29ba23142b4803b00721aec07880070052065c09488d8807f000c006811b29ba04dc2c6811f0216176c01f82210c0a0a840f4403f801a23140ae810103a600fa0aec723001a0b0a08dc58d023e042c34985db08be0574009811b000505760278170823700dc2c6800d042607cc08d8da31ae5042e006810a809302d4085400d809202d4006400f8dae003a000c15d0001050e36b8142829b1b5c0a64149829205b20ccc6d70331048636b8120827f1b5c09f40d381a605b205bc6d7016d075e0eb800081631b5c05842358dae0b62119c6d705a108c636b8ba682eb05d40b64215842a05b2117c6d709b908b6a3c816c84570c6c13b42218dae533210ec6d70489080e101816c842f11840b640dd8dae0372108c24302d90246048816c80cf1b5c033405b8636016a03bc6d700ed007636b801c83eb07d4000420986360822015c02b02d9083e36b8430841b141c0004207874a05b201ac6d70069081618d88ee83e31b5c28941ef8dae094a0f6c52502d907862ae800083bb0c6c1a241d58dae2afa0e7c4b90001073636b968c839312dc00041c58dae21b20e0c6d70d5906ee36b864c836f0c6c0e041b3893605b20d8c31b070106be36b871a83530c6c60541a7933205b20d1c99702d903fe07f800083131b5c3e941878dae479a0c1c6d7168105e618d897882df1b5c9374169925e00020b1ccb502d9055636b8ada82a70c6c39d414192ae05b209cc6d726b104de21d8000826b16540b641319b06000208fc75d0001046e498800082334e140b64117a7ea05b2089c001125a05b2081cba9000103be36b965881db0c6c33a40df8dae58fa06dc6d72c99035636b91ea8197061c0b640c3917a000205cc6d7241502be18d89d2814f10ac000409d86361b4a04dc79d0001025e347816c81171bd40b640898dda05b2040c6eb02d901be322816c80db1b5c36740558dae1b32029c70502d9010e37b816c807709ac00040398462000201bc141000100be36b87dc80370c6c1cd4017818602fc544400fa85e16aa006c013002e006c0128049011a08d4017800b001a003c008810300a601bc065809d142610e46a580a70fc21f7414a873b006e01040e78054806f08043b58e70802f006c024800b046a00dc01c8017012e027200bc01b011a009401b804900160744020803908821a6c349801712d2069410087e7131a) (q (ReplayFast.packedGroup 6 0x9a4023818d00c600a494480350952131c25d82b11a5a00e62cb8471028221ca01ac007002e4a242c0803704d20294a6883b3050a2e5401a88a3114a47ec43d927b0f52156c2ab91b32356311a014c00729a20084341858b0a9e009401b8269008e063405283b3050a005c00980291a6a131c5c988a3114a47ec43d80352356318c2ac91b2806b001ca6886830b16153c01b8269008e0634082828501fe07b414a8093115208a41974029800e004c814828905f60a0c01580f704fa0212012c021050a005c13d802529a20414522802910aa0a0c1498015056500a61428c16804b001c00b827b00420a145a48a45182d00860038017004a3214014827b031e0c240104029806a005c01281090052001c13d872318022fac29c9043098e55b460a837d02062eb201ac035002d00a60148016806b0d74014c109186900960038013002e1394a6896010b1604142a4893b147e594495c8109004a00dc0fa82692b62025402380292c9e063403d81d1002a02f407b402584f600865228c12803f007c0108025006709ec00b4025800e302200fc01f004349e400b401f803e2db400b401f800e005c00f837b06ba09ec4b28be712c2161c94e927111da23cc28a85110e6a1ce48fd8883277a21fcb6f816b02ce127c5cc401f850a212400bc017151a003c142801f08ae30cc1428ceb19d24d94480880f021e0a1467593e11799007e0038017001e153c4dc8115062a1d0c00f94d12c02162c0828683276a041c4f2843f03da063403c817f04fa4364050401f802e2a340078cdb003e2f3447d8809050a33ac674838f26a214549f0401f800e33a41428ceb0f1633143148583004a33445e6838f1375005e0038017003e00845e88bc7050a153c2bf84c717262f4c5ea88a5115e1e2c0b0862924f6200c5d08035062a00ac5e5843305360ecc1da87a501f2003403182b7089a54445e4402ba9a2041400580150141008600f8017017e00840158b9321ca228c8fd935d186e0a1461d402b800e332461682851996432c6664021800e007c00b8013022a00842c5802b19920a1418a8ccd020e03140f68cc08057001c00b801f004253441d985490b16004c2bf8b9321ca228c45291fb10f64f6401b8269014a011cb7881ed19aa0a1466c4021800e32140108b93114647ec9ec802b050a1d2c106809b0a1e3352015c0211726229431490e519c633d42a7831508660a6c1d983b501f2003403182b719b209f40ca827900e900860038be5199246c414288a303fa333200fc109002f2a4c0038033150e131c00b94d1020a002c00a801f14c60084548831501410086003801729a258042f48033002a002c0828a87098e1d4492c8156803f00e44519295149e0e2c54a82850341005e0038039114e225c4528629150e2a2c29c803f15220c148dc8b7901f20ecc00f8007011a00cc01c88a311062a1c2638a4f122a04540158a89019e005c010887d236e2a541eb86a9222e13ac0fc85d91b4202b415681748057165c10882d708e2080c04f8119034e00aa01fc0070072228c94a8883150e293c1428a95033e0e2c5448a6300771b2c012c54f05ae0092019c0070072229493d887b150e131c0548a93130e1a142ab80328073001c5c98a86806b49ec3c5868500670d8430e402d800e160459c402b9e2a172a012c11508e2165c031800d037a1d0c18a925710e634fa007c00f15190086256857f085e1ac428488ff272a58f41c78a92803f584c531401989fa0052007c0072c9100360e3829e80132a44673800713b255c44c140078012001c015800d0291001e0018019005a006401080cf04ce001c00f8032800f00bc0d5808f0056001c00680350416089c0e3802500260c5c11a82bd001e2d7c9be891103a2051c07e846f0e9d00d60d580350012008406780190056001c00982a1062e08d410c80dd09e100d60d58531002600ac00382a1062e08d410c93088043003400480eb0b1a00640158597109606443949331099e0f9434d80c9004201a4016c007001a012a00fc02b02b5006600c802b06b20a8400140198032007c0158009001a03ac23e824a803300ac0048007001a0054026828d005e00640cd401f801a001c00f802b005a0664046829c805b003400384710a15007e267802b001a507400f8007001a02dc00c8039006a0174016830a806b00ac00680348073133c015800d006600d602782490bca4bbc0f7401f899e00ac0068589006a007c10c8479006600b621a80ce803f133c009854711f21394a84802b0012001c00680eb12d21df405b80190326075c016809d003d00d60158007001a06ac14684fb01c500ce0158007001a096c06b80c68057002405a40198f8a00ba007c007001a09f42854009850e0034141800902ee05ec28b89b90a660c0c04484cd097606444d84009801e0a1c0158007001a00641b08008803300cc141801904ea02ec5274033850609d45e64019850609d45e6858d050e00ac0068435045a068c2748479014a00640658597118a003c2668985115e200c01a811711ae0224019403580e24e4200cc00d0b1a0a1c0158435032211c425080cb011206fa007c28705020a0c58889c7152633a409a8328800f003c1438006801f003c0068048800f001c0068019024e06ca00cc00f0b1a001c006802b08f606045c58a090a4d003e003800f0522) (ReplayFast.packedGroup 6 0x5600a80ad0b5e177c2f287af00be007c03e40278132024c00f918e8047021c0058040803b009401787b10162024402c91908033009467980118022008c2594011801e0074042801d002200645c988a323f6059200ec01126be014c011801d186e030c67a80111726228c0fe8bd0803b014c008858701162f4200cc109002300845278587006600440108a5a80235284452927b00e500160298005000f00845e64005800e00440118779000a00ac00e804d003200b42c594930016009a016c02b005a333c0088023062e001c3bc801d014249ec43d804d003200ac3658063025e0ecc02b836e803b00acb008273008a00fc0218c3d0039009e0268007251a051c04e918c802300c4008801981320062008c0110076002c01a80268077001c00b9192806b02d409780aa804f04bc04680268063001c008804f2335009e047804080230044026802580a602ba008c007233e076c03a807100f6176c335866700260d5c0a581cf05aa469415180270022078c3f3400d809a0992003c0290e46001c2ee8a3f014e074c2c5802503c6019c023806f049a0254059872513aa004c01180a300a2054404b800d043e38f40888088800f001c01a8017087201840fc80790052008c03787230b16283401b813d043604bca6880a30456005400580310f5e1afc03e4035805212d2003c151005201bc0038b4700ed001e014872300de008c003800d816a002c0064031a2ea0c7487c40298ee61dbc01480990bc601a4025800b013e178c024807127262d7c30b858b028e0202014c7730ede00a401880350016001a01ac7730ede001c3b78773007602c43b187750ede1dcc01a827102462cca01ace3f009e3912014c76f01a200543b7877300ba1dd4ac895f3005201ac02790ff201100a63b78773232e00d48c780292846002a014c76f0ee6273c02e82710eea564430b80f310320104238802880bb273c3b7877300ba278401dc057017a0dbc01a803b00c9015e05a8056817f178c02440bd81f60dba02bc0b1001611c402b408f88e202c2002c08f000901f614c8004800f001c03e800480d701ac0024051800e014400240bba7fe001205cc0d9000902de003818c816b001c11880048167001cb2740b1800a001c11740af800a001c0e140ad800e093a055c28d0009029e110800480cf0014003806680ef01dc00240a3841e0012001c003000902860f88004813f3904002409d800a001c0ea4099800e07340024097835e0012049c005000e585a048c6ab0009022e95280048113061c002408593920012040c005000e05ba03dc0070272001203ac005000e03ba039c10d000901c600380df000901be002800701b501b699a800480d30014003951880c7113c002405f8172001202ec0070f0d0166368800480ab0a1c0024053851e0012027c6e30009013633e80048093001c90b8004808b001c5f24043800e2a1a01fc007185900ee37280048073130400240358dce0012019c4c5000900be264800480571344002402980da0012012d1dd0009008e0d58004804309fc002401f805e001200ec007178d00661b0803c802f0074002400d83a65642002c017003e0034010800506ba006400382fb002e2abc56a84c717761ccc5368311203100660038017000a0d6c1a8835d004200345578ad5098e0c245dd802b0e5e1ccc3918ad714da040c8924005800e001400c8021001a004c00b8aaf15aa131c184823d03be097c94f808b0fb61c8c51f965106ce011408285491275001600380190042003401194d10b1604140978005002a002c55792b9098e055a011c00705f60064010800d002e2abc56a8ac30d964b5c0468733024e04bc4a482892e0e28d200cc0070042003400b801905f6008c39181db06f20dd43ed8133025e0984012853911be46c495089810f1222941b3828904f6039c0708629044628840fb838714b6294c04881ac804b001c39181db0fb62b045f2973d2896131c533810306f9008e0038021001a005c27294d12c02162c08292b9025e06e400a800b017a055c26384cd097611c455340198042003400b8023004a53442c581050a924ae400c8370804b1c8c560830904bd008e010800d002e004c2768539119a1c8c4c0828304be076c2218309110e0c1c3ed8169146606140894021800e003400b82850a9e008c0128ab1098e2c041448a3700de0c5c0158ac5119a10cc36580f907660082012c0070046003400b954904f6410c5258a5314aa0c542638b010055008e006803314b9008613e82b6801b001c00b801300420a14006835d06a20d6c01b802329a21a0c13480c1001604446a88b8f004a00e46954025898e43940b0802b062a2eba011c017001a0084142802300520a24012402986ba09ec60b800727f20cc2012c00706ba0a146298c630a8631145c786cb189a09f410a4023800e0d741428023171e00945f290e518050096003835d04f62fb401d8bf880470d746a8400d800e00841428017004a00340118d571a6a14e4ab68c6308660a241da8b35119a09f41534023800e005c0108025001a2e3c814827b05fa300c5f68bf900762eba006d35304f60a146028007050a09ec0148023006a228c46f974908661b2c1d9800d17f500d60038bee8053001c26384cd09762f946968c51001900960038025006e00842a782850026005ca68858b0d06))) (q (ReplayFast.packedGroup 4 0x448a001c00f016a005400181a5002500360128b93114a21ec01980a5001a0ecc2298011809a005a006c025003e2e4c452887b0afe0034008801780422f4a008c025014a013405d8e43085a0002006c02502b20544007958f014a2e4c452803300521dac3b680110d9600346704011805e0ada007c019001e042401280111525005605a808e8027023413e80228013004c3d8801700120e7c0d8801f00560d5c0e540098012005c3d88115002a1d0c18a801f255a4b3c0d2801b003a112a00dc1fb16bd005601d80248013009400b80130f620054004800f0e5e15042bf805b28c9005601a8115062a00542c594d1020e1a0c05b4015804a1ec400b80b5004e004c0188015076a006c02d916a80371ec400d8012806b1ec400b80b500260e7c0d8801f22e9005609d8014806300845e5402b99d22a4c0b08c38803b02d422d80b08027009400e8597006a00e401b87b1003e00c405a8013022a000c0f28e3b004e0c44893802b0a9e1d0c29a83e501064d2c1d0402b804a0044015800e806b009401a803b802200646748bd30aa62a4a01ac035003b1ec400f801c806b1ec400f8031022a4ab4967874303f62d7c22d4031800e00940188bd321ca2a4a018c0250afe01343c58021174256dc9628a4e805f09f4001402d834a000a015c1eb1525) (q (ReplayFast.packedGroup 3 0x16012857f001222ac45191fb0002000c05f807b0009002e3658bca800b003c7488273000a002a004c001001201ec00781c700061cfc05f8783000a005a004c02500060004332807f1726228c8fd800900172f4c61c935d152500260008003001e002404d80370b3219a45068071000a4e4c7484009805a003a001c0090005000602a80090002000e0108bd480030094001800d001602c42cb8015001e026c39f93d125d2123c0088001002e01347224011804a38cc4148d4a801b0094036801680070094019800d0026000c0088f6a800701540014013802e009400680a903ae00cc026803d000600840028bcb10b6) (ReplayFast.packedGroup 1 0x298007004200940008bd3009a1e445c988a524f602e430e4001800e002400080030136166401b80050cd2283401280210015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37914 : (runProg 6 (evenMask 217) (s37914,get4 s37914 0) p37914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h58 h64 h76 h78 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R Z7281 u58 58),(R u1 Z3 1)⟩,⟨Z1078,(R Z4688 u126 126),Z1078,Z1078⟩,⟨Z1864,(R Z5574 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3679,Z7533,(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5266 u79 79) u126 126),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1995,Z5724,Z1995,Z1995⟩,⟨Z2750,Z6783,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),Z3885,Z7727,(R u78 Z492 78)⟩,⟨(R u26 Z1417 26),(R Z5368 u112 112),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2204,(R Z5794 u126 126),Z2204,Z2204⟩,⟨(R Z2888 u88 88),Z6910,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z906,Z4486,Z7823,Z906⟩,⟨Z1585,Z5480,Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3101,Z7090,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z7415,(R u65 Z29 65)⟩,⟨Z1105,(R (R Z5194 u79 79) u87 87),Z1105,Z1105⟩,⟨Z1884,(R Z5658 u112 112),Z1884,Z1884⟩,⟨Z2650,(R Z6598 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7587 u64 64),(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),(R Z5282 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2044,Z5742,Z2044,Z2044⟩,⟨Z2783,Z6814,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4232 u79 79),Z7754,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1471,(R Z5395 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z5815,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6950,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z971,Z4544,(R (R Z7852 u58 58) u64 64),Z971⟩,⟨(R u24 Z1627 24),(R (R Z5522 u87 87) u96 96),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6146,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3151 109),(R Z7151 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7450,(R u65 Z63 65)⟩,⟨Z1131,(R Z5213 u79 79),Z1131,Z1131⟩,⟨Z1943,(R Z5678 u126 126),Z1943,Z1943⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z309 8),Z3800,Z7612,(R u8 Z309 8)⟩,⟨(R (R u26 Z1331 26) u58 58),(R Z5300 u79 79),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2061,(R Z5761 u96 96),Z2061,Z2061⟩,⟨Z2818,Z6849,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4308 u126 126),Z7776,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1510,(R Z5424 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2248 43),(R Z5846 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R Z6991 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z999,(R Z4578 u96 96),Z999,Z999⟩,⟨Z1768,(R (R Z5540 u87 87) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6300,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3241,Z7196,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7475,(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),(R Z5247 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z5706,Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z6731,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3861,(R Z7695 u58 58),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1394,(R (R Z5330 u87 87) u96 96),Z1394,Z1394⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z5777 u96 96) u126 126),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u24 Z2850 24),(R Z6872 u58 58),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4401 u87 87) u112 112),(R Z7792 u58 58),(R u78 Z716 78)⟩,⟨(R u26 Z1537 26),(R Z5462 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2314 109),(R Z5871 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R Z7014 u58 58),Z3080,Z3080⟩⟩,⟨⟨Z1029,Z4636,Z1029,Z1029⟩,⟨(R u107 Z1819 107),(R Z5558 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6372,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7246 u58 58),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R Z7286 u64 64),(R u1 Z11 1)⟩,⟨Z1093,(R Z4700 u112 112),Z1093,Z1093⟩,⟨Z1870,(R (R Z5578 u87 87) u112 112),Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6572,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z7538 u64 64),(R u1 Z200 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5270 u79 79) u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2020,(R Z5730 u126 126),Z2020,Z2020⟩,⟨Z2757,Z6789,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4198 u79 79) u87 87),Z7733,(R u78 Z503 78)⟩,⟨(R u26 Z1426 26),(R Z5376 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2213 43),Z5799,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u88 88),(R Z6916 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4496 u112 112),(R (R Z7832 u58 58) u64 64),(R Z930 u90 90)⟩,⟨Z1589,Z5488,Z1589,Z1589⟩,⟨(R u109 Z2360 109),Z6072,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,(R Z7105 u58 58),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z7422 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1109 24),(R Z5200 u79 79),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1888,Z5662,Z1888,Z1888⟩,⟨Z2654,Z6616,Z2654,Z2654⟩⟩,⟨⟨(R u8 Z263 8),Z3761,(R Z7595 u58 58),(R u8 Z263 8)⟩,⟨(R u26 Z1308 26),(R (R Z5287 u79 79) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R Z5746 u112 112),Z2049,Z2049⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4242 u79 79),Z7759,(R u80 (R u76 Z604 76) 80)⟩,⟨Z1490,Z5402,Z1490,Z1490⟩,⟨(R u107 Z2235 107),Z5820,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6960,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z984 u87 87),Z4552,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5527 u87 87) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6166 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z7161 u58 58),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7454,(R u65 Z67 65)⟩,⟨Z1141,(R Z5221 u79 79),Z1141,Z1141⟩,⟨Z1956,Z5687,Z1956,Z1956⟩,⟨Z2674,(R Z6708 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3816,Z7618,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1368,(R (R Z5304 u79 79) u112 112),Z1368,Z1368⟩,⟨(R u8 Z2065 8),(R Z5765 u96 96),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2830,Z6853,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4329 u96 96),(R Z7780 u58 58),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1516,(R Z5428 u87 87),Z1516,Z1516⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5850 u126 126),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3042 107),Z6997,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1003,(R Z4585 u96 96),Z1003,Z1003⟩,⟨Z1774,(R (R Z5544 u87 87) u96 96),Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6320,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3252,Z7206,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7481 u58 58),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),(R (R Z5253 u79 79) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,(R Z5710 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6739,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3866,Z7701,(R (R u8 Z375 8) u16 16)⟩,⟨Z1401,(R (R Z5335 u87 87) u112 112),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z6879 u58 58),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4406 u87 87),(R (R Z7796 u58 58) u64 64),(R Z748 u16 16)⟩,⟨Z1573,(R Z5466 u96 96),Z1573,Z1573⟩,⟨(R u109 Z2319 109),Z5972,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,Z7022,Z3087,Z3087⟩⟩,⟨⟨(R Z1036 u88 88),Z4652,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,(R Z5562 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,Z7253,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7292 u58 58) u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1097 24),(R Z4716 u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1876,(R (R Z5582 u87 87) u126 126),Z1876,Z1876⟩,⟨Z2626,Z6582,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R Z7556 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1223 24),(R (R Z5274 u79 79) u96 96),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2026,Z5734,Z2026,Z2026⟩,⟨Z2764,Z6800,Z2764,Z2764⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4210 u79 79),Z7737,(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1447 76),(R (R Z5380 u96 96) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u43 Z2222 43),Z5804,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z6937,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4514 u96 96),(R Z7841 u64 64),(R Z934 u90 90)⟩,⟨Z1594,Z5493,Z1594,Z1594⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6098 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3115 45),Z7138,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,Z7438,(R u1 Z39 1)⟩,⟨Z1113,(R Z5204 u79 79),Z1113,Z1113⟩,⟨(R u45 Z1899 45),(R Z5666 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2662,(R Z6646 u58 58),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z290 78),Z3765,Z7600,(R u78 Z290 78)⟩,⟨(R u26 Z1313 26),(R Z5291 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2053 8),(R Z5753 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2807,(R Z6837 u58 58),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4250 u79 79),Z7763,(R u80 (R u76 Z609 76) 80)⟩,⟨Z1498,(R (R Z5410 u112 112) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2239 107),(R Z5828 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),Z6965,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z989,(R Z4562 u96 96),Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5531 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6190,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R Z7169 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7458,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R Z5226 u79 79) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1965,(R Z5693 u112 112),Z1965,Z1965⟩,⟨Z2678,Z6714,Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3821,(R Z7628 u58 58),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1377,(R (R Z5308 u79 79) u126 126),Z1377,Z1377⟩,⟨(R u8 Z2069 8),(R (R Z5769 u96 96) u112 112),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2837 u87 87),Z6857,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4338,Z7784,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u26 Z1520 26),Z5445,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2299 45),(R Z5858 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z7003,Z3052,Z3052⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4604 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1780,(R (R Z5548 u87 87) u96 96),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6332,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,Z7223,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7492,Z141⟩,⟨Z1167,(R (R Z5258 u79 79) u96 96),Z1167,Z1167⟩,⟨Z1987,(R Z5714 u96 96),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6747 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7709,(R u65 Z440 65)⟩,⟨Z1408,(R Z5339 u87 87),Z1408,Z1408⟩,⟨Z2177,(R Z5785 u96 96),Z2177,Z2177⟩,⟨Z2871,Z6891,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4413 u87 87) u126 126),Z7803,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1577,(R Z5470 u96 96),Z1577,Z1577⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3092,(R Z7030 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4668 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1850,(R Z5566 u87 87),Z1850,Z1850⟩,⟨Z2575,Z6498,Z2575,Z2575⟩,⟨Z3328,Z7258,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7406,(R u65 Z25 65)⟩,⟨Z1101,Z4726,Z1101,Z1101⟩,⟨Z1880,(R Z5653 u96 96),Z1880,Z1880⟩,⟨Z2646,Z6590,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R Z7565 u64 64),(R u65 Z231 65)⟩,⟨Z1280,(R Z5278 u79 79),Z1280,Z1280⟩,⟨Z2035,(R Z5738 u112 112),Z2035,Z2035⟩,⟨Z2776,Z6809,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z558 107),(R Z4218 u79 79),(R Z7747 u64 64),(R u107 Z558 107)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5390,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2226 107),Z5811,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z6942,Z2942,Z2942⟩⟩,⟨⟨Z958,(R Z4536 u112 112),(R Z7847 u64 64),Z958⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z5502 u112 112),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6130,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7142,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,Z7444,(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5208 u79 79) u87 87),Z1127,Z1127⟩,⟨(R u109 Z1925 109),(R (R Z5670 u96 96) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z6666 u58 58),Z2666,Z2666⟩⟩,⟨⟨Z300,Z3793,(R Z7604 u64 64),Z300⟩,⟨(R u26 Z1321 26),(R (R Z5296 u79 79) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2057,(R Z5757 u96 96),Z2057,Z2057⟩,⟨Z2811,Z6843,Z2811,Z2811⟩⟩,⟨⟨(R u45 Z634 45),(R Z4274 u96 96),Z7770,(R u45 Z634 45)⟩,⟨Z1503,(R Z5420 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z5840,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),Z6985,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4570 u96 96) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1746,(R Z5536 u87 87),Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z6216,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),Z7192,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3606,Z7465,(R u1 Z100 1)⟩,⟨(R u24 Z1150 24),(R (R Z5231 u79 79) u87 87),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1970,Z5702,Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z6723,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3854,Z7688,(R u8 Z357 8)⟩,⟨Z1389,(R Z5313 u87 87),Z1389,Z1389⟩,⟨Z2087,(R Z5773 u96 96),Z2087,Z2087⟩,⟨Z2841,(R Z6868 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4382 u87 87) u96 96),Z7788,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1528,Z5451,Z1528,Z1528⟩,⟨(R u45 Z2310 45),(R (R Z5866 u112 112) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7007 u58 58),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z1019,(R Z4616 u126 126),Z1019,Z1019⟩,⟨(R u43 Z1789 43),(R (R Z5554 u87 87) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6346 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7239,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3670,Z7526,(R u76 Z175 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5262 u79 79),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1991,(R Z5720 u112 112),Z1991,Z1991⟩,⟨Z2734,Z6760,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3881,(R Z7722 u64 64),Z459⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨Z2200,Z5789,Z2200,Z2200⟩,⟨Z2878,(R Z6899 u58 58),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4420 u87 87),(R Z7815 u58 58),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,Z5474,Z1581,Z1581⟩,⟨(R u109 Z2327 109),(R Z6026 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3096,Z7073,Z3096,Z3096⟩⟩,⟨⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z1858,(R (R Z5570 u87 87) u126 126),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6534,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3373,(R Z7264 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R Z7282 u64 64),(R u1 Z4 1)⟩,⟨(R Z1089 u87 87),Z4690,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1866,(R (R Z5575 u87 87) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6560,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3680,Z7534,(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5267 u79 79),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1996,Z5725,Z1996,Z1996⟩,⟨Z2751,Z6784,Z2751,Z2751⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4190 u79 79),(R Z7728 u58 58),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1420,Z5372,Z1420,Z1420⟩,⟨Z2206,Z5796,Z2206,Z2206⟩,⟨(R Z2889 u88 88),Z6912,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z921,Z4488,(R Z7826 u64 64),Z921⟩,⟨Z1586,Z5481,Z1586,Z1586⟩,⟨(R u45 Z2334 45),Z6062,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,(R Z7094 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7417,(R u65 Z30 65)⟩,⟨(R u24 Z1106 24),(R Z5196 u79 79),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1885,Z5659,Z1885,Z1885⟩,⟨Z2651,(R Z6599 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z244,Z3758,Z7590,Z244⟩,⟨(R Z1304 u90 90),(R (R Z5283 u79 79) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R Z5743 u112 112),Z2046,Z2046⟩,⟨(R Z2784 u126 126),(R Z6817 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4236 u79 79) u112 112),Z7755,(R u76 Z599 76)⟩,⟨Z1477,(R Z5398 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z5816 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6952,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z972,(R Z4546 u126 126),Z972,Z972⟩,⟨(R u24 Z1630 24),(R Z5524 u87 87),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6148,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3153 u126 126),Z7152,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7451 u58 58),(R u65 Z64 65)⟩,⟨Z1138,(R Z5214 u79 79),Z1138,Z1138⟩,⟨Z1944,Z5679,Z1944,Z1944⟩,⟨Z2671,(R Z6694 u58 58),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z310 8),Z3810,Z7613,(R u8 Z310 8)⟩,⟨Z1360,(R (R Z5301 u79 79) u126 126),Z1360,Z1360⟩,⟨(R u8 Z2062 8),(R Z5762 u96 96),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2819,Z6850,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z4312,Z7777,(R u109 Z663 109)⟩,⟨Z1513,(R Z5425 u87 87),Z1513,Z1513⟩,⟨(R u43 Z2250 43),Z5847,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),Z6994,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4580 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1769,(R Z5541 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6306,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3244,Z7198,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7476,(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),(R (R Z5248 u79 79) u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1979,(R Z5707 u126 126),Z1979,Z1979⟩,⟨(R u49 Z2700 49),Z6733,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3862,(R Z7696 u64 64),(R u8 Z366 8)⟩,⟨Z1395,(R Z5332 u87 87),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5778 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2853 24),(R Z6873 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4402 u87 87) u112 112),(R Z7793 u64 64),(R u78 Z722 78)⟩,⟨(R u78 Z1553 78),Z5463,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),(R Z5872 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,(R Z7015 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z1030,(R Z4642 u126 126),Z1030,Z1030⟩,⟨(R u107 Z1827 107),(R Z5559 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R Z7247 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7287,(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R (R Z4704 u112 112) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1873,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6574,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R Z7545 u64 64),(R u1 Z206 1)⟩,⟨(R u24 Z1219 24),(R (R Z5271 u79 79) u96 96),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2021,Z5731,Z2021,Z2021⟩,⟨Z2759,(R Z6791 u58 58),Z2759,Z2759⟩⟩,⟨⟨Z512,(R (R Z4200 u79 79) u87 87),Z7734,Z512⟩,⟨(R u26 Z1428 26),(R (R Z5377 u96 96) u112 112),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2214 43),(R Z5800 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,Z6933,Z2893,Z2893⟩⟩,⟨⟨(R Z931 u90 90),Z4504,(R Z7836 u64 64),(R Z931 u90 90)⟩,⟨Z1590,(R Z5489 u112 112),Z1590,Z1590⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6078,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3108 45),Z7131,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7434,Z35⟩,⟨(R u24 Z1110 24),(R Z5201 u79 79),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1889,(R Z5663 u96 96),Z1889,Z1889⟩,⟨Z2659,Z6620,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),Z3762,(R Z7596 u64 64),(R Z272 u14 14)⟩,⟨(R u26 Z1309 26),(R Z5288 u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2050,(R Z5748 u126 126),Z2050,Z2050⟩,⟨Z2795,Z6834,Z2795,Z2795⟩⟩,⟨⟨(R u76 Z605 76),(R Z4244 u79 79),Z7760,(R u76 Z605 76)⟩,⟨Z1493,Z5404,Z1493,Z1493⟩,⟨(R u107 Z2236 107),(R Z5821 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨(R Z985 u87 87),(R Z4554 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5528 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2498 49),(R Z6168 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3182 u64 64),(R Z7162 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7455,(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z5223 u79 79) u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1959,Z5690,Z1959,Z1959⟩,⟨Z2675,(R (R Z6710 u58 58) u64 64),Z2675,Z2675⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3817,Z7619,(R (R Z348 u72 72) u79 79)⟩,⟨Z1369,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1369,Z1369⟩,⟨Z2066,(R (R Z5766 u96 96) u126 126),Z2066,Z2066⟩,⟨Z2834,(R Z6854 u58 58),Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4330 u96 96),(R Z7781 u64 64),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1517,(R (R Z5429 u87 87) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2276 107),Z5851,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),(R Z6999 u58 58),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1004,(R Z4586 u96 96),Z1004,Z1004⟩,⟨Z1775,(R (R Z5545 u87 87) u96 96),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6326,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7217,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R Z7484 u58 58),(R u65 Z128 65)⟩,⟨Z1160,(R Z5255 u79 79),Z1160,Z1160⟩,⟨Z1984,(R Z5711 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6740,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3868,(R Z7703 u58 58),Z406⟩,⟨Z1403,(R Z5336 u87 87),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5782 u96 96) u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z6880 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z749 u16 16),(R Z4408 u87 87),Z7797,(R Z749 u16 16)⟩,⟨Z1574,(R Z5467 u96 96),Z1574,Z1574⟩,⟨(R u109 Z2320 109),Z5988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,Z7023,Z3089,Z3089⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4656 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,(R Z5563 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6442 u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R Z7255 u58 58),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7401,(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),Z4718,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1877,(R (R Z5584 u87 87) u126 126),Z1877,Z1877⟩,⟨Z2628,Z6584,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R Z7560 u64 64),(R u65 Z225 65)⟩,⟨Z1254,(R (R (R Z5275 u79 79) u96 96) u126 126),Z1254,Z1254⟩,⟨Z2028,Z5735,Z2028,Z2028⟩,⟨Z2770,Z6801,Z2770,Z2770⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4212 u79 79),(R Z7739 u58 58),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1448,(R Z5381 u96 96),Z1448,Z1448⟩,⟨(R u43 Z2223 43),(R Z5805 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),Z6938,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z936,(R Z4516 u96 96),(R (R Z7842 u58 58) u64 64),Z936⟩,⟨Z1611,(R Z5494 u112 112),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6099 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3117 45),Z7139,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,Z7440,(R u1 Z40 1)⟩,⟨Z1114,(R Z5205 u79 79),Z1114,Z1114⟩,⟨Z1913,(R (R Z5667 u96 96) u112 112),Z1913,Z1913⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z291 78),Z3767,Z7601,(R u78 Z291 78)⟩,⟨(R u26 Z1315 26),(R (R Z5293 u79 79) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2054,(R Z5754 u96 96),Z2054,Z2054⟩,⟨Z2808,(R Z6838 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4252 u79 79),(R Z7764 u58 58),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1499,(R Z5411 u112 112),Z1499,Z1499⟩,⟨(R u107 Z2240 107),(R (R Z5830 u112 112) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z6967,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u24 Z990 24),(R Z4564 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1731,(R (R Z5532 u87 87) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R Z7170 u58 58),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z7459 u58 58),Z87⟩,⟨Z1146,(R (R Z5227 u79 79) u87 87),Z1146,Z1146⟩,⟨Z1966,(R Z5696 u126 126),Z1966,Z1966⟩,⟨Z2679,Z6720,Z2679,Z2679⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3825,(R Z7629 u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨Z1383,(R Z5309 u79 79),Z1383,Z1383⟩,⟨Z2076,(R Z5770 u96 96),Z2076,Z2076⟩,⟨(R Z2838 u87 87),Z6858,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4358,(R Z7785 u58 58),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1523,Z5447,Z1523,Z1523⟩,⟨(R u45 Z2300 45),Z5859,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3061,Z7004,Z3061,Z3061⟩⟩,⟨⟨(R u24 Z1008 24),Z4608,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1781,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6334,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3262,(R Z7225 u58 58),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3652,(R Z7500 u64 64),(R u8 Z148 8)⟩,⟨(R u24 Z1203 24),(R Z5259 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1988,(R (R Z5715 u96 96) u126 126),Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z6751,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7710 u58 58),(R u65 Z446 65)⟩,⟨Z1409,(R Z5353 u96 96),Z1409,Z1409⟩,⟨(R Z2178 u58 58),(R (R Z5786 u96 96) u126 126),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z2872,Z6892,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4414 u87 87) u126 126),(R Z7806 u58 58),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,(R (R Z5471 u96 96) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z7032 u58 58),Z3093,Z3093⟩⟩,⟨⟨Z1042,Z4672,Z1042,Z1042⟩,⟨Z1851,(R (R Z5567 u87 87) u112 112),Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7412,(R u65 Z26 65)⟩,⟨Z1102,Z4728,Z1102,Z1102⟩,⟨Z1881,Z5654,Z1881,Z1881⟩,⟨Z2647,(R Z6594 u58 58),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7578,(R u65 Z232 65)⟩,⟨Z1292,(R Z5279 u79 79),Z1292,Z1292⟩,⟨Z2038,Z5739,Z2038,Z2038⟩,⟨Z2779,Z6811,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4220 u79 79),Z7749,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1466,(R Z5392 u112 112),Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R Z5812 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,(R Z6944 u58 58),Z2975,Z2975⟩⟩,⟨⟨Z959,Z4538,(R (R Z7848 u58 58) u64 64),Z959⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z5507,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R Z2456 u64 64),Z6134,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R Z7143 u58 58),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z7447,(R u1 Z44 1)⟩,⟨Z1128,(R Z5210 u79 79),Z1128,Z1128⟩,⟨(R u109 Z1930 109),(R Z5671 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,(R Z6670 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z302 8),Z3794,Z7606,(R u8 Z302 8)⟩,⟨(R u26 Z1324 26),(R Z5297 u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2058 8),(R Z5758 u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2812,Z6844,Z2812,Z2812⟩⟩,⟨⟨(R u45 Z638 45),(R Z4276 u96 96),Z7772,(R u45 Z638 45)⟩,⟨Z1506,(R (R Z5421 u87 87) u96 96),Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R Z5841 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z6987,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4572 u96 96) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1754,(R (R Z5537 u87 87) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6232 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,Z7193,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R Z7466 u58 58),(R u1 Z102 1)⟩,⟨(R u24 Z1151 24),(R (R Z5232 u79 79) u87 87),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1972,(R Z5703 u126 126),Z1972,Z1972⟩,⟨(R u49 Z2687 49),Z6725,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3858,Z7689,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1390,(R Z5317 u96 96),Z1390,Z1390⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z5774 u96 96) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u24 Z2844 24),Z6869,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4384 u87 87) u96 96),(R Z7789 u58 58),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u26 Z1530 26),Z5453,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2311 45),(R (R Z5868 u112 112) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3077 u64 64),(R Z7008 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1023,Z4618,Z1023,Z1023⟩,⟨(R u43 Z1792 43),(R Z5555 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R Z6348 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7240,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3672,(R Z7530 u64 64),(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5263 u79 79) u112 112),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1992,Z5721,Z1992,Z1992⟩,⟨Z2742,(R Z6762 u58 58),Z2742,Z2742⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3882,Z7723,(R (R Z481 u12 12) u14 14)⟩,⟨Z1413,(R Z5363 u96 96),Z1413,Z1413⟩,⟨Z2201,(R Z5791 u112 112),Z2201,Z2201⟩,⟨Z2880,(R Z6900 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R (R Z7817 u58 58) u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,Z5475,Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6028 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z7076,Z3098,Z3098⟩⟩,⟨⟨Z1067,Z4682,Z1067,Z1067⟩,⟨Z1859,(R Z5571 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3375,(R Z7270 u58 58),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7283,(R u1 Z8 1)⟩,⟨(R Z1090 u87 87),Z4692,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1867,(R Z5576 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z6562 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3682,Z7535,(R Z190 u72 72)⟩,⟨(R u24 Z1216 24),(R (R Z5268 u79 79) u96 96),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2017,(R Z5727 u112 112),Z2017,Z2017⟩,⟨Z2754,Z6787,Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4192 u79 79),(R Z7729 u64 64),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1422,(R Z5374 u96 96),Z1422,Z1422⟩,⟨(R u43 Z2210 43),(R Z5797 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2890 u88 88),Z6913,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z922,Z4490,(R Z7828 u58 58),Z922⟩,⟨Z1587,Z5485,Z1587,Z1587⟩,⟨(R u45 Z2335 45),Z6066,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3103,Z7098,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7419,(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),(R Z5197 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1886,Z5660,Z1886,Z1886⟩,⟨Z2652,(R Z6600 u64 64),Z2652,Z2652⟩⟩,⟨⟨Z247,Z3759,Z7592,Z247⟩,⟨(R Z1305 u90 90),(R Z5284 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2047,(R Z5744 u112 112),Z2047,Z2047⟩,⟨(R Z2785 u126 126),Z6830,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4238 u79 79),(R Z7757 u58 58),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1481,Z5399,Z1481,Z1481⟩,⟨(R u107 Z2233 107),(R Z5818 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u90 90),Z6956,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z982,(R Z4548 u126 126),Z982,Z982⟩,⟨(R u24 Z1636 24),(R Z5525 u87 87),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2490 49),Z6160,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3179 u58 58) u64 64),Z7158,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7452 u64 64),(R u65 Z65 65)⟩,⟨Z1139,(R Z5219 u79 79),Z1139,Z1139⟩,⟨Z1949,(R Z5685 u126 126),Z1949,Z1949⟩,⟨Z2672,(R Z6698 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z320,Z3811,Z7614,Z320⟩,⟨Z1362,(R Z5302 u79 79),Z1362,Z1362⟩,⟨Z2063,(R (R Z5763 u96 96) u112 112),Z2063,Z2063⟩,⟨Z2821,Z6851,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),(R Z4316 u87 87),Z7778,(R u109 Z664 109)⟩,⟨Z1514,(R (R Z5426 u87 87) u112 112),Z1514,Z1514⟩,⟨(R u107 Z2270 107),(R Z5848 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z6995,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4582 u96 96) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1771,(R (R Z5542 u87 87) u96 96),Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z6314,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3246,(R Z7200 u58 58),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R Z7477 u58 58),(R u65 Z125 65)⟩,⟨(R u24 Z1156 24),(R Z5249 u79 79),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1981,(R Z5708 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3863,Z7697,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1397,(R Z5333 u87 87),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5779 u96 96) u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2856 24),Z6874,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4403 u87 87) u112 112),(R Z7794 u58 58),(R Z746 u16 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5464 u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,Z7016,Z3083,Z3083⟩⟩,⟨⟨Z1031,(R Z4644 u126 126),Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z5560 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3318,Z7248,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R Z7288 u58 58),(R u65 Z19 65)⟩,⟨Z1095,(R Z4708 u112 112),Z1095,Z1095⟩,⟨Z1874,(R (R Z5580 u87 87) u112 112),Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3707,(R Z7551 u64 64),(R u1 Z211 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2022,Z5732,Z2022,Z2022⟩,⟨Z2760,Z6796,Z2760,Z2760⟩⟩,⟨⟨(R u43 Z525 43),(R Z4206 u79 79),Z7735,(R u43 Z525 43)⟩,⟨Z1431,(R Z5378 u96 96),Z1431,Z1431⟩,⟨(R u43 Z2218 43),Z5801,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),Z6935,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z932,(R Z4506 u126 126),(R Z7838 u58 58),Z932⟩,⟨Z1591,Z5491,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6094 u58 58),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3111 45),Z7132,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7435,(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),(R Z5202 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1890,(R Z5664 u96 96),Z1890,Z1890⟩,⟨Z2660,(R Z6624 u58 58),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z281 78),Z3763,Z7598,(R u78 Z281 78)⟩,⟨(R u26 Z1310 26),(R Z5289 u79 79),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2051,Z5749,Z2051,Z2051⟩,⟨Z2796,Z6835,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4246 u79 79) u126 126),(R Z7761 u58 58),(R u76 Z607 76)⟩,⟨Z1494,(R Z5408 u112 112),Z1494,Z1494⟩,⟨(R u107 Z2237 107),Z5822,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3002 43),Z6962,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z986,(R Z4556 u96 96),Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5529 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z6174,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3183 u58 58),(R Z7165 u58 58),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,Z7456,(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R Z5224 u79 79) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R Z5691 u126 126),Z1962,Z1962⟩,⟨Z2676,(R (R Z6712 u58 58) u64 64),Z2676,Z2676⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3818,(R Z7622 u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R (R Z5306 u79 79) u112 112),Z1371,Z1371⟩,⟨(R u8 Z2067 8),(R Z5767 u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2835 u87 87),(R Z6855 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4331 u96 96),Z7782,(R u78 Z702 78)⟩,⟨Z1518,(R Z5430 u87 87),Z1518,Z1518⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5852 u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3045 107),(R Z7000 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1005,(R Z4587 u96 96),Z1005,Z1005⟩,⟨Z1778,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1778,Z1778⟩,⟨Z2522,Z6328,Z2522,Z2522⟩,⟨Z3258,Z7220,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z7485 u64 64),(R u65 Z130 65)⟩,⟨Z1161,(R (R Z5256 u79 79) u126 126),Z1161,Z1161⟩,⟨Z1985,(R (R Z5712 u96 96) u112 112),Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6742,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7704 u64 64),(R u1 Z408 1)⟩,⟨Z1404,(R Z5337 u87 87),Z1404,Z1404⟩,⟨Z2155,(R Z5783 u96 96),Z2155,Z2155⟩,⟨Z2868,(R (R Z6883 u58 58) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z750,(R Z4410 u87 87),Z7798,Z750⟩,⟨Z1575,(R (R Z5468 u96 96) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z5994,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3090,(R Z7025 u58 58),Z3090,Z3090⟩⟩,⟨⟨(R Z1038 u88 88),Z4664,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,(R (R Z5564 u87 87) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R Z6446 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R Z7256 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7402,(R u65 Z23 65)⟩,⟨(R u24 Z1099 24),(R Z4722 u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1878,(R Z5585 u87 87),Z1878,Z1878⟩,⟨Z2636,Z6586,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7562 u58 58),(R u65 Z226 65)⟩,⟨(R u26 Z1255 26),(R (R Z5276 u79 79) u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z5736 u126 126),Z2029,Z2029⟩,⟨Z2772,(R Z6805 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4214 u79 79) u96 96),(R Z7740 u64 64),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u76 Z1449 76),Z5382,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2224 43),Z5806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z6939,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z4524,(R Z7844 u58 58),Z941⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z5495,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6100 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3119 45),Z7140,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R Z7442 u58 58),(R u1 Z41 1)⟩,⟨Z1115,(R (R Z5206 u79 79) u126 126),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z5668 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R Z6652 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z293 78),Z3769,Z7602,(R u78 Z293 78)⟩,⟨(R u26 Z1318 26),(R Z5294 u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2055,(R Z5755 u96 96),Z2055,Z2055⟩,⟨Z2809,Z6839,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z615 76),(R Z4258 u87 87),(R Z7765 u64 64),(R u76 Z615 76)⟩,⟨Z1500,(R Z5417 u126 126),Z1500,Z1500⟩,⟨(R u107 Z2241 107),(R Z5837 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3011 43),(R Z6969 u58 58),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z992,(R Z4566 u96 96),Z992,Z992⟩,⟨Z1742,(R Z5534 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7172 u58 58) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7460 u64 64),Z88⟩,⟨(R Z1147 u88 88),(R (R Z5229 u79 79) u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,Z5697,Z1967,Z1967⟩,⟨Z2680,Z6721,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z354 8),Z3829,(R Z7630 u58 58),(R u8 Z354 8)⟩,⟨Z1387,(R (R Z5310 u79 79) u126 126),Z1387,Z1387⟩,⟨Z2078,(R Z5771 u96 96),Z2078,Z2078⟩,⟨(R Z2839 u87 87),(R Z6862 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4376 u87 87),(R Z7786 u64 64),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u26 Z1524 26),Z5448,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2301 45),(R Z5860 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7005,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z1017,Z4612,Z1017,Z1017⟩,⟨Z1782,(R (R Z5550 u87 87) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6336,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3263,(R Z7226 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3654,(R Z7521 u64 64),(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5260 u79 79),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1989,(R Z5716 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z6755,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7711 u64 64),(R u65 Z449 65)⟩,⟨Z1410,Z5356,Z1410,Z1410⟩,⟨Z2195,(R Z5787 u96 96),Z2195,Z2195⟩,⟨Z2874,Z6893,Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4415 u87 87) u126 126),(R Z7807 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,(R Z5472 u96 96),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z6010,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3094,(R Z7033 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z1063,(R Z4676 u112 112),Z1063,Z1063⟩,⟨Z1853,(R Z5568 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2577 49),(R Z6526 u58 58),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7413,(R u65 Z27 65)⟩,⟨Z1103,(R Z4730 u126 126),Z1103,Z1103⟩,⟨Z1882,Z5655,Z1882,Z1882⟩,⟨Z2648,(R Z6596 u58 58),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z233 65),Z3737,Z7584,(R u65 Z233 65)⟩,⟨Z1293,(R (R Z5280 u79 79) u112 112),Z1293,Z1293⟩,⟨Z2041,Z5740,Z2041,Z2041⟩,⟨(R Z2781 u126 126),Z6812,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4224 u79 79),Z7750,(R u76 Z594 76)⟩,⟨Z1467,Z5393,Z1467,Z1467⟩,⟨(R u107 Z2228 107),Z5813,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,(R Z6945 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z960,Z4540,(R Z7850 u64 64),Z960⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z5508 u126 126),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R Z2457 u16 16),Z6136,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3147 109),(R Z7144 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,Z7448,(R u1 Z45 1)⟩,⟨Z1129,(R Z5211 u79 79),Z1129,Z1129⟩,⟨(R u109 Z1931 109),(R Z5675 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,(R Z6672 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z305 8),Z3795,(R Z7610 u58 58),(R u8 Z305 8)⟩,⟨(R (R u26 Z1329 26) u58 58),(R (R Z5298 u79 79) u112 112),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u8 Z2059 8),(R (R Z5759 u96 96) u126 126),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,(R Z6846 u58 58),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4280,Z7773,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,(R Z5422 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z5842,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),Z6988,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u24 Z996 24),(R Z4574 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1755,(R Z5538 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6296,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3238,Z7194,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7467 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1152 24),(R (R (R Z5233 u79 79) u87 87) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1973,Z5704,Z1973,Z1973⟩,⟨(R u49 Z2688 49),(R Z6729 u58 58),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3859,Z7691,(R u8 Z360 8)⟩,⟨Z1391,(R Z5328 u87 87),Z1391,Z1391⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5775 u96 96),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2846,Z6870,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z714 78),(R Z4388 u87 87),(R Z7790 u64 64),(R u78 Z714 78)⟩,⟨(R u26 Z1532 26),(R Z5454 u96 96),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2312 45),(R Z5869 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3078 u58 58) u64 64),Z7010,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z1024,Z4620,Z1024,Z1024⟩,⟨(R u107 Z1815 107),(R Z5556 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7242,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z177,Z3675,Z7531,Z177⟩,⟨(R u24 Z1210 24),(R Z5264 u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1993,Z5722,Z1993,Z1993⟩,⟨Z2748,(R Z6763 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3883,Z7724,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u26 Z1414 26),Z5365,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2202,Z5792,Z2202,Z2202⟩,⟨Z2883,Z6902,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4474 u96 96),(R Z7821 u58 58),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R Z5476 u112 112),Z1583,Z1583⟩,⟨(R u45 Z2330 45),Z6042,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3099,(R Z7080 u58 58),Z3099,Z3099⟩⟩,⟨⟨Z1076,Z4684,Z1076,Z1076⟩,⟨Z1862,(R (R Z5572 u87 87) u112 112),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6540,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3378,(R Z7271 u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7284,(R u1 Z9 1)⟩,⟨(R Z1091 u87 87),(R Z4696 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,(R (R Z5577 u87 87) u112 112),Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R Z6568 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3683,Z7536,Z194⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5269 u79 79) u96 96),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2018,Z5729,Z2018,Z2018⟩,⟨Z2756,Z6788,Z2756,Z2756⟩⟩,⟨⟨(R u76 Z500 76),(R Z4196 u79 79),(R (R Z7732 u58 58) u64 64),(R u76 Z500 76)⟩,⟨(R u26 Z1424 26),(R Z5375 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2212 43),Z5798,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u88 88),(R Z6915 u58 58),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z925,Z4492,(R Z7829 u64 64),Z925⟩,⟨Z1588,Z5487,Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3104,Z7101,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7421 u58 58),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),(R (R Z5198 u79 79) u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1887,(R Z5661 u126 126),Z1887,Z1887⟩,⟨Z2653,Z6608,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z251 8),Z3760,Z7593,(R u8 Z251 8)⟩,⟨Z1306,(R Z5285 u79 79),Z1306,Z1306⟩,⟨Z2048,(R (R Z5745 u112 112) u126 126),Z2048,Z2048⟩,⟨(R Z2786 u126 126),Z6832,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4240 u79 79),(R Z7758 u64 64),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1489,(R Z5401 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z5819,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6958 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z983 u87 87),Z4550,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5526 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6162 u58 58),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3180 u58 58) u64 64),Z7159,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7453,(R u65 Z66 65)⟩,⟨Z1140,(R (R Z5220 u79 79) u126 126),Z1140,Z1140⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨Z2673,(R Z6700 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z326,Z3813,(R Z7617 u64 64),Z326⟩,⟨Z1365,(R (R Z5303 u79 79) u112 112),Z1365,Z1365⟩,⟨(R u8 Z2064 8),(R Z5764 u96 96),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2827,Z6852,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4322,Z7779,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1515,(R Z5427 u87 87),Z1515,Z1515⟩,⟨(R u107 Z2271 107),Z5849,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),Z6996,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4584 u96 96) u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1772,(R (R Z5543 u87 87) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6316,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3250,(R Z7201 u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7478 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1157 24),(R Z5252 u79 79),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1982,(R Z5709 u96 96),Z1982,Z1982⟩,⟨(R u113 Z2712 113),Z6737,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3864,Z7699,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1399,(R Z5334 u87 87),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5780 u96 96) u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2859 24),(R Z6877 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4404 u87 87) u112 112),(R Z7795 u64 64),(R Z747 u16 16)⟩,⟨Z1572,(R Z5465 u96 96),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z5970,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3085,(R Z7021 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z1035,Z4648,Z1035,Z1035⟩,⟨(R u107 Z1830 107),(R (R Z5561 u87 87) u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z7289 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1096 24),(R Z4714 u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1875,(R Z5581 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6580,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,Z7554,(R u1 Z213 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5273 u79 79) u96 96),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2025,(R Z5733 u112 112),Z2025,Z2025⟩,⟨Z2763,Z6797,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z531 43),(R Z4208 u79 79),Z7736,(R u43 Z531 43)⟩,⟨(R Z1438 u12 12),(R Z5379 u96 96),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u43 Z2221 43),(R Z5802 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),Z6936,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z933 u90 90),Z4510,(R Z7839 u64 64),(R Z933 u90 90)⟩,⟨Z1592,(R Z5492 u126 126),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6097 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3113 45),Z7133,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,Z7436,(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5203 u79 79) u112 112),Z1112,Z1112⟩,⟨(R u45 Z1892 45),(R Z5665 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R Z6628 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z282 78),Z3764,Z7599,(R u78 Z282 78)⟩,⟨(R u26 Z1312 26),(R (R Z5290 u79 79) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2052,(R Z5750 u126 126),Z2052,Z2052⟩,⟨Z2797,Z6836,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4248 u79 79) u126 126),(R Z7762 u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1497,(R Z5409 u112 112),Z1497,Z1497⟩,⟨(R u107 Z2238 107),(R Z5826 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z6964,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4560 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5530 u87 87) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7166 u64 64),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7457,(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5225 u79 79) u87 87) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,Z5692,Z1964,Z1964⟩,⟨Z2677,Z6713,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3820,Z7623,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1374,(R Z5307 u79 79),Z1374,Z1374⟩,⟨(R u8 Z2068 8),(R Z5768 u96 96),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2836 u87 87),Z6856,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4332 u96 96),Z7783,(R u78 Z703 78)⟩,⟨Z1519,(R Z5444 u96 96),Z1519,Z1519⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5854 u112 112),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3047,Z7002,Z3047,Z3047⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4588 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1779,(R (R Z5547 u87 87) u96 96),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6330,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3260,Z7222,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R (R Z7488 u58 58) u64 64),Z139⟩,⟨Z1164,(R Z5257 u79 79),Z1164,Z1164⟩,⟨Z1986,(R Z5713 u96 96),Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6743,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,Z7706,(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5338 u87 87) u126 126),Z1407,Z1407⟩,⟨(R Z2176 u58 58),(R (R Z5784 u96 96) u126 126),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z2869,Z6888,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4412 u87 87),(R Z7801 u58 58),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1576,(R Z5469 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z5996,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3091,(R Z7026 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4666 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1849,(R Z5565 u87 87),Z1849,Z1849⟩,⟨Z2574,(R Z6448 u64 64),Z2574,Z2574⟩,⟨Z3326,Z7257,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7403,(R u65 Z24 65)⟩,⟨Z1100,(R Z4724 u126 126),Z1100,Z1100⟩,⟨Z1879,(R (R Z5586 u87 87) u126 126),Z1879,Z1879⟩,⟨Z2645,Z6588,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7563 u64 64),(R u65 Z227 65)⟩,⟨(R u26 Z1258 26),(R Z5277 u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2032,Z5737,Z2032,Z2032⟩,⟨Z2773,Z6807,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4216 u79 79) u96 96),Z7745,(R u107 Z554 107)⟩,⟨(R u76 Z1459 76),(R Z5385 u112 112),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2225 43),(R Z5807 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z6940,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z957,Z4530,(R Z7845 u64 64),Z957⟩,⟨(R (R Z1620 u87 87) u96 96),Z5498,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6110,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3121 45),Z7141,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R Z7443 u64 64),(R u1 Z42 1)⟩,⟨Z1126,(R Z5207 u79 79),Z1126,Z1126⟩,⟨(R u109 Z1924 109),(R Z5669 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u72 72),Z3774,(R Z7603 u58 58),(R Z296 u72 72)⟩,⟨(R u26 Z1319 26),(R Z5295 u79 79),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2056 8),(R (R Z5756 u96 96) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2810,Z6842,Z2810,Z2810⟩⟩,⟨⟨Z618,Z4268,(R (R Z7768 u58 58) u64 64),Z618⟩,⟨Z1501,(R Z5419 u87 87),Z1501,Z1501⟩,⟨Z2242,Z5839,Z2242,Z2242⟩,⟨(R u43 Z3015 43),(R Z6970 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z993,(R Z4568 u96 96),Z993,Z993⟩,⟨Z1745,(R Z5535 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7463,(R u1 Z91 1)⟩,⟨(R u24 Z1149 24),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1969,(R Z5701 u112 112),Z1969,Z1969⟩,⟨Z2681,Z6722,Z2681,Z2681⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3830,(R (R Z7632 u58 58) u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1388,(R (R Z5312 u79 79) u126 126),Z1388,Z1388⟩,⟨Z2081,(R (R Z5772 u96 96) u126 126),Z2081,Z2081⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4378 u87 87),Z7787,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u26 Z1526 26),Z5450,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2309 45),(R Z5862 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7006,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z1018,(R Z4614 u126 126),Z1018,Z1018⟩,⟨Z1784,(R Z5552 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z6342 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3295,Z7238,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3656,Z7525,(R Z165 u12 12)⟩,⟨(R u24 Z1206 24),(R Z5261 u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1990,Z5718,Z1990,Z1990⟩,⟨Z2731,Z6758,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3880,(R Z7721 u58 58),Z455⟩,⟨Z1411,Z5360,Z1411,Z1411⟩,⟨Z2197,(R (R Z5788 u96 96) u126 126),Z2197,Z2197⟩,⟨Z2877,Z6895,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4416 u87 87) u126 126),(R Z7813 u58 58),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,Z5473,Z1580,Z1580⟩,⟨(R u109 Z2326 109),Z6012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3095,(R (R Z7036 u58 58) u64 64),Z3095,Z3095⟩⟩,⟨⟨Z1064,Z4678,Z1064,Z1064⟩,⟨Z1856,(R Z5569 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6532 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3372,(R Z7263 u58 58),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7414,(R u65 Z28 65)⟩,⟨Z1104,(R Z4732 u126 126),Z1104,Z1104⟩,⟨Z1883,Z5656,Z1883,Z1883⟩,⟨Z2649,(R Z6597 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R Z7586 u58 58),(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),(R Z5281 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2043,(R Z5741 u126 126),Z2043,Z2043⟩,⟨(R Z2782 u126 126),Z6813,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4228 u79 79),(R Z7753 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1468,Z5394,Z1468,Z1468⟩,⟨(R u107 Z2229 107),(R Z5814 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2993 u126 126),Z6949,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z970,Z4542,(R (R Z7851 u58 58) u64 64),Z970⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z5521 u87 87),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6140,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3150 109),Z7146,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,Z7449,(R u65 Z62 65)⟩,⟨Z1130,(R (R Z5212 u79 79) u96 96),Z1130,Z1130⟩,⟨Z1939,Z5677,Z1939,Z1939⟩,⟨Z2669,(R Z6686 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z308 8),Z3799,(R Z7611 u64 64),(R u8 Z308 8)⟩,⟨(R (R u26 Z1330 26) u58 58),(R Z5299 u79 79),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2060,(R Z5760 u96 96),Z2060,Z2060⟩,⟨Z2816,(R Z6847 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4296 u112 112),(R Z7775 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1509,(R Z5423 u87 87),Z1509,Z1509⟩,⟨(R u43 Z2247 43),(R Z5843 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R Z6990 u58 58),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z998,(R Z4576 u96 96),Z998,Z998⟩,⟨Z1756,(R Z5539 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6298,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3239,Z7195,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7474,(R u65 Z115 65)⟩,⟨(R u24 Z1153 24),(R (R Z5234 u79 79) u87 87),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1975,(R Z5705 u126 126),Z1975,Z1975⟩,⟨(R u49 Z2692 49),(R Z6730 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3860,Z7693,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1392,(R Z5329 u87 87),Z1392,Z1392⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5776 u96 96),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u24 Z2847 24),Z6871,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4392 u87 87),Z7791,(R u78 Z715 78)⟩,⟨Z1534,Z5457,Z1534,Z1534⟩,⟨(R u109 Z2313 109),Z5870,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,Z7011,Z3079,Z3079⟩⟩,⟨⟨Z1025,(R Z4632 u112 112),Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R (R Z5557 u87 87) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7244,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3677,Z7532,(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5265 u79 79),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1994,(R Z5723 u126 126),Z1994,Z1994⟩,⟨Z2749,Z6779,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z489 76),Z3884,(R Z7726 u64 64),(R u76 Z489 76)⟩,⟨(R u26 Z1415 26),Z5366,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2203,Z5793,Z2203,Z2203⟩,⟨Z2887,Z6904,Z2887,Z2887⟩⟩,⟨⟨Z883,(R Z4476 u96 96),(R Z7822 u64 64),Z883⟩,⟨Z1584,(R Z5479 u126 126),Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6044,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3100,Z7086,Z3100,Z3100⟩⟩,⟨⟨Z1077,(R Z4686 u126 126),Z1077,Z1077⟩,⟨Z1863,(R Z5573 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3380,Z7274,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37914 ok37914)
