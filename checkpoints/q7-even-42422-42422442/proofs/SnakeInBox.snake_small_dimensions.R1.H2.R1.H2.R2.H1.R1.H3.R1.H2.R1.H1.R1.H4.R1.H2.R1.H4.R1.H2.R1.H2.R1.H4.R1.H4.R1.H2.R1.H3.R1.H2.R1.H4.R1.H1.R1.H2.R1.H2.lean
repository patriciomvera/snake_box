import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s38836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329300565) (lf 9002749775282748817420) (lf 57349)) (node (lf 14832279693) (lf 864780748853870616) (lf 8560145027595900534826) (lf 14832279693)) (node (lf 16711622839) (lf 8264979109117012951084) (lf 16711622839) (lf 16711622839)) (node (lf 119311307415701) (lf 1062972117538930708) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 9740205143286557491204) (lf 1139548161054703836) (lf 7231862345302922264590) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 918844288233209928) (lf 1071964470836232252) (lf 10846928735012479320070)) (node (lf 69823216672815) (lf 1117009263874179118) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 1062965521945559082) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3359007) (lf 1062939682751217700) (lf 87420906365063)) (node (lf 33538393350157) (lf 7527172381168909221904) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 9298086860234290741312) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1099000917376532542) (lf 7315726437) (lf 7315726437))) (node (node (lf 1243039678253408260) (lf 3457359) (lf 7231952429390097743908) (lf 1243039678253408260)) (node (lf 1466419) (lf 1134990677437808664) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 1062965519663857672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389500973) (lf 792708305234821128) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1597575) (lf 9298276040563618513108) (lf 6567833600744187363340) (lf 1597575)) (node (lf 105014032031887) (lf 864785697394393132) (lf 7231952435987167510576) (lf 105014032031887)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 129757338665068) (lf 1827033) (lf 1827033))) (node (node (lf 2885787659) (lf 8389599329) (lf 7231916388498450808846) (lf 2885787659)) (node (lf 12416508041) (lf 116561319805012) (lf 9003074061943710777406) (lf 12416508041)) (node (lf 4362592317) (lf 9298023804341949300790) (lf 4362592317) (lf 4362592317)) (node (lf 1843421) (lf 950373882396278832) (lf 1843421) (lf 1843421))) (node (node (lf 44533509398543) (lf 3309863) (lf 855780696961564720) (lf 44533509398543)) (node (lf 130304007577741) (lf 9298275985030361579536) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 9298167929425630068808) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 1071986468652433516) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080563207) (lf 3539297) (lf 8707800041680603316260) (lf 2080563207)) (node (lf 12416606357) (lf 86869874688030) (lf 12416606357) (lf 12416606357)) (node (lf 44535523156041) (lf 1004399483322499084) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 7231979435594699227144) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630814725) (lf 113643491687329514818043960) (lf 8707691942095406694412) (lf 4630814725)) (node (lf 10805780625) (lf 123158389325870) (lf 8560226095687728234544) (lf 10805780625)) (node (lf 855786745484361882) (lf 864791188308672558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 1044957720103157796) (lf 8120901717) (lf 8120901717))) (node (node (lf 9887652990688889487364) (lf 3293443) (lf 8707718964792682594318) (lf 9887652990688889487364)) (node (lf 1044936279761125512) (lf 9297843639466133225488) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 565315) (lf 7822284280641524072506) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 1098994319501459506) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 97316511015049) (lf 3277107) (lf 129753110380604) (lf 97316511015049)) (node (lf 61026184060943) (lf 1116976278525034520) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 954876379156611150) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 639585917903945736) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988180) (lf 3375473) (lf 8707718977986822127654) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 9298023791147809767454) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 1099000914021089292) (lf 6510223433) (lf 6510223433)) (node (lf 909421) (lf 720654015100207116) (lf 909421) (lf 909421)))) (node (node (node (lf 9597689991) (lf 16980599019) (lf 8707745985290935238668) (lf 9597689991)) (node (lf 1400995) (lf 954870335869190202) (lf 7674701319752812838968) (lf 1400995)) (node (lf 35738356244527) (lf 1135012667535654958) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 1062972118746890278) (lf 14564270233) (lf 14564270233))) (node (node (lf 112711552835717) (lf 3375377) (lf 7010528441314304147476) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 1008885487811018768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 9298276008120105762874) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 129756532932668) (lf 1892581) (lf 1892581))) (node (node (lf 7674638247921714299016) (lf 3227973) (lf 6567806592340562624548) (lf 7674638247921714299016)) (node (lf 35737416622125) (lf 9150449835259330035736) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960662733) (lf 116009215262728) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742763) (lf 6272631650169745866760) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 3441023) (lf 8707664936990316838954) (lf 3959676955)) (node (lf 9076653869361651925142) (lf 837764092583591980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229322190992) (lf 936826793389326350) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 860209) (lf 738678309214519308) (lf 860209) (lf 860209))))) (node (node (node (node (lf 548871) (lf 139104933028083) (lf 7674593209172499939340) (lf 548871)) (node (lf 120957017735308) (lf 1134996726496591896) (lf 8560172049193664806954) (lf 120957017735308)) (node (lf 16711622839) (lf 7527136367765052981292) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 116009886548010) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187370119) (lf 115457101795695841518534718) (lf 747675607495917582) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 927853686511222860) (lf 1062977062656868412) (lf 88859811120685952352403462)) (node (lf 106115691405471) (lf 1135030259721961518) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1098994318964588586) (lf 1663131) (lf 1663131))) (node (node (lf 711647915559436422) (lf 3490079) (lf 792727003643379754) (lf 711647915559436422)) (node (lf 59927477723173) (lf 7600977371862391160848) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 9298113881832055013440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117))) (node (node (lf 14295408787) (lf 3473749) (lf 882795691481989156) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 7084324430306089467934) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858300559) (lf 950337596096102412) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639757) (lf 8560081958509419560968) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1597587) (lf 16712130803) (lf 7231916387398939181068) (lf 1597587)) (node (lf 8191210140627843104910) (lf 918841537910636588) (lf 936845484885508144) (lf 8191210140627843104910)) (node (lf 67624059232307) (lf 9298086849239174463532) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728711) (lf 1004396186398179364) (lf 1728711) (lf 1728711))) (node (node (lf 11476770955) (lf 8389402689) (lf 8781451897892126474254) (lf 11476770955)) (node (lf 11879620745) (lf 123156242088032) (lf 9003056050843736145988) (lf 11879620745)) (node (lf 4362575929) (lf 900819989488533558) (lf 4362575929) (lf 4362575929)) (node (lf 16980353229) (lf 1062965522348212272) (lf 16980353229) (lf 16980353229))) (node (node (lf 44533509398537) (lf 3244331) (lf 1044932980823097394) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 7084261376612771282968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 1135017065716875336) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 5239505895649074839560) (lf 1892455) (lf 1892455))) (node (node (lf 10268893319) (lf 3309923) (lf 765703200144965670) (lf 10268893319)) (node (lf 16443138197) (lf 8264961087021922041886) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412361) (lf 122604942229516) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 8781505937789120135176) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13221568645) (lf 1121531563521933528) (lf 882782497342455820) (lf 13221568645)) (node (lf 15100813457) (lf 8456093731) (lf 8707908134668730171440) (lf 15100813457)) (node (lf 1126002723126591642) (lf 100064014286894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 1071979317867429924) (lf 6510288921) (lf 6510288921))) (node (node (lf 9887797121270329483268) (lf 3178761) (lf 8560226076996030562318) (lf 9887797121270329483268)) (node (lf 32438747504683) (lf 9150296708473952649232) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 7600959380553625829434) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 950367285863284792) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114910844559503) (lf 3211577) (lf 1044942876427747396) (lf 114910844559503)) (node (lf 34637770743823) (lf 7084369463003828371480) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258185) (lf 8707502788712033533960) (lf 7047258185) (lf 7047258185))) (node (node (lf 88520954912905) (lf 3195253) (lf 6567833617236861780010) (lf 88520954912905)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 1004392886386851854) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449944145) (lf 6493893502061884063756) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 10134610055) (lf 1135045111048913082) (lf 8781695091172493295628) (lf 10134610055)) (node (lf 1315106069726666786) (lf 107214866989114) (lf 8560226100085774745656) (lf 1315106069726666786)) (node (lf 35738356211743) (lf 1008916274136809518) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 950357389318963242) (lf 761883) (lf 761883))) (node (node (lf 17043571204107) (lf 3522833) (lf 7674638249566820237332) (lf 17043571204107)) (node (lf 33538393350187) (lf 7084369458605781860368) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 7600959383852160712768) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 134154579509308) (lf 1876131) (lf 1876131))) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 7231889378995314442276) (lf 82814444134824463330082835)) (node (lf 4362477615) (lf 8265060162915189489688) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 950352988990685192) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603))) (node (node (lf 1532059) (lf 107212047761424) (lf 8560118005998136262698) (lf 1532059)) (node (lf 35737953558553) (lf 954857684640055340) (lf 35737953558553) (lf 35737953558553)) (node (lf 679955) (lf 1071972719321268238) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 1044923083876270092) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1106053) (lf 139104933028069) (lf 6789167508031340363788) (lf 1106053)) (node (lf 10551960965571011592206) (lf 878307491057238046) (lf 8707908131370195288106) (lf 10551960965571011592206)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 9003002017000365523092) (lf 122607895838776) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 10268778629) (lf 8523849793) (lf 6494019603950962294798) (lf 10268778629)) (node (lf 1035927981061849222) (lf 1117004870861127756) (lf 1099008059235991612) (lf 1035927981061849222)) (node (lf 105565935583414) (lf 138546921832494) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321741) (lf 1004403883784994864) (lf 6510321741) (lf 6510321741))) (node (node (lf 927828394321764486) (lf 3227941) (lf 882798996190953514) (lf 927828394321764486)) (node (lf 97318390292645) (lf 9150512881256066826256) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 1008911878103760960) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1071972723750453328) (lf 7852564517) (lf 7852564517))) (node (node (lf 14295441557) (lf 3391835) (lf 1071946878650122276) (lf 14295441557)) (node (lf 16308953267) (lf 774706005782396958) (lf 16308953267) (lf 16308953267)) (node (lf 113813078204559) (lf 122606285062156) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 7674674271766769500168) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1409359877) (lf 16577781943) (lf 8781442889593360089100) (lf 1409359877)) (node (lf 12953329823) (lf 1116999921515298860) (lf 1098975073886765104) (lf 12953329823)) (node (lf 94905178124557991190806554) (lf 954857687458938924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023647) (lf 950360687451242532) (lf 2023647) (lf 2023647))) (node (node (lf 13624270987) (lf 794689) (lf 855761998687207438) (lf 13624270987)) (node (lf 15637717129) (lf 1135043458626453624) (lf 9003074085033454960744) (lf 15637717129)) (node (lf 106115691389089) (lf 9150593966940080570422) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 1098994319367241776) (lf 778319) (lf 778319))) (node (node (lf 10035389090457605750796) (lf 3457327) (lf 936849888300892216) (lf 10035389090457605750796)) (node (lf 26941189349415) (lf 7084324427007554584600) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772278987) (lf 9298113888429124780108) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 630578718649188360) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546503) (lf 3260777) (lf 8707655927592038826022) (lf 10671546503)) (node (lf 16443023509) (lf 7084387480700872769566) (lf 16443023509) (lf 16443023509)) (node (lf 53331750412305) (lf 1004410478438940684) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438094895) (lf 9002893888271801679880) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 11074183301) (lf 1121531562716496056) (lf 1071933684510588940) (lf 11074183301)) (node (lf 123708011454609) (lf 878307492667850806) (lf 1062947375842558002) (lf 123708011454609)) (node (lf 68723839311917) (lf 1116994970222805038) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272277) (lf 950356289538883622) (lf 15101272277) (lf 15101272277))) (node (node (lf 13758472331) (lf 3326217) (lf 8781713106670514438158) (lf 13758472331)) (node (lf 90068884532266470469812234) (lf 7084324422609508073488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115943859833552900) (lf 9298077849736501100602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1071972722139840568) (lf 843877) (lf 843877))) (node (node (lf 97317584773261) (lf 3178813) (lf 1071971071261786192) (lf 97317584773261)) (node (lf 61027123585063) (lf 7379535382582227583000) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 1117009264277127252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016103) (lf 792721504474628104) (lf 16712016103) (lf 16712016103))) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 7231916403891613597738) (lf 6789122479188201341064)) (node (lf 135802505339063) (lf 9298113863140357341214) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858284177) (lf 950356287928270862) (lf 114912858284177) (lf 114912858284177)) (node (lf 7449747505) (lf 8707502790911056789516) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 7305658333200028598407) (lf 8389500989) (lf 792721504877281294) (lf 7305658333200028598407)) (node (lf 1417381) (lf 927848738507571264) (lf 9003074058645175894072) (lf 1417381)) (node (lf 69823350956063) (lf 1008918473160097838) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 122606955495466) (lf 1810643) (lf 1810643))) (node (node (lf 43432789811215) (lf 3227925) (lf 1044916484390223892) (lf 43432789811215)) (node (lf 24741897609229) (lf 9297978747454954586128) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 9298059838636526469184) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 950373883335802942) (lf 1892515) (lf 1892515))) (node (node (lf 12013756563) (lf 3539273) (lf 8781415881189735350308) (lf 12013756563)) (node (lf 3288702993) (lf 9150539907251877609496) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 950360685572194312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 6494019600652427411464) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627475) (lf 900827137522073616) (lf 882798990016872490) (lf 12550627475)) (node (lf 1405158271937331224) (lf 94566456082476) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728659) (lf 950352989795991572) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 16712114389) (lf 8560054939110678544396) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 1135014319085289502) (lf 801737494722134064) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 9150485875051465343020) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 116011631378500) (lf 974919) (lf 974919))) (node (node (lf 13490135177) (lf 1040481) (lf 8707628892800135020558) (lf 13490135177)) (node (lf 15637733541) (lf 1117005970372755534) (lf 8707800055974254477374) (lf 15637733541)) (node (lf 105015844192414) (lf 9297996782744185028662) (lf 105015844192414) (lf 105015844192414)) (node (lf 8389369933) (lf 1004407182319927344) (lf 8389369933) (lf 8389369933))) (node (node (lf 26939175854093) (lf 3162407) (lf 1071950180540858410) (lf 26939175854093)) (node (lf 130303739125925) (lf 954842294296150032) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 7600977402648716738632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1062977070374420584) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408773) (lf 3408225) (lf 7674728330355460833316) (lf 14295408773)) (node (lf 102816619585683) (lf 927828389891784734) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 1004393985764278284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 936823494652952584) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 2483134469) (lf 8121131065) (lf 7010591487311040937996) (lf 2483134469)) (node (lf 123705863954585) (lf 105564055535662) (lf 8781505959779352690736) (lf 123705863954585)) (node (lf 105015911211163) (lf 9298276000423524368428) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 1004407181514620964) (lf 2023575) (lf 2023575))) (node (node (lf 1155085) (lf 3219847) (lf 1062927584633257998) (lf 1155085)) (node (lf 15637880969) (lf 136352529105016) (lf 15637880969) (lf 15637880969)) (node (lf 106115624272048) (lf 1116992771602710582) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827023) (lf 950367285460631602) (lf 1827023) (lf 1827023))) (node (node (lf 88520417992845) (lf 3244337) (lf 104464342564924) (lf 88520417992845)) (node (lf 26941189316623) (lf 774702707247513624) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 1008918475173527628) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 8781280757807751200776) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3244397) (lf 936839987327369254) (lf 1253401)) (node (lf 1098979476094877844) (lf 7379562407478526738462) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 44535388905489) (lf 1062965519932293132) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040935630) (lf 9002947931467330224136) (lf 16040935630) (lf 16040935630)))) (node (node (node (lf 1006706695) (lf 8523833403) (lf 8560145011103226118156) (lf 1006706695)) (node (lf 352291) (lf 864793393975787578) (lf 1044936275599523896) (lf 352291)) (node (lf 1423205656064114732) (lf 927847081589604398) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101272265) (lf 1004407181648838694) (lf 15101272265) (lf 15101272265))) (node (node (lf 11611021453) (lf 3293453) (lf 738671706776043540) (lf 11611021453)) (node (lf 129205167022219) (lf 819734300642885648) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111478853765) (lf 954865384040333370) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 116011630624828) (lf 942183) (lf 942183))) (node (node (lf 114909770817673) (lf 3350935) (lf 1099005863165591656) (lf 114909770817673)) (node (lf 91277957880799342247591950) (lf 837753102030815256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1135030259856408672) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 936836692550746120) (lf 15638241481) (lf 15638241481))) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 8781442906086034505770) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 9298275992726942973982) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 1004403881503293454) (lf 123709085556881) (lf 123709085556881)) (node (lf 893009) (lf 6789068428839538032652) (lf 893009) (lf 893009)))) (node (node (node (lf 40133852209157) (lf 1139548161054703836) (lf 1071944681774759950) (lf 40133852209157)) (node (lf 11611185285) (lf 1116999922857476160) (lf 1071961172301299772) (lf 11611185285)) (node (lf 34638576082975) (lf 1117005965339246638) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827027) (lf 950373881993625642) (lf 1827027) (lf 1827027))) (node (node (lf 43433863667727) (lf 3408153) (lf 765702107344224292) (lf 43433863667727)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 9298077853035035983936) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 1062965523287736382) (lf 1990851) (lf 1990851))) (node (node (lf 46730922074117) (lf 3539277) (lf 8560081973902582349860) (lf 46730922074117)) (node (lf 11879686289) (lf 9298167903037351002136) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 950373879711924232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 7674611221371986198536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094669) (lf 89619862372368) (lf 1071950177185005610) (lf 10403094669)) (node (lf 1405189058732695576) (lf 9150404810258172526636) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 102762974726248130400632900) (lf 116008409333780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 7674584201973245181964) (lf 66528306159701) (lf 66528306159701)))))) (node (node (node (node (node (lf 90117) (lf 13724936103172250681444) (lf 6494001588452941152268) (lf 90117)) (node (lf 87971266199692) (lf 878307490654584856) (lf 8707718980185845383210) (lf 87971266199692)) (node (lf 12953526455) (lf 9150422824656682041388) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771093) (lf 116009483894820) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 9731907719) (lf 139104597410012) (lf 7674584203072756809742) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 927851487487967304) (lf 1044949469739221052) (lf 10847144912193109418018)) (node (lf 69823216672799) (lf 1135023662652096558) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 1062972119015325738) (lf 2056403) (lf 2056403))) (node (node (lf 113809185431687) (lf 3408159) (lf 765703206855852070) (lf 113809185431687)) (node (lf 59927477755949) (lf 7600959357463881646096) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 927847084810944576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 950373883738456132) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 3539279) (lf 7674674287159932289060) (lf 10268876947)) (node (lf 63225878437907) (lf 774706000413687838) (lf 63225878437907) (lf 63225878437907)) (node (lf 100949364644900102929465358) (lf 1062972116733624328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 7010555456314998652936) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1204363) (lf 2023543) (lf 6789194529629104635916) (lf 1204363)) (node (lf 105014031999119) (lf 864785690951942188) (lf 8707691961886615994416) (lf 105014031999119)) (node (lf 34638710399027) (lf 918828890439909420) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 130856850292846) (lf 1777863) (lf 1777863))) (node (node (lf 2885804043) (lf 8389599297) (lf 7674638246268285353998) (lf 2885804043)) (node (lf 15637880999) (lf 1117015865977405536) (lf 8560226106682844512324) (lf 15637880999)) (node (lf 35738356228145) (lf 864791192469504054) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 1004417077924724784) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175837705) (lf 3326247) (lf 882802294725836848) (lf 26939175837705)) (node (lf 130303739076749) (lf 1116971880881782800) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 1008916276150272072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 1099008065611399276) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691241495) (lf 3162467) (lf 8707908128071660404772) (lf 3691241495)) (node (lf 16443187379) (lf 6863008537417445982238) (lf 16443187379) (lf 16443187379)) (node (lf 53331750412365) (lf 950357387305697292) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 136905775554793) (lf 8781478918390379118604) (lf 9463472261)) (node (lf 12953329817) (lf 136350381572142) (lf 8707800048277673082928) (lf 12953329817)) (node (lf 1126004372998078634) (lf 1008906378532012078) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 1062965521542905892) (lf 5973385241) (lf 5973385241))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 8781505941087655018510) (lf 9887797105876965343236)) (node (lf 1044936280432230536) (lf 684626316653428752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1614019) (lf 9150449853951027707962) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 116010825252920) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114908697059465) (lf 3326259) (lf 130852622024764) (lf 114908697059465)) (node (lf 34637770743847) (lf 1134990677302951960) (lf 34637770743847) (lf 34637770743847)) (node (lf 59929625468997) (lf 9298167932724164952142) (lf 59929625468997) (lf 59929625468997)) (node (lf 9076870068535266164902) (lf 7010402333927667777544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560988168) (lf 3457393) (lf 7674728331454972461094) (lf 10330573028832560988168)) (node (lf 34638441930791) (lf 864777998329970718) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 950340894765252622) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976913) (lf 6051171644292049518604) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 10134560903) (lf 16980598971) (lf 8560226075896518934540) (lf 10134560903)) (node (lf 1466531) (lf 1008913531397734458) (lf 8707718987882426777656) (lf 1466531)) (node (lf 35738356244511) (lf 105561572507694) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 1071979318001647654) (lf 16711884953) (lf 16711884953))) (node (node (lf 13758734477) (lf 3408145) (lf 7674611227969055965204) (lf 13758734477)) (node (lf 1053944578863022218) (lf 1116971880478523408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 1116994970625966138) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 129757338239036) (lf 1925349) (lf 1925349))) (node (node (lf 7674638256168252833928) (lf 3260741) (lf 6789167521225479897124) (lf 7674638256168252833928)) (node (lf 26941189365777) (lf 9298023787849274884120) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510062301325) (lf 950349690455752712) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 738665109706276872) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302683) (lf 3473791) (lf 828755793951522858) (lf 1302683)) (node (lf 9076626847213796245654) (lf 864785690750468140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322158224) (lf 950373880114577422) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7047094321) (lf 765699906978791436) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 155659) (lf 16712114419) (lf 8781397853597086302220) (lf 155659)) (node (lf 120956615032972) (lf 1134990677303123992) (lf 8707746001783609655338) (lf 120956615032972)) (node (lf 136901614297241) (lf 7600923344060025405484) (lf 136901614297241) (lf 136901614297241)) (node (lf 8117540287063797563540) (lf 122606956314666) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13490004103) (lf 8523849849) (lf 7674593210272011567118) (lf 13490004103)) (node (lf 12282290311) (lf 954875282128011340) (lf 1071984262045827132) (lf 12282290311)) (node (lf 106115691372703) (lf 123153758814254) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 950357389721616432) (lf 2056347) (lf 2056347))) (node (node (lf 7600770206283894702214) (lf 3522847) (lf 801734202898137130) (lf 7600770206283894702214)) (node (lf 59926403915789) (lf 8265060158517142978576) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 954868682575216704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 1098994320709419076) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268876933) (lf 3424599) (lf 936838887815741476) (lf 10268876933)) (node (lf 11289920815357025861650) (lf 8264916051025648255006) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858267791) (lf 1004380791624548364) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 8707655911099364409352) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 7158066364012550996100) (lf 16712130791) (lf 7674638245168773726220) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 1008900885470511148) (lf 1044931877553012784) (lf 8191210140077751713934)) (node (lf 33539064422427) (lf 927836089694666796) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023635) (lf 950356289404665892) (lf 2023635) (lf 2023635))) (node (node (lf 13624254603) (lf 991329) (lf 7010591488410552565774) (lf 13624254603)) (node (lf 15637815461) (lf 123158389571680) (lf 8781713136357328388164) (lf 15637815461)) (node (lf 4362575921) (lf 9298077847537477845046) (lf 4362575921) (lf 4362575921)) (node (lf 1810637) (lf 1062972119417978928) (lf 1810637) (lf 1810637))) (node (node (lf 10035244958226898321416) (lf 3309867) (lf 101165807665208) (lf 10035244958226898321416)) (node (lf 1062946280693907596) (lf 7600770210677578252312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893214411) (lf 8265069198701746569292) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 720652915320127496) (lf 7449944167) (lf 7449944167))) (node (node (lf 12282175639) (lf 3342691) (lf 7010528451209908797478) (lf 12282175639)) (node (lf 12416491669) (lf 9150404802561591132190) (lf 12416491669) (lf 12416491669)) (node (lf 5436465225) (lf 950363984375562252) (lf 5436465225) (lf 5436465225)) (node (lf 8523735087) (lf 7674728314962298044424) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 10000375941) (lf 1121531563521933496) (lf 936825693676208140) (lf 10000375941)) (node (lf 15101075617) (lf 10939777070) (lf 8781695110963702595632) (lf 15101075617)) (node (lf 35738222026797) (lf 864793387331960878) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 1099000915631702052) (lf 8120901705) (lf 8120901705))) (node (node (lf 9731940491) (lf 3211529) (lf 8707800029585975410702) (lf 9731940491)) (node (lf 90067113590792198824411146) (lf 9297870661063897497616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734412161093) (lf 8265042167208377647162) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 950373882933149752) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 88520417976457) (lf 3277113) (lf 1062957274937262148) (lf 88520417976457)) (node (lf 61027123585067) (lf 7379517368183718068248) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 9298167936022699835476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032777) (lf 8781289765007005958152) (lf 8121032777) (lf 8121032777))) (node (node (lf 101715631349909) (lf 3228021) (lf 6789194546121779052586) (lf 101715631349909)) (node (lf 101717107957927) (lf 9150512888952648220702) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 1004393985898496014) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449944113) (lf 639588116927201292) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 11208351879) (lf 2072701) (lf 9003056020057410568204) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 8707800052675719594040) (lf 10773348923200854310916)) (node (lf 69823350956087) (lf 1117002666804314158) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 950360687853895722) (lf 614427) (lf 614427))) (node (node (lf 17043571204103) (lf 3391763) (lf 8707655917696434176020) (lf 17043571204103)) (node (lf 26941055131661) (lf 7600878292670588829712) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 7822320312737077985344) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 134155384815676) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3408201) (lf 7674611236765148987428) (lf 10134659219)) (node (lf 3288719377) (lf 9298077831044803428376) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 950356287525617672) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579283) (lf 878304191582781456) (lf 8707691958588081111082) (lf 10671579283)) (node (lf 66524816023607) (lf 1008900880973807660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 1071979316391034894) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1062937482385784844) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138821) (lf 139104933028053) (lf 765688906493804556) (lf 1138821)) (node (lf 10551960982613777399830) (lf 927828389891956766) (lf 8781695107665167712298) (lf 10551960982613777399830)) (node (lf 1515673) (lf 9298023798844391161900) (lf 1515673) (lf 1515673)) (node (lf 729159) (lf 14161281084) (lf 729159) (lf 729159))) (node (node (lf 13490004101) (lf 1040505) (lf 765690006005432334) (lf 13490004101)) (node (lf 11879637157) (lf 1135019269370642508) (lf 7674728344649111994430) (lf 11879637157)) (node (lf 864796144299327646) (lf 7084387493895012302902) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389402717) (lf 116010288382000) (lf 8389402717) (lf 8389402717))) (node (node (lf 927828394254614662) (lf 3260709) (lf 936842191719497770) (lf 927828394254614662)) (node (lf 97318390292621) (lf 9298086833846011674640) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 9298276011418640646208) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1071979320820219984) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220741) (lf 3539291) (lf 1098968476816998436) (lf 1220741)) (node (lf 12550824083) (lf 819741997224280094) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 950349690724188172) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 9002839845076273135624) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 1117028513516142774) (lf 9002803818478277361676) (lf 2483101701)) (node (lf 15100813471) (lf 1135014320024813612) (lf 7231979457584931782704) (lf 15100813471)) (node (lf 105015911276715) (lf 9150593961442522431532) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 116009483075620) (lf 1826967) (lf 1826967))) (node (node (lf 11476885643) (lf 3162371) (lf 882783596854083598) (lf 11476885643)) (node (lf 12416589961) (lf 136347898544163) (lf 12416589961) (lf 12416589961)) (node (lf 106115691323553) (lf 9298167919530025418806) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 1099000916437008432) (lf 1040479) (lf 1040479))) (node (node (lf 10035389090457605750792) (lf 3522863) (lf 1044936279357980728) (lf 10035389090457605750792)) (node (lf 26941189349391) (lf 7822194189957278826520) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 954875279644983372) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 7010393326728413020168) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282224791) (lf 3309929) (lf 7674674288259443916838) (lf 12282224791)) (node (lf 101167016476820) (lf 8264979101420431556638) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436465169) (lf 950373879980359692) (lf 5436465169) (lf 5436465169)) (node (lf 131407344877774) (lf 8560226073697495678984) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 13221666949) (lf 1121530463204868280) (lf 1098955282677465100) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 1008913531129298998) (lf 8707718984583891894322) (lf 8265006124671624741008)) (node (lf 1423172670715281452) (lf 1135009369000722478) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 1004399485067329574) (lf 14564368585) (lf 14564368585))) (node (node (lf 112711552835723) (lf 3178765) (lf 765699907515662356) (lf 112711552835723)) (node (lf 90068884532267569981440010) (lf 8264916043329066860560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111747322053) (lf 8265069188806141919290) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 1071979319209607224) (lf 876645) (lf 876645))) (node (node (lf 114909770817677) (lf 3195197) (lf 1098992669026058320) (lf 114909770817677)) (node (lf 61026049777679) (lf 8264979098121896673304) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 1135023662786642004) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 828750301493657608) (lf 15638257865) (lf 15638257865))) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 7674638261661448142890) (lf 7969822190145161576596)) (node (lf 105015642841255) (lf 9150593953745941037086) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573265) (lf 1004399483456716814) (lf 123709085573265) (lf 123709085573265)) (node (lf 893033) (lf 8781289767206029213708) (lf 893033) (lf 893033)))) (node (node (node (lf 1122313) (lf 68727329366077) (lf 828750301896310798) (lf 1122313)) (node (lf 15369347237) (lf 954868679756480547) (lf 936853181466918972) (lf 15369347237)) (node (lf 34638576148527) (lf 1117004865827602478) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810635) (lf 950363986388828202) (lf 1810635) (lf 1810635))) (node (node (lf 43433863553039) (lf 3277077) (lf 1062930883168141332) (lf 43433863553039)) (node (lf 59926403964965) (lf 819734305474789392) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 900825487046672448) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1004417078864248894) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 792723698397610020) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 9298113859841822457880) (lf 4362477585) (lf 4362477585)) (node (lf 8707800064226900869260) (lf 116007604027400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 765686707470549000) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 1008913528579162128) (lf 936842186350624810) (lf 12550627467)) (node (lf 1405189058732695606) (lf 7084369473998944649260) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1744981) (lf 950356288330924052) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 738667308729532428) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1138823) (lf 139104664461525) (lf 8707628891700623392780) (lf 1138823)) (node (lf 88521357615247) (lf 107212987940894) (lf 7674647272159237783600) (lf 88521357615247)) (node (lf 16711688377) (lf 900814491930394668) (lf 16711688377) (lf 16711688377)) (node (lf 581655) (lf 116012436684880) (lf 581655) (lf 581655))) (node (node (lf 7379382255801213173892) (lf 1040449) (lf 8781415869095107444750) (lf 7379382255801213173892)) (node (lf 12416589991) (lf 113262784921678) (lf 8707908142365311565886) (lf 12416589991)) (node (lf 1581121) (lf 837769594705231926) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 950367285326413872) (lf 15101305045) (lf 15101305045))) (node (node (lf 44531361898509) (lf 3211559) (lf 1098971778305130538) (lf 44531361898509)) (node (lf 130303739125901) (lf 9150593946049359642640) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 8265060189303468556360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 1071984269629177960) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 3440993) (lf 8560172045895129923620) (lf 2080579607)) (node (lf 133603213631667) (lf 1008893184392413214) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 950352989259120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 1044909887320457224) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630618117) (lf 66528306077753) (lf 7231952416195958210572) (lf 4630618117)) (node (lf 106113677910161) (lf 107215269134382) (lf 7674728336952530599984) (lf 106113677910161)) (node (lf 138001528610987) (lf 1116987274044571692) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 936838888017231908) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 42332338626571) (lf 3227907) (lf 1071934784022216718) (lf 42332338626571)) (node (lf 828759099600830600) (lf 138551552360572) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 106115624272032) (lf 1135007170112225334) (lf 106115624272032) (lf 106115624272032)) (node (lf 1826975) (lf 1044951123972915250) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015053) (lf 3162419) (lf 107762877497404) (lf 97316511015053)) (node (lf 61026184060967) (lf 864774695634190360) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 9298276018015710412876) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 720654014831771656) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759285257) (lf 3309933) (lf 1044926379994873894) (lf 31337759285257)) (node (lf 134152365310100) (lf 7822284265248361283614) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510223437) (lf 1062972117002059788) (lf 6510223437) (lf 6510223437)) (node (lf 16040902862) (lf 8707908112678497615880) (lf 16040902862) (lf 16040902862)))) (node (node (node (lf 2617319431) (lf 8255332411) (lf 8707718963693170966540) (lf 2617319431)) (node (lf 417827) (lf 878307492936286266) (lf 1062950674377441336) (lf 417827)) (node (lf 1423205656265465900) (lf 954868679756480558) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16711950553) (lf 950367284655325222) (lf 16711950553) (lf 16711950553))) (node (node (lf 13758505101) (lf 3326221) (lf 7674584206371291693076) (lf 13758505101)) (node (lf 837764100167843978) (lf 837748699420803088) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377247941) (lf 9150593969139103825978) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 116012436029500) (lf 942187) (lf 942187))) (node (node (lf 114910844690577) (lf 3547567) (lf 1099008062188847212) (lf 114910844690577)) (node (lf 91277957943850287122169870) (lf 7379562404179991855128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 1135043453995942008) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016073) (lf 1044923083607834632) (lf 16712016073) (lf 16712016073))) (node (node (lf 1269787) (lf 3416479) (lf 9002803834970951778346) (lf 1269787)) (node (lf 135802505322663) (lf 1116979577463177246) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 116008006680590) (lf 123709085524113) (lf 123709085524113)) (node (lf 892977) (lf 666609714691473420) (lf 892977) (lf 892977)))) (node (node (node (lf 40133852274697) (lf 139105000128748) (lf 1098966279539032078) (lf 40133852274697)) (node (lf 15369347237) (lf 1135014321366990912) (lf 936856480001851452) (lf 15369347237)) (node (lf 69823216705583) (lf 1135020364117164078) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827019) (lf 1004417077522071594) (lf 1827019) (lf 1827019))) (node (node (lf 81605370723237347941498886) (lf 3424537) (lf 792723705108496420) (lf 81605370723237347941498886)) (node (lf 33538393350181) (lf 9150449830861283524624) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 918839885556187200) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1062972120357503038) (lf 1597603) (lf 1597603))) (node (node (lf 1243006692703223812) (lf 3359055) (lf 8707655926492527198244) (lf 1243006692703223812)) (node (lf 106114751766673) (lf 1008889887871205400) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 936823495659749384) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613))) (node (node (lf 10805747853) (lf 107212048416784) (lf 1098971775351881770) (lf 10805747853)) (node (lf 12953526455) (lf 819749698637578284) (lf 12953526455) (lf 12953526455)) (node (lf 102762089264516544363790356) (lf 1004407180440879124) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 8560027917512914272268) (lf 68727329415253) (lf 68727329415253)))))) (node (node (node (node (node (lf 90119) (lf 13724936101522781798484) (lf 747674507984289804) (lf 90119)) (node (lf 990879889287708812) (lf 1008913529116033048) (lf 8781505956480817807402) (lf 990879889287708812)) (node (lf 136902151184567) (lf 837764097147093036) (lf 136902151184567) (lf 136902151184567)) (node (lf 134705007206597) (lf 122606553661476) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 110510650499207) (lf 8523833407) (lf 8707601871202370748430) (lf 110510650499207)) (node (lf 10847144907794593103878) (lf 1008916280780783688) (lf 1062963868517138492) (lf 10847144907794593103878)) (node (lf 69823216607263) (lf 116556688949294) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728667) (lf 1071972721200316458) (lf 1728667) (lf 1728667))) (node (node (lf 113810124972175) (lf 3440927) (lf 91270203015206) (lf 113810124972175)) (node (lf 59926672416781) (lf 8265042144118633463824) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 8265096213702441074752) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1044951125180874820) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268876947) (lf 3375445) (lf 8707691955289546227748) (lf 10268876947)) (node (lf 11289668611578869858322) (lf 6715389548831227346974) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929432590) (lf 1071979315988381704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 7231916385199915925512) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 1335435) (lf 8121147447) (lf 792710504258076684) (lf 1335435)) (node (lf 8191075032088930599054) (lf 878307491996762156) (lf 855780690384879664) (lf 8191075032088930599054)) (node (lf 34638710399019) (lf 8265069181109560524844) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 1004393987374891044) (lf 2023641) (lf 2023641))) (node (node (lf 9597722763) (lf 1024097) (lf 8560081961807954444302) (lf 9597722763)) (node (lf 15637733513) (lf 1135030262339436640) (lf 8707800059272789360708) (lf 15637733513)) (node (lf 4362592313) (lf 7527172402059630149686) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 1044951123838697520) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361882121) (lf 3162411) (lf 1062946279820984368) (lf 44531361882121)) (node (lf 792728653582860428) (lf 1134986279391297552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 9298276015816687157320) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1099008066416705644) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268893331) (lf 3228003) (lf 8781713118765142343716) (lf 10268893331)) (node (lf 12013838485) (lf 7084369466302363254814) (lf 12013838485) (lf 12013838485)) (node (lf 5436465229) (lf 950360685840629772) (lf 5436465229) (lf 5436465229)) (node (lf 7449960527) (lf 8560145008904202862600) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 10000343173) (lf 136905641238713) (lf 9002839847275296391180) (lf 10000343173)) (node (lf 15100813465) (lf 136352529055790) (lf 8781587024572645507120) (lf 15100813465)) (node (lf 1126004372998078618) (lf 1116992771199516718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 1062972118612672548) (lf 6510288969) (lf 6510288969))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 7674728318260832927758) (lf 81000834017446539126980612)) (node (lf 1044936280432214152) (lf 711647909048991760) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 122607895019576) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97317584773263) (lf 3408183) (lf 134151156957244) (lf 97317584773263)) (node (lf 25841409253391) (lf 83571339804696) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 1117005965742243918) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 7231763262812585050120) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 8781713119864653971494) (lf 10330573028832560971784)) (node (lf 34638307680295) (lf 900806795349000222) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436416017) (lf 122606285078542) (lf 5436416017) (lf 5436416017)) (node (lf 7449976881) (lf 6124958620587021942796) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 11208302727) (lf 16846315707) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 1351717) (lf 1116999922454822970) (lf 8560172056890246201400) (lf 1351717)) (node (lf 69823350956091) (lf 927851479636181038) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187708924056) (lf 950356289807319082) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 7527046280383705464964) (lf 3440913) (lf 8707628896098669903892) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1134986279256440848) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 1135009369135480890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 130856044576828) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 3293509) (lf 765702100633337892) (lf 1204243)) (node (lf 3288719405) (lf 864774699795087384) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1004392885984198664) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269907) (lf 3506559) (lf 7010591503803715354666) (lf 1269907)) (node (lf 9076653869361651826838) (lf 918828887084220460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229187940496) (lf 1062965520066510862) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 663601) (lf 792721504743063564) (lf 663601) (lf 663601))))) (node (node (node (node (lf 548875) (lf 139104664576213) (lf 6494019602851450667020) (lf 548875)) (node (lf 120957017686156) (lf 107212585287704) (lf 8560226092389193351210) (lf 120957017686156)) (node (lf 1581241) (lf 7822284272944942678060) (lf 1581241) (lf 1581241)) (node (lf 9003002018649834406036) (lf 116010289201200) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 9731907717) (lf 1040509) (lf 8707610878401625505806) (lf 9731907717)) (node (lf 15503646887) (lf 954875284275494988) (lf 1099005860212703292) (lf 15503646887)) (node (lf 105015911309471) (lf 1135043453861691438) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 1004400585250062384) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 927820697673220230) (lf 3178789) (lf 828755800662409258) (lf 927820697673220230)) (node (lf 59927477723149) (lf 9150503874056812068880) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485861384) (lf 9150593972437638709312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 1062963868517163088) (lf 7315693605) (lf 7315693605))) (node (node (lf 1253525) (lf 3473751) (lf 1044925280483246116) (lf 1253525)) (node (lf 12550856883) (lf 9150359766565317345310) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 1004384090159480844) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 801715504489578504) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 8560081960708442816524) (lf 1089541)) (node (lf 10805829785) (lf 1008913530458210348) (lf 1062946276330930224) (lf 10805829785)) (node (lf 67624059232299) (lf 8265096202707324796972) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663))) (node (node (lf 10403045515) (lf 991297) (lf 7674674275065304383502) (lf 10403045515)) (node (lf 12416491657) (lf 1135043453861691427) (lf 8707908152260916215888) (lf 12416491657)) (node (lf 4362543153) (lf 918834387998048310) (lf 4362543153) (lf 4362543153)) (node (lf 2072797) (lf 1071972721602969648) (lf 2072797) (lf 2072797))) (node (node (lf 10035389073414974177288) (lf 3375405) (lf 855785095008075832) (lf 10035389073414974177288)) (node (lf 1062944631225090188) (lf 9297870665461944008728) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 8265096220299510841420) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 6272523563778688778248) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546515) (lf 3178857) (lf 792724797909237798) (lf 10671546515)) (node (lf 16443187365) (lf 9297978755151535980574) (lf 16443187365) (lf 16443187365)) (node (lf 44535523123217) (lf 1004407179904008204) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11074117765) (lf 1121531563521802424) (lf 1044912086343712780) (lf 11074117765)) (node (lf 123705863905425) (lf 8456265774) (lf 8781713125362212110384) (lf 123705863905425)) (node (lf 68723839311931) (lf 927843783054671918) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973286937) (lf 950352991003951142) (lf 5973286937) (lf 5973286937))) (node (node (lf 95117487743115) (lf 3227913) (lf 8707908115977032499214) (lf 95117487743115)) (node (lf 90068884532267570048622626) (lf 711647914417700880) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681079912863791333380) (lf 9298059835337991585850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 1044951124375568440) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 97316510998665) (lf 3309881) (lf 1071964474192019524) (lf 97316510998665)) (node (lf 61026049810447) (lf 9297978751853001097240) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 1008922873220038740) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196222757368004680) (lf 7674512142180183867400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 119307817394325) (lf 3277173) (lf 792726996932493354) (lf 119307817394325)) (node (lf 105015777091751) (lf 9298086841542593069086) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 950352989393338382) (lf 114912858316945) (lf 114912858316945)) (node (lf 909393) (lf 7010402336126691033100) (lf 909393) (lf 909393)))) (node (node (node (lf 13355835527) (lf 8389566573) (lf 8781713105571002810380) (lf 13355835527)) (node (lf 1315106069256880132) (lf 918839888039215168) (lf 8707908139066776682552) (lf 1315106069256880132)) (node (lf 35738356146207) (lf 109959619084334) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 1004403883382341674) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 25839664226311) (lf 3178773) (lf 8707691946493453205524) (lf 25839664226311)) (node (lf 59926672416811) (lf 8264961079325340647440) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302181895) (lf 8265042170506912530496) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 1004410481794383934) (lf 1990887) (lf 1990887))) (node (node (lf 10403094675) (lf 3424585) (lf 8560054952304818077732) (lf 10403094675)) (node (lf 35737416605713) (lf 9298086838244058185752) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 1004399483054063624) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 747672308961034248) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579275) (lf 864780748316999696) (lf 9002839863767970807850) (lf 10671579275)) (node (lf 66524279136281) (lf 1116987273641312300) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728707) (lf 1098994317085540366) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 6272631652368769122316) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1204357) (lf 16980582645) (lf 7010528436916257636364) (lf 1204357)) (node (lf 10551960982613777399822) (lf 1008913529518686238) (lf 9003056036550084984874) (lf 10551960982613777399822)) (node (lf 2039993) (lf 864785694911365164) (lf 2039993) (lf 2039993)) (node (lf 729111) (lf 14966587452) (lf 729111) (lf 729111))) (node (node (lf 110511187435657) (lf 8523817057) (lf 7010528438015769264142) (lf 110511187435657)) (node (lf 12416508069) (lf 112163273293900) (lf 8560172060188781084734) (lf 12416508069)) (node (lf 105565935583390) (lf 8264979114614571089974) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820749) (lf 122607358148656) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3309861) (lf 1044928582776586282) (lf 1187857)) (node (lf 130304007577771) (lf 8265096187314162008080) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 1116998269160849472) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1098994321514725456) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295408773) (lf 3318163) (lf 7674701308757696561188) (lf 14295408773)) (node (lf 16308986035) (lf 837756396002197534) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 855758700152324104) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 4630585349) (lf 2039929) (lf 7010564465713276665868) (lf 4630585349)) (node (lf 88521357598865) (lf 94568939765804) (lf 7674701315354766327856) (lf 88521357598865)) (node (lf 105015911276699) (lf 9298167914032467279916) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 122606552842276) (lf 2023623) (lf 2023623))) (node (node (lf 13624500363) (lf 3187075) (lf 936826793187835918) (lf 13624500363)) (node (lf 15637881009) (lf 136350381621368) (lf 15637881009) (lf 15637881009)) (node (lf 106115288670369) (lf 1008906380545622070) (lf 106115288670369) (lf 106115288670369)) (node (lf 778271) (lf 116010422599730) (lf 778271) (lf 778271))) (node (node (lf 10035389090457605734408) (lf 3178801) (lf 1062950677867495480) (lf 10035389090457605734408)) (node (lf 61026184060971) (lf 8264916047727113371672) (lf 61026184060971) (lf 61026184060971)) (node (lf 8634004080183119200394) (lf 9150593979034708475980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 7231754255613330292744) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282159239) (lf 3342697) (lf 855775192826740774) (lf 12282159239)) (node (lf 134152768077988) (lf 9150422816960100646942) (lf 134152768077988) (lf 134152768077988)) (node (lf 53331750395977) (lf 1044951121422778380) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040935654) (lf 8707800026287440527368) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 13221798021) (lf 2056315) (lf 7231979437793722482700) (lf 13221798021)) (node (lf 303139) (lf 100066497904694) (lf 855785088431390776) (lf 303139)) (node (lf 11658900736126696767532) (lf 102263037575214) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16711885013) (lf 116009617293350) (lf 16711885013) (lf 16711885013))) (node (node (lf 9731940485) (lf 3195149) (lf 936836693356052500) (lf 9731940485)) (node (lf 102815948431499) (lf 9150359758868735950864) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713432342661) (lf 927843786276061242) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 116011227922492) (lf 942181) (lf 942181))) (node (node (lf 114910844559501) (lf 3244349) (lf 1062977066146562152) (lf 114910844559501)) (node (lf 61027123585039) (lf 9150422813661565763608) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724082829) (lf 9298276029010826690656) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 87970057519112) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 8560081977201117233194) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 9298167906335885885470) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 1004400582968360974) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 6272559594774731063308) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 40133852209159) (lf 139105067245805) (lf 87970460172302) (lf 40133852209159)) (node (lf 1351813) (lf 954870336271843392) (lf 1044939574134423612) (lf 1351813)) (node (lf 34638576148511) (lf 112158642372654) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413))) (node (node (lf 43432789794827) (lf 3293461) (lf 7674701299961603538964) (lf 43432789794827)) (node (lf 33538124898317) (lf 8264979093723850162192) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 7822338327135587500096) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 1044951124778221630) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3391821) (lf 7010555471708161441828) (lf 1220629)) (node (lf 11215908654132681342992) (lf 954846692342661144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 122604673794056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 7010528434717234380808) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805797013) (lf 1116999919636250640) (lf 1044928579018129450) (lf 10805797013)) (node (lf 1405189058262908952) (lf 7527091331768779194412) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 64327672045589) (lf 1004399483859370004) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 7010501415318493364236) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1204359) (lf 16980549861) (lf 8781415867995595816972) (lf 1204359)) (node (lf 88521357582479) (lf 94562496659500) (lf 8707664940288851722288) (lf 88521357582479)) (node (lf 136902151184537) (lf 7600977387255553949740) (lf 136902151184537) (lf 136902151184537)) (node (lf 103367511432038938879508502) (lf 127558315409512) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1138699) (lf 8523620417) (lf 792711603769704462) (lf 1138699)) (node (lf 11879637129) (lf 1008922877850550356) (lf 8781695118660283990078) (lf 11879637129)) (node (lf 35738356260921) (lf 7379562420672666271798) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305037) (lf 1004410480854859824) (lf 15101305037) (lf 15101305037))) (node (node (lf 26939175854089) (lf 3227943) (lf 828759099197292592) (lf 26939175854089)) (node (lf 97318390243469) (lf 9298167898639304491024) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 8265069196502723313736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1099005866588143720) (lf 16443613413) (lf 16443613413))) (node (node (lf 3691192343) (lf 3473761) (lf 8707745998485074772004) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 1116979577059917854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 1062924286098374664) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 2483200005) (lf 8121032793) (lf 7674674273965792755724) (lf 2483200005)) (node (lf 123705863954577) (lf 109964249595950) (lf 8560172052492199690288) (lf 123705863954577)) (node (lf 102816351084699) (lf 1135001672554086444) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 950373881590972452) (lf 6510288981) (lf 6510288981))) (node (node (lf 42332338626565) (lf 3252619) (lf 7674701296663068655630) (lf 42332338626565)) (node (lf 1044936280432230564) (lf 7526956208386795044880) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 106115624206496) (lf 7379562422871689527354) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 1062965522482430002) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059469) (lf 3195187) (lf 114359947362364) (lf 114908697059469)) (node (lf 34637904994319) (lf 927825091356901400) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 1117004866230616140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 1062940778772791334) (lf 10330428896601853558792)) (node (lf 134152767963284) (lf 8265006123018195828766) (lf 134152767963284) (lf 134152767963284)) (node (lf 53331750395921) (lf 1071979316256817164) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877774) (lf 9003056017858387312648) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 2617368583) (lf 8255266875) (lf 8781505939988143390732) (lf 2617368583)) (node (lf 1351843) (lf 900827140340645946) (lf 1071957873766400056) (lf 1351843)) (node (lf 1564735) (lf 1008911876090232878) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 1044951123167608870) (lf 15101272217) (lf 15101272217))) (node (node (lf 11610988677) (lf 3162383) (lf 6494019607249497178132) (lf 11610988677)) (node (lf 1053944578930204834) (lf 864770297587679248) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 9298167921729048674362) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 122609505796156) (lf 942147) (lf 942147))) (node (node (lf 6493974569610265067656) (lf 3178821) (lf 747687702123823140) (lf 6493974569610265067656)) (node (lf 91277957943850287122137102) (lf 7600923333064909127704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 1004379691844468744) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129425608) (lf 1062937482117349384) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080595987) (lf 3359103) (lf 7010564482205951082538) (lf 2080595987)) (node (lf 7010591510958326464662) (lf 1134993975972691998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 122605076447246) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7315529777) (lf 8707529812508821061644) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 9739988966106397196292) (lf 139105000128732) (lf 6272631653468280750094) (lf 9739988966106397196292)) (node (lf 1368103) (lf 105564056043584) (lf 1044942872669356092) (lf 1368103)) (node (lf 69823216705567) (lf 113258154016814) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1044951123436044330) (lf 2056415) (lf 2056415))) (node (node (lf 81605370723245044522893318) (lf 3473689) (lf 90170691387428) (lf 81605370723245044522893318)) (node (lf 26941055082509) (lf 9298023783451228373008) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 8265069192104676802624) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1071972722542493758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182981044251920580612) (lf 3408207) (lf 9002803831672416895012) (lf 10182981044251920580612)) (node (lf 12953460881) (lf 9298275989428408090648) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 1004417075240370184) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742797) (lf 8707628889501600137224) (lf 7315742797) (lf 7315742797))) (node (node (lf 14832378005) (lf 107212584632344) (lf 7231979454286396899370) (lf 14832378005)) (node (lf 1515703) (lf 7084387488397454164012) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632852) (lf 950373880517230612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 8707601870102859120652) (lf 68727597867093) (lf 68727597867093)))))) (node (node (node (node (node (lf 155655) (lf 13724936103172250566740) (lf 7010510422517748121612) (lf 155655)) (node (lf 120957017735316) (lf 1116999920173121560) (lf 7674728333653995716650) (lf 120957017735316)) (node (lf 12416639129) (lf 7379562415175108132908) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 122606687879206) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 10268778631) (lf 8523735103) (lf 8781388847497343172622) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 1117002671837872200) (lf 1071971067906097212) (lf 10847144912192639614982)) (node (lf 106115691405495) (lf 1117015860944044078) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 1071979318270083114) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955783) (lf 3473695) (lf 1071947981517602854) (lf 113810124955783)) (node (lf 33538124849165) (lf 9150485859658302554128) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 9150539929242110165056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 1062965523690389572) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220755) (lf 3391829) (lf 855774093315112996) (lf 1220755)) (node (lf 11289920815357227327522) (lf 6862963501421172195358) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967755) (lf 1098994316682887176) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824868412175078228012) (lf 7674638242969750470664) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1597579) (lf 8523800631) (lf 7010555458514021908492) (lf 1597579)) (node (lf 8191210140627843104918) (lf 918828892922937388) (lf 882802288551755824) (lf 8191210140627843104918)) (node (lf 33539064487979) (lf 9150512896649229615148) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 950352990869733412) (lf 1777815) (lf 1777815))) (node (node (lf 10403029131) (lf 1024065) (lf 8707655914397899292686) (lf 10403029131)) (node (lf 12416589989) (lf 1135030264486920288) (lf 8707908145663846449220) (lf 12416589989)) (node (lf 35738222010417) (lf 9298059833138968330294) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 1044957720908464176) (lf 1810645) (lf 1810645))) (node (node (lf 44533509398541) (lf 3195179) (lf 97867272781874) (lf 44533509398541)) (node (lf 1062946280693907620) (lf 711652307095502872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302231115) (lf 1117002667207360584) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 1099009165123027054) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671562903) (lf 3260771) (lf 6494019617145101828134) (lf 10671562903)) (node (lf 16443138213) (lf 7600878300367170224158) (lf 16443138213) (lf 16443138213)) (node (lf 44535523155985) (lf 116007872462860) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 8707718961494147710984) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 11074084997) (lf 136905641107641) (lf 855760899175579660) (lf 11074084997)) (node (lf 12953329809) (lf 138551552344110) (lf 9002947953457562779696) (lf 12953329809)) (node (lf 1126004372998013082) (lf 1135007169977434158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120967257) (lf 1071972720797663268) (lf 8120967257) (lf 8120967257))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 8781532962685419290638) (lf 9887797121270128132100)) (node (lf 1400875) (lf 6715326490739862650896) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 864793391492759610) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1004407182856798264) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114909770817679) (lf 3178809) (lf 936856485370658884) (lf 114909770817679)) (node (lf 61026049810471) (lf 6863008534118911098904) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 1135020364251758670) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274569) (lf 7674485120582419595272) (lf 7047274569) (lf 7047274569))) (node (node (lf 88520954929301) (lf 3178869) (lf 9003074048749571244070) (lf 88520954929301)) (node (lf 93696104730989123407855638) (lf 918821193858514974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223377) (lf 950349690858405902) (lf 6510223377) (lf 6510223377)) (node (lf 909417) (lf 6272532573176966791180) (lf 909417) (lf 909417)))) (node (node (node (lf 13355786375) (lf 16846250171) (lf 8707908114877520871436) (lf 13355786375)) (node (lf 1315075282931302404) (lf 102265521160250) (lf 8707746009480191049784) (lf 1315075282931302404)) (node (lf 35738356211759) (lf 954873077803057198) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 1004399485335765034) (lf 761931) (lf 761931))) (node (node (lf 1171471) (lf 3457297) (lf 792714902304587796) (lf 1171471)) (node (lf 26941055131685) (lf 79173293293584) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 7527172407557188288576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 130856849883196) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3342661) (lf 7010528450110397169700) (lf 3422724115)) (node (lf 35737416622097) (lf 9150485864056349065240) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 950350789967396872) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 7674584199774221926408) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3539327) (lf 7674674290458467172394) (lf 1269899)) (node (lf 1515577) (lf 927836086473179180) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 1062972117136277518) (lf 696403) (lf 696403)) (node (lf 13577299093589848621104) (lf 87970325954572) (lf 13577299093589848621104) (lf 13577299093589848621104))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980549875) (lf 6567806579146423091212) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 878304192522305566) (lf 8707800044979138199594) (lf 1302559)) (node (lf 12953526425) (lf 8265006130714777223212) (lf 12953526425) (lf 12953526425)) (node (lf 9002984002601856041108) (lf 122607358967856) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110510650499205) (lf 8523849825) (lf 8781397854696597929998) (lf 110510650499205)) (node (lf 127005875298439) (lf 1008918479804039244) (lf 1071986461069115452) (lf 127005875298439)) (node (lf 864796144299327646) (lf 136347898544174) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 950360688256548912) (lf 6510321749) (lf 6510321749))) (node (node (lf 927828394321764490) (lf 3195173) (lf 93469226270762) (lf 927828394321764490)) (node (lf 90673421184014633310388236) (lf 8265069165716397735952) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013061) (lf 9298167925027583557696) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 1062965524495695952) (lf 7852564549) (lf 7852564549))) (node (node (lf 14295441557) (lf 3359067) (lf 1062939679261163556) (lf 14295441557)) (node (lf 12282388627) (lf 9297933719155262193694) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717255) (lf 116009215295500) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590605) (lf 7674647250169005228040) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 8707655913298387664908) (lf 872488965)) (node (lf 10805829777) (lf 1116987276527599660) (lf 1071953475719888944) (lf 10805829777)) (node (lf 34638576115755) (lf 9150539918246993887276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1004400584444756004) (lf 1827015) (lf 1827015))) (node (node (lf 11476787339) (lf 8120967233) (lf 8781478919489890746382) (lf 11476787339)) (node (lf 15637880997) (lf 1135043453861691459) (lf 8781713156148537688168) (lf 15637880997)) (node (lf 106115691389105) (lf 927841587252805686) (lf 106115691389105) (lf 106115691389105)) (node (lf 794719) (lf 1071979318672736304) (lf 794719) (lf 794719))) (node (node (lf 82209907429028706310520840) (lf 3359023) (lf 882806692772347960) (lf 82209907429028706310520840)) (node (lf 1062946280693858444) (lf 774702701878804504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980235) (lf 9150539935839179931724) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 6493884492663606050824) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159251) (lf 3211625) (lf 7674638259462424887334) (lf 12282159251)) (node (lf 16443187349) (lf 819742002056183838) (lf 16443187349) (lf 16443187349)) (node (lf 6510223439) (lf 950367282910494732) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324271) (lf 8707745983091911983112) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 13221601413) (lf 9187586568371679461560) (lf 1062926485121630220) (lf 13221601413)) (node (lf 123708011454617) (lf 13087260718) (lf 9003074054247129382960) (lf 123708011454617)) (node (lf 68723570860077) (lf 1008908577555300398) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120901657) (lf 1004396186532397094) (lf 8120901657) (lf 8120901657))) (node (node (lf 11610988683) (lf 3293449) (lf 8781695092272004923406) (lf 11610988683)) (node (lf 90068884478223274941366282) (lf 774698303832293392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 900822188511789114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976446263456) (lf 1062965522885083192) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 114908697043081) (lf 3391803) (lf 1062963872007028816) (lf 114908697043081)) (node (lf 34637770711055) (lf 7084387477402337886232) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 9298276022413756923988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 765699906710355976) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 119307817394313) (lf 3309941) (lf 7010555475006696325162) (lf 119307817394313)) (node (lf 105015777091735) (lf 927828393113272350) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 1004396184921784334) (lf 123709085573321) (lf 123709085573321)) (node (lf 909361) (lf 7674485122781442850828) (lf 909361) (lf 909361)))) (node (node (node (lf 13356032135) (lf 8389566525) (lf 9003074034455920082956) (lf 13356032135)) (node (lf 10773348923200854310916) (lf 918841539252813888) (lf 8781713129760258621496) (lf 10773348923200854310916)) (node (lf 69823350956079) (lf 927853678659469358) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827037) (lf 116009885728810) (lf 1827037) (lf 1827037))) (node (node (lf 25840603766799) (lf 3195157) (lf 882786895388966932) (lf 25840603766799)) (node (lf 33538124898341) (lf 9150404794865009737744) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 9150485886046581620800) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 936853181668393022) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3457353) (lf 8707628904894762926116) (lf 12013707411)) (node (lf 4362477613) (lf 8265096191712208519192) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 950357387037261832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 7674593206973476683784) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550660251) (lf 878307490117713936) (lf 855777391849996330) (lf 12550660251)) (node (lf 66524816023577) (lf 1135001672419229740) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990867) (lf 950349691261059092) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 6493992581253686394892) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335429) (lf 16712114405) (lf 7674611223571009454092) (lf 1335429)) (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 9003074050948594499626) (lf 10551960982613777367054)) (node (lf 16711622809) (lf 8265042159511796252716) (lf 16711622809) (lf 16711622809)) (node (lf 680007) (lf 122608298491966) (lf 680007) (lf 680007))) (node (node (lf 13490069641) (lf 8523817025) (lf 7674611224670521081870) (lf 13490069641)) (node (lf 11208532105) (lf 1008919579315667022) (lf 8560226103384309628990) (lf 11208532105)) (node (lf 105565935550622) (lf 9150422830154240180278) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389369941) (lf 950363986791481392) (lf 8389369941) (lf 8389369941))) (node (node (lf 9346855575561) (lf 3326245) (lf 1062942981286101034) (lf 9346855575561)) (node (lf 95119232770189) (lf 9150539902853831098384) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 1135012667670364224) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1062977069569114216) (lf 16443580645) (lf 16443580645))) (node (node (lf 1745045) (lf 3375457) (lf 8707718976887310499876) (lf 1745045)) (node (lf 16308920467) (lf 864777994169073694) (lf 16308920467) (lf 16308920467)) (node (lf 8191291231262545068174) (lf 950350790235832332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598604) (lf 882780298319200264) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1409392645) (lf 8121131113) (lf 828739301277106188) (lf 1409392645)) (node (lf 106113677910169) (lf 107213927465004) (lf 8707718983484380266544) (lf 106113677910169)) (node (lf 138001528610995) (lf 1008900882987483180) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 950363985986175012) (lf 1630359) (lf 1630359))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 1044913185855340558) (lf 7453250302387237781643)) (node (lf 15637815433) (lf 136347898544195) (lf 15637815433) (lf 15637815433)) (node (lf 869299194036617376) (lf 9298276005921082507318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843423) (lf 122607492366386) (lf 1843423) (lf 1843423))) (node (node (lf 79724190736521) (lf 3211569) (lf 1098979474886524984) (lf 79724190736521)) (node (lf 34637904994343) (lf 9150359763266782461976) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831))) (node (node (lf 6715326495144419672198) (lf 3195245) (lf 882796790993616934) (lf 6715326495144419672198)) (node (lf 134152768077972) (lf 837756400565698590) (lf 134152768077972) (lf 134152768077972)) (node (lf 5436448841) (lf 1044957718492545036) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877774) (lf 8781587002582412951560) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 1105927) (lf 8389615675) (lf 7674701295563557027852) (lf 1105927)) (node (lf 319523) (lf 107214598553654) (lf 936849882932019256) (lf 319523)) (node (lf 1423205656265465914) (lf 900825483422728238) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14564368537) (lf 122606687060006) (lf 14564368537) (lf 14564368537))) (node (node (lf 112709673787525) (lf 3244301) (lf 1062937482922655764) (lf 112709673787525)) (node (lf 129205167038635) (lf 774698309201002512) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377215173) (lf 9298113878533520130106) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 122608297689148) (lf 876647) (lf 876647))) (node (node (lf 97317584773257) (lf 3277117) (lf 1071984265401319528) (lf 97317584773257)) (node (lf 91276186993368266130636814) (lf 9297996766251510611992) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 1117015861346893920) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 882793497022201864) (lf 16712016101) (lf 16712016101))) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 8707655929791062081578) (lf 7969822190145161576584)) (node (lf 135802505322675) (lf 1008893186406088734) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912724066449) (lf 950360685974847502) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315726385) (lf 6493920523659648335884) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13745036271621) (lf 139104664527069) (lf 1044923084010487822) (lf 13745036271621)) (node (lf 1876133) (lf 1008913531800387648) (lf 1062953972912341052) (lf 1876133)) (node (lf 69823216705591) (lf 1008919572671741998) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587))) (node (node (lf 43432789794823) (lf 3375385) (lf 7674728321559367811092) (lf 43432789794823)) (node (lf 59927477723179) (lf 7822284257551779889168) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 9150503900445091135552) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 1044957721847988286) (lf 1925283) (lf 1925283))) (node (node (lf 46730922074131) (lf 3457357) (lf 7674638258362913259556) (lf 46730922074131)) (node (lf 12953460909) (lf 9150593950447406153752) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 936823494854443016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805797005) (lf 1135014318145765392) (lf 1062942977796046890) (lf 10805797005)) (node (lf 11511308769138242404376) (lf 8264961094718503436332) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 64327135043605) (lf 950360686377500692) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335431) (lf 16980549845) (lf 9002776796880513089548) (lf 1335431)) (node (lf 105014166282383) (lf 864785690750451747) (lf 828759092486406192) (lf 105014166282383)) (node (lf 16711622809) (lf 8265060173910305767468) (lf 16711622809) (lf 16711622809)) (node (lf 1777875) (lf 129756533358700) (lf 1777875) (lf 1777875))) (node (node (lf 1006739467) (lf 1024121) (lf 7010555459613533536270) (lf 1006739467)) (node (lf 15637815463) (lf 1117009268907638868) (lf 8781713133058793504830) (lf 15637815463)) (node (lf 35738356260913) (lf 9150449851752004452406) (lf 35738356260913) (lf 35738356260913)) (node (lf 16980386013) (lf 936845485086998576) (lf 16980386013) (lf 16980386013))) (node (node (lf 44531361898505) (lf 3260711) (lf 96767761154096) (lf 44531361898505)) (node (lf 130304007577765) (lf 1008885489824694288) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 954873080621727816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 1071986467847127148) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080563219) (lf 3514795) (lf 8560226089090658467876) (lf 2080563219)) (node (lf 12416606373) (lf 1134993975837835294) (lf 12416606373) (lf 12416606373)) (node (lf 1712209) (lf 950356287794053132) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1071931485487333384) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 4630683653) (lf 8121032761) (lf 8560117989505461846028) (lf 4630683653)) (node (lf 123708011454623) (lf 123156241842222) (lf 8707746005082144538672) (lf 123708011454623)) (node (lf 138001260109995) (lf 837769590141796398) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1004417077119418404) (lf 5973385289) (lf 5973385289))) (node (node (lf 42334217707533) (lf 3285391) (lf 8560145012202737745934) (lf 42334217707533)) (node (lf 1044931881714614408) (lf 8264825971336519286800) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 106115221553312) (lf 7527136375461634375738) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738600517712) (lf 1071979318806954034) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 88520417992841) (lf 3227955) (lf 127554087092284) (lf 88520417992841)) (node (lf 61027123601455) (lf 1008889885857529880) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535388872717) (lf 1135019264740130892) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 6493893499862860808200) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573011789929414664) (lf 3285391) (lf 1071947978161750054) (lf 10330573011789929414664)) (node (lf 1499191) (lf 9150449838557864919070) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 1098994316951322636) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 8781713103371979554824) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 2617434119) (lf 16980599027) (lf 7674728317161321299980) (lf 2617434119)) (node (lf 1368227) (lf 918841538850160698) (lf 1098979471933276216) (lf 1368227)) (node (lf 35738356244535) (lf 1116998268757737518) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 1062965521677123622) (lf 16711885001) (lf 16711885001))) (node (node (lf 13758472325) (lf 3293455) (lf 765693304540315668) (lf 13758472325)) (node (lf 1053936882281627786) (lf 918813493921431568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 1008908579568877626) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 127557509644348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7674566190327676371080) (lf 3195205) (lf 6494019616045590200356) (lf 7674566190327676371080)) (node (lf 1450033) (lf 7822284261949826400280) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1004380791356112904) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 1071944681372106760) (lf 1925227) (lf 1925227))) (node (node (lf 2080595979) (lf 3383707) (lf 7674647268860702900266) (lf 2080595979)) (node (lf 9076653869361651925158) (lf 819749693805674540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 941365585509941392) (lf 1004407180038225934) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 860241) (lf 8781316788803793485836) (lf 860241) (lf 860241)))) (node (node (node (lf 9740205138888510980100) (lf 139105000063196) (lf 738668408241160206) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 107215269642304) (lf 1062957271447273532) (lf 56628540203047)) (node (lf 34638307647519) (lf 1008922871206674478) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826971) (lf 1044957720505810986) (lf 1826971) (lf 1826971))) (node (node (lf 113809185431691) (lf 3522841) (lf 936838893184614436) (lf 113809185431691)) (node (lf 59926672416805) (lf 864770301748576272) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 9150512907644345892928) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1071979319612260414) (lf 1876069) (lf 1876069))) (node (node (lf 1243039678052057092) (lf 3440975) (lf 828752495416639524) (lf 1243039678052057092)) (node (lf 105564995944592) (lf 1116976278928293912) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929465414) (lf 1044951121154342920) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 8781415865796572561416) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832377997) (lf 878304192119652376) (lf 7674701312056231444522) (lf 14832377997)) (node (lf 12416639129) (lf 7822257251347178405932) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 1062965520469164052) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306045013) (lf 8781388846397831544844) (lf 66528306045013) (lf 66528306045013)))))))
set_option maxRecDepth 524288 in
private def p38836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3c39681670782109c1c2893d127e22e445e891b12520a0c60e82d0806f254c7dc89b11f323dbc12b932b1e9a09e41538f9104ba289c15583a71f663e3c0b383c10446027405780a91e8e3cdc02e80370a46246c45c88b7127a003c36e838884473d347c781670e5a095c6bc8d7d05be0b6c37a87770ee6108421c8fb7070a24f445c891b0506148c1a980571e8e00ac0b98637044616540894a279f6a0974009804d00aa0b7c79b8fab0ae61dcc2a3830d144e3eda4d8cf9912a63ee43928f6f04ae4cac7a68279054e3e4412e8d791afa26c47bc82ab074e3ecc7c7872d02ce0f042138385127a22e448d931726760a9c7c882ab1f6620fc4a98fb91ede095c9958f4d054e3e441d38f8f02ce0f04213838507e624ec4eb894693631db43cc82dd05be21dc43a84392619254e7b789b112a60aac7d949539f3221bc1538f9110761c0c9958f4d0e5a254c3a684fb2686201c4e688bf12c6272c45e8955267a3e3c3fb9339268d4d2e26180550e4e138a9a3c279268e4d263e98fb4a68f1c843cd87670f8e3eda99cd32b1e9a14dc99c8fab098200fc268533984f20a9c12e84c300aa1c9c27286a30fa63ed499c86f30fe64d1643e8798a68717cc2fb8fab136f130c02a872709c9254e13c82a71f2220ec38183c31f464cf47c7932b1e9a09744d788b912a626dc4e48807100617cc2fb86db0fd23eac26180550e4e139c29b8f9926723ed43c3830d05ee1efc79b8f791f6e02a49a0c4330f754ce67cc83bf0ad63cdc98c845708b6108417a839d1ef2008c3b682e093633dbc9958f4d054e3e441558fb30e0620ec39693390be617dc7d584c300aa1c9c27284fb0e9a26c445f894b26320fca99cc2ab1f660a9c7c8883b0e063e6498c83f3129222e44e4886f100d23d699c8f589187230c47a533f93ae249299ec279054e3e441e082570fd64cac7a68167071224f445c891b127622d44a382ab1f6620ec29183f300ba4cee7ac849b1e8e4ce60a2837ea6570aac1d283b11f663e647c78fb90e0621bc995533792364cd64ec893ca6571fac12d82a726563e42996c1511eb14cae14982ab1ede3ecc1e0883b1006271c45a89191276148c990c007071115e600d82de8ae715e4339857293774b741054279a6423eac393831f1f6a3e6418e8f3706223de413c80a10ec20b949958f4d265a3e3c1d38fb90e123ee44398f4d006e02843b082e51af24cd43c380c7137623664ca88d8a66b130c29b84e309ce4cce329932f8d4e1832996c0370986028412c842702ce0b4449288b511a623b4063817f0a6e17cc273532b8ec209641d583a507623e447c78fb9084e1c2443987eb05a2249449488b5117a25444e3893f08aa200c1f58386a6430c7479b83111ef2028418f8fb50ec209647cc82e50e16151c01d932b1f1e109c168932112494cae01d84c1074a0e9c7a68fb90bee031c268896191ae27444b05321916a4c82993c0a105f2031a98fc3ad1f7130761a18fa301423cdc18e80a31e8e04ec5fac37f17cb12cc7ac4a2797ca289c1a383531ef23d1c5fa80af05b52fd63b98fb70eda3ed43bb8d7d05b22f94993932b1ede4c7c1a88f871f4610cc7c7932d17ea4cbc611806d0f62165460e532d87823e4415a932ca6632744488532f891a4ca4084532b8ee61ddc5f2932705b23edc3b68fb50dd6289c035829126563e8c19f8f87053e4cb63df8fb2a65701ac1e68487091a3e647c88c090212129c7c39329828a3d62993cfb71afa166460e87b118454c96386803d04dd4c8e3bb80b505c14c8646980c6a63f3dbc513835f17ca4c0419c833b263b3d1c7db80af26371dcc16f47a18d361944364479d8f3a1b8c3d0531784b201741a28284a4c32384088c9df1201043e087801b02212c0e58185c50b6e4c5a581d261262e169458152618b7e16cc68c5257a63649842509256a63712942549272a6333e642548f90a62f2c242d58b00a62b016c39682849f63130402084d1099a3ec427f85f71e993ec67dc84ff1f614c4e3ae82ab0e2a0cb2988c6210c3e4c3e0f3930d816a1a327c9c83f106e3e4a985c6210c3e02b4058868ca61302bc3b682e2a60f1cf4982c7670f794c0e174842717c125be4e2896ea6033dbc7c383311ef14bfe35b86590bb61b22080c10125e94bf635b85eb0ca218ea97dc6b725f3196c36552f78d6e172c2958596a5eb078c11252cf8d724b3a979c7730f6d3a7674e8e9b0c7536ae6d58dad0c754bc6219839d0de60b8a977c77505bd4bb624b8e38a5d71124974c86710ca1bf2291c72d050d147629186230a394b9e26186070e46139a972c4c30abe1c9c0cb84e6a5c71c0c41b874c965703bc59552e18ee21dbc34652df8cc20752595cb2701e62caa96ec1e503ce00aa96dc66103ad4b664ed8986a5af07b405b52d58a4e152a969c5330b394b4635c84ef0a5617242cb52cf89de166a966c6b70baa1a7436347bb8ee60b8a3dcc7bb0dd61ee2221c90113be23da0ecc2db05be07a43ba87770d1907460ec862703a11106221868b08814b2e38b875ca5931bac37092c781b603643cd52c58f121e3c37e52c38f161e4437e52c183de089a95fc7c90f864a2295ec41303a94aee0f18226a573068c10952b79f6e3ed43e28f86a56b029c055868ca56709641a5842505993fde12a826a9e6b3fdc01c80331e693fde7fb802f1ec9) (ReplayFast.packedGroup 6 0xe2c49488bd127e088c0048037260222fc567438b9ede088c1578fb30e5a002401b93011ef24dbc4a98259059a0b2c36d800500160a1499b838a8447002401b93011ede3de412c936f1f22088c45a8f8f07820a0c48d88b9124e24f47cc8427139e1b6c16648b5806e3e447c3931d0446002401b93011ede3de49b78f99074e3ee450e8fb50ec221cc46a88b512a2116a50ec03705862874981c73117d31d9c3da4a1d9f6e00dc3e78f8691ab096448c8925050a0014167439793b22352111c27104ea3e6411180371ede1b5c7c8800926023de412c936f1f0e129c1cb82cf000a0a0448c88b5128e2fc444983f2872f00dc7c38f91094e088c7b7800926023de412c8925124e22d445c894712360fcc140800526063e3c1d388391f71088e12e803705861c6c7b7872f1f6e1ca47c88f8707823e3c1118029072e1bf43b389a58fb63ed2111c009006e4c047c882c30e361b4436b86d91ede097450e8f4d07823e3c7cc83a71f72088c2108f87094e0efc4d28f7904b24dbc1ce87f317d222d449282cf0142028c79b8f4717c612fc437813917de039498fc6a910f92fa67c88f6f07823e3c7cc83a71f72254498f4223806e3e1c25380091ef209649b78223059a3cdc49288b512a2271c22a8be926d221bc402531f806e3e1c253936f26b922fe21088bea607002401b93011ede3de412c936f0dae1b6439682cf1f66249c49482af117222f47c8891b127e0f049908280934b09c44d249bd8de61ed24d2c09d004e002401b93011ede3de412c936f1f0e097413b89a508420b2c4928929116a22f44a8893f137a1b64394872f0e5a3edc7d982af1f22273c7c783a7072a3e647dc86fd094e1d9c22a8be990e63ed24dec09d00123de412c936f006e4c044d284210596249c45c891b1ede4c5c7a380a5137a3e6250ec3a507563e3c1e08f90937b3cdc0048f7904b200dc4de8f86934b4dbc00480372602287404e80231ede3de412c8f8704ba2b3c7c88be91f6e1d8c39782cf124a249c49488b5117222f44768951123626941418285077e0f0400080071f1e0e941d3839d1e9a3e647dc87e9094e1b7c22d880102fd2fa601b800926023e6498f935b00123de49b78277002600dc7c38d7926063e3c1d283a71e9a3ee44378bef10f61d9c9b4879b17d215ac2b68610916722cc007535b9e8e4dbc01b8f871e6e05849ba531f80123de49b78277004e004c01b8f87014a02b47cc93031f1e0e941d38f4d1f72082c35386ab26b62fa2567c0091ef200dc7c3839f1f324c0c7c74009806e3e1c0048f91159e4c762538f98959f09c49b780371f0e097498e8fa3263e3dbc9b9801b015202bc79b81611e8e04645678ad106823edc3b9873d05ba121c1485373a63e4de47b7531fa63a3e8c13880091f22097498f83c11f1e10cc16d931d1f4600247c8931f07823e3c21983bf04e20974011839d0de60b7298fc27126de00dc7c3931f015202bc79b81611e8e046419c8acea63f4c747d1827126de00dc7c3825d05b60b7c3b98fb706762f8c2438bdea63b09c40048f91006e3e1c12e931f116a24649b98f6f04ae0cdc1e1828305021cbc02e931ca6e74de405480af26e54de614c8fb304e200dc7c3825d0fae4dde36e8fb4a6e73cdc138936f006e4dcc7c3537582322b3a9b9c1611e8e046419e8acea63f24d498f936f006e3e1c05480af1e6e3d1c19e937182320dd298fc951006e4c7c9b88773256d4dc64a8827126de0974170842108a63e6298fc27704e209743b682e10f3221ac9b7842108aa3e624e7c25707820e1a004c9cf0ee600224e7c2af1f6600dc7c389a78f963eda004c00904e2108412e82dc916f22dc00740098012273a4a0c7210f31002600488be9277087c7ac48bf852a3dbc12b83ad07563ee47a687eb02ce0e2a004c2951ede00dc7c3825d00120ce419d8f471f6e02bc3b9827105bd002698f82951ede24f445c891b04ae0abc7d9872d050a01747a380af0012250445f89a7127622d44a8936f04ba1c0c3f586df0ebe0b7c18c8f991f6a21cc22c536f85ca00dc7c3825d1f320c0417483031e6e3de47da80a90db94db63ba868ca6d727244ec89aea6d317cc2fb8fab26cf130c9b2c56b09cd1346260870f0bee13429b1c6530c194d862b385570d194d7e4eb893a939f0e7c7c748c7918e23fa441c80502fe230c4e7487b90f619d4441535d90de116a9adc5f709ce3eaa9acc06d0c754d5e26184e6a6ab1cc43da535392c64d464df89cca69f276449b49bd8956088a462c8c513794d364eb8918923b22f448e49ab8dbe23144d553478ec20b329a1c797267b1da43b5868ca6731bf4015828f0dfa00ac418932b836a0f92513c91b136327644934037852600da4a9c4271f311b763b682de806f00dc7cc452382ce0e1213cc343144e3de201bc0371f46254c7dc827908460e9c7c7427984f200dc4d88f7912a63ee499c8f6f054e3e4401b8fa30786254c7dc825726563d340578f4705560e9c02e8fb31f1e148c0b386dca67722fc4a0533984ba0b6c97783a7183b07a42224a2786a20d3c98e49b1854e3e4401b8fa31ede0f0c4a98fb904ae4cac7a68343084a0aac1d38fb31f1e1cb40b382830dbb4cdc1c2422381420bd422982cb267e254201bc9531f7226c47cc8fb5006e3de417b87611ede095c9958f4d054e3e4415583a71f66)) (q (ReplayFast.packedGroup 6 0xcb29a4c82d2653197c3ad884e8f0f21c43c3426f86263cdc7cc82e5062a3ed443880091ece09543868039001a3e64137891113a2255498c845aa5e3098c1e9839d25e21bb400d8290a64309541a88282a56702bc16f4fb18e3a3d36356887c866f1a9443e402d92322494273400d80123d9c0168fb5001a0c247cc400d805a3ed40048f6707463ee4388800d084209547cc8873066e4c824b2c011127724ec084433780124d247b3405fa67e2432016c00d00be07a4016405f801a108402f826300123d9c12a8769087e218c21b8f991ef23e8c1d083a305de3d347dc803d0e2209bc486891513ae26544928965066e0c8479b932925660b2a19bc0091ece3ee438887990f3a1c7c38a85371f563ec47d9402d80be098c0048f671af235f4016853726c24b9c7d58f370e260104994932d066d4d064ca8964a65b00247b383071f310cde0048f6704aa031c19b88d6a65302740508f79062a1b72016c00d0842017c0048f6704aa00b4172831506423e647bc8f370072028499482d10ebe4cb47d99341122227444aa845926b721ac3cb871d10de3ee2996c2b500bd4ca60048f670072095449489d112220e8c9ad402d801a098c0048f67005a10cc3b68f991f460b7c0548f37060e00e47cc800d08421e749ae886b12222744250895508a94c769a6890c805b00247b38f79005a0bbc7cc402da65a00b47bc800d0842017c0048f6704aa111c257829b1ede4d7448689d706fe4c741a293291e8d4d7602f9341056a3eca9adcfb90e2209ba996d32d0f394d2601e83a11e994d0600488b51ecd4cb6996805f001a111c2579341004e006c1318f5906fe051405b8673074226ea9a0cd791afa1ab495a532d9ef2017c9a08f37265a03929a0c79d00123d9c01c8f9905de35e46be886b26821e6c3b586ad0d194d06006842100123d9c12a86ff264309bc980c91113a2255422c52e78ab615b434652b789e21482959c34305363dba6bdc6ad040d269e2ac868c87971cb43a6400d80be098c0048f671f3200340b8c30705de0c2479b8f791f6a02a43b68ace801b00247b383a31f721c441d08f4d007a3e6402f826304aa09bc48689d7123224944d3800d02e20e741df83c907963e8c7b784e71ef235de189856981520b6a273c343084a0b3416586d7000a0a220b8c0091ece0954388803d04de244c4df88f304c605940b8817f005200540118d791afa17cc2fb8fab09ce35dc7bc44e786262b3c99186e30eea139c2b4868c9aef17dc7d580091ece0954388803d04de24444e889b91aee1c6438f93491f6535de2fb8fab0be600a400a80091ece1c4427393690a6e3ed443989cd8ec21e1a006c00d1e6d24fe39986fc801b0e847a689a700123d9c12a83a31f721c4401e826f122626fc479891113a2235c48789d9135e24344eb89a300be098c15a829b07fa3ecc7b7839d0e5a0054014816502fe17cc2fb8fab127e1b8c3af84e709ca14dc27d80c70e9a00343fc86de927f17dc7d585f30e5a00247b382550e2200f4137891113a2235c48789d9135e24fc063853709c213ec97149a787463ee41d08f4d1f32017c4d382b5139924fe04e80a1127d2b3e18982e0939b20dc7d949a78fd200247b382550e2200f413785f5922626fc4e685f492a7028406345f590de200a1c5c4c10bee133a19bc9d1122209ba02fcf8700be0cdc1e58263134e10840048f6700d63d1c7cc85f5121a24444eb89d1124a25541c58f790ecb0ccc0518952871700247b382fb25cd0cde02f83cb1f0e098c0048f6704aa0cdc3b28945159e0b8c7bc8d770dda1fa43f782911f72015c03582a30e223d1c7d9840d014609a47cc890d13ae249446e89a312a60e2c2128fb71f46123c3db820f0af603f26bbc26307960e7400e89a785220a8c39e89a71f65251613186eb0de60a4400e839c87171d8c395838a900b1d8c959476587961b6e13186da866f098c19b86db8036008c14886ed07390cde131833705220074035839d1e8e1bcc199893e866f1bac39e82e31f6e0cd47bc405f9f0e098c7b7805f06724c0419d83371e8e3edc7d180af2681017e7c3805f13ae24347cc85f580123d9c17d83c707463ee2215c71d00123d9c0168041007a00e47d58f4d1e6e130c3039364878f0954388826880bf3dbc7c383e70702098c0048f6704aa246449283a107463d347cc8fb905f64c8495b8f79263a10b4212842b26b621bc0048f6704aa00f41338913137e27343888d7b1aee4d7416786d70db61d9414182851006201402f88250bea0f1c336894513b626429aec0091ece1c4412a800501420a1479b86d90e5a20147d985f70e2a3eac0279368a6b726947c352b7a6b61dcc3b692b6a6b700247b382551f0e3e6417d803d04ce24444e888d726b63cdc99b8f47015e0b8a9adc0a905c54cde04f811901814c860048f6704aa3e1c17d8f4d007a099c48889d112aa3dbc210931d25ce3de298ec92512320b3416586d7000a0a12973c42108663e8c24f8452959f00247b382e505ce0b847bc4a1d922227444aa845292a7095417382ca927f0b8c7bc493d801222e47b348bf921a00247b388bd807222e612a8266916b0954383826e90a7014c973484b90961894429438b859e003436f40378ece1e62004c009006e3e1c14c87e11f6507c60f981f10055088e03582908013088c1cf8f8f04e2) (q (ReplayFast.packedGroup 6 0x4060d88100933f190c2f3899e9f6706940d4802a943b1adc32d8a1c93bb277c4ee4fb1871a0f827c8c38d08020f826bec18d040d123624681b3258128761258a1c8307062c0c1802a92cb1adc4b24d798d6e28725fac6b70d424be25f4c4ef0a412f9635a846303c2084a50ec6a10d9526e62868987930e26964ed896a933f17f40e088f9930e276c47c49658cb6246249ec1ab03a524ee0788132924b202440886fc9213267c48449198d3e1b2a3d0c6b70f41244632a884c84d7010413548f58ca61a9c30548d581524c6a2b4c07f1232275c46442678ee61ed2006c7150f35000e133800d0012000c15d4455809600aa215c76d01520c6c170426780063e1c13387cf1f6d099e0018f87134a088e39e8be882e34d3c48740fd87861cbc990402d8e6e088a001c0091ece15a479b8039005a000c006825501fa1084219932d1ef2099c050890d1222275c4e8892511ae2554168875f0ec23ed40b88537018a04545fa41719f324d6c98c845481fb098c7cc8171085624344eb891912763de40048f6701fa3dbc3698f47005a000c7ac84b311e903f61318f9902e210ac48689d7123224ec7bc88d51f6e00b41e9829f01f923563b188d51ede0a7c3e38fb2927700b4001826300123d9c12a82db05ba008c05786f30ee60e749788f471f6e0efc7b7835300ba0a023c3c0b30d1915a6131893b0ad205c47cc456984c6000c49d85691ef23e643c3813b005a000c5fa47878f0e3ed449d842b121a275c492802d0006098c0048f6704aa35f47a380a30da63dbc1e9936f04de3edc39e82910f6e0074037839d0b2e1b942ad879a8f0f10ac48689d7124a00b413180091ece09543b08787003602740528965059d1e1e0018787005a28743b0893b085624344eb8925005a098c0048f6704aa028c36982cf1ede0d341e9829f1f6e03f67d9873d0522007407e47878ec200247b3870d085624444e889b90f0d24ee016800300123d9c12a842108663de47cc82ef0856243448889d713a224944dc893b1f6a1c343b082d1013a028c7a3893d0f0f14dc3c3493b805a10cc7bc80091ece3e641778421085624344eb8925086a10dc00182551af235f4973893b059602740518a1d927a3d1a49dcd7d1af200b421b843525ce10cc7bc800304c624ec00d80a512cb3d1c1a683451f6e3dbc39e83d3052124ee49e8f47069a24ec3b38fb6927b04ec4b280e492771e747d8879a917f1c7443e402d805a00247b38f9905de3de4016932d1e6e000c13180091ece02a47cc830926ed00b645f849b005a10847cc8a1d085522fe0168fa3000600347c88f99093a0e345f98be3090230522bcc73d0ee615e4148402d9f463e641318171085624344eb8925001a3e4424e8009005a0b047d980031ece22fc7da82791ef210944028be11f6e0d2439e8f4700d60a44493c3bf26b922fe1318171085624444e88955001a3e4424e88bf26ea3de245fc02d1f66000c13182dd0ee61efc7db45f58ed24b9a13cc76d05b900b614f8f6f1f32098c0018279001a3e441e180091ece09540b8842b121a275c48c802d05063de43978fb70ee60b720b8c00902e23d9a273c767065909be3b1834d01460b3a07ec00d0012098c1ce87ef077a3e4c2fa400384c6000c7b780fd053e3ecc035826f1ef20b940068f9100123d9c7cc837909ce0a441df83d31f4612749ae44e780d610ac48689d7124a1bb4146873d1f6e1d8c4028fa309ce008c49d44e784c600247b38255073a1084168809d127503f60018f6f09ce09bc7bc8f4701fa0d347db857b8e7a1ed207ec26f1ef2028c0018f6f09ce0b9413180091ece09547cc88bf07a610ac48689d7124a237416782cb0ec610847db873d0f6e0a442bd837700ae03f4107848e885700247b38255085522fe17280091ece09547d18425059624a449289d113ae244445f82691e6e1c341908fb4800709bc7bc82e5001a3e440048f67127a000c7a386d380ba0d1412a86d3050a1b4436b826900be4df2369c2551232246c4eb89d9121a249c13486d326f924f60048f6705ca09547d183c31f3200b44eb890d085709a41e382670e1a3ee42158fb480072f941378f7900063edc27382e5001a3e440048f6726324d749aa8fb2800700247b382e504aa1d8c1a3872f11aa0a0c4eb891b121a276449382cf000624f29bcc10900d218ea5f2c3bf17ca4dec7ac4957922611543f4c9bf12ad17d60b7826300123d9c1ce87e90fde3ee47cc87110bea0f1a9aec2550e0e20fc13483f3121e27644a444e784de3de4172800d1f2200247b382550ebe4d7479b83211f6a3e6438693791ede09a448689d7123224942738fa311aa3edc9be8f4706ee35e46be937f086a3d640ff92e0a6ff3d6410f8494a6fb028c1a282cea6f7087c24b48d5868e1cbc46a44e78786139a9bcc0091ece4d7479b83211f6a1c341378f7905ca09541348f990ebe0b940048f6704aa24344eb892526f20b44210936ea6f324444e88955001a3e447cc83211f6a1bac172826301463d1c035829107a63e8c24e9375884a4dce4388454a6df1d7c0048f6704aa0b44212936f1f454d763af826f1ef20b940048f6704aa00e4050935d1f6a1d9c7cc8fb7127a24344eb892505a20b3c4028421068e3e8c7b7936f87a6251249ec2e512794da647989bf12254d9634d860ca6bb002405c826f0ef6) (ReplayFast.packedGroup 6 0x414992c52b0b2d4bc69fd850aa5db132426588b7180d4b562a9868c94471a743634a1f8f5215fa45bc75b0a39182612480f7a7da303a07ac27704ea4d5a03cc0b925a901d659880f5180e01e403a819b022a14dc06d80f70bf6132427e9383181618244ea40f79662066c5118a1f037605dc20a903d0192235c00781df013e084207ac0731662066c08a8a23143e13ec32f875b0ba2148428e8c0b09d213244ea85fb01ea03dc018817700fe22dc46552e58d361b2a7dcc0450092182a567c0670c75277e60988a5181d276e0d7802a93b316943bf89d78a9215fc4bd897293ab1ac49f844d78bd6135a0ecc26103b127463248fb89393013497249c58d764bb2357c6af272509ae389826a937f1adc9bb49b588664bc213cc25f04f126a6130827893470984567499584ae4df22bcc2610af1148e12d8522932709649a3499184aa4c9210ac6b504290a0612b82808713096c1c4438784b60e1a1c2c25b07090a1612b82848513095c144428384ae0a0a167c259059d0b2e12c82ca85a3096416842cd84b20b32169c25905a5133626084cc899f1304267426984aa09a22c0c6b10b0117f62f385fc8bf3179c2fc42198d6a0862108c6b50421085e35a821691131acc44445858d6216122bfc6b10afd160e358858284db0954136400f93a2003a478c9d111e123364e888cc916f276445b498f93b227224afc9d912bd23be4ec88ee921f27644874977938a25da473c9c511cd22ee4ea88ba91d7276c475416993b605a24bac9db12e9262e4ef898a925f277c497495992b226d24b3c95912cd237e4ca88de919f2654467494b937e252a479c9bf11e51b7e4eb86de9167275c45948dd93ae237236fc9a30dbd26364d486de8cdb264c336498b931e19b2475c9910cd918764c6861c9177262c30e416991d605a2007c8bb001d5016396828784ae0a1aa01c1a304271ad410954018c921afe35786be89a7194c35184d2a7ff078c11681a7044d102e331840aa76309149d848f58bd623d2268c03f09a100b612f802c84df096413752b384c24aca9a4c4092691235613088d482031aec08052f58d764bd2984c26126114bbe13092eea5a71ae496947bb84c21eea26fc4c309bd139626184e48feb17bc3fa41738be205ca148c25f05210b6e13082da8d9b1adc36646cb8d6e1b2a364c6b70d911b1e35b86c68c2317ac308460b8bd6182a307c5eb0c1d14d6263853489c3130c27044e38986138a2cbc6b90b2d1b3e35b86ce85c7098417142dd84c20b72170c26105c10b7e13082de8b331ae42cc45958d7216522cdc6b90b35167635c859c9ecf00247b34f8f80063e3a1cec26307394aee35d92ba844b1aec11242278d76089a114c6bb04514f8632c93e09f6f08c47db442b84c210aa991c26126454b3632c92cca7fb30444498c14a7ef08cc9fb81c2a7f71d1442553f981b60822115c6bb04554fde0cd8b888c1b195430653f58d5a197c40a884d109621f4415875527a9183635385eb032e1832933d2710bee499a9f9c6ab01b608129f8c2110cd616022e8c4ef0ba21482306c8190c194fbe2958574a7db226460a53bfa77e30429d9c6a70bd6065c9d953eb9af608240c3819327d3032c01553e78e8a14329f2c88d18294f8e2fb8eb0a7c31adc34e85d50d9126964d28974a7bf261c28353dd8d3a172c2b7448d847212329edc6b50336084a9ecc81510994f5e47d81c2a7ab218442f86fca7a71a2c440496d93aa25b248cc6b712312f8e416881508022132205c82d08162142304c0f917c5064632b81908bf7179c2fd44d78c12134c26b879aa72319549c853d184ba0ed2460c00f132a23020c8c81f03214f3e38a86fca5732f8c35a847f25714f364b788fc92b704d4474c95b11d14f2e47d88e492f7277c4bd53c990c64f1e40a887ca78b1cc43d953c390c64c6a36ec89715ad071613086dc837b071430a81bc91ff23fc358858312b6260a9d4c69f0d6e08e49d453918bd64e42269c5eb09a5270e4e289c2a783189c31c884ca77f225460a53638bd61a9440f9362a723204c9c841918bd61a940c853bd8d5221fa499c95b126524c64e28930a77717ac0c8538d83324e329dcc6370c6a0f829dbc52b0d190f7e344857687bb0f7431c83dea76b19d433b8444a767207c306448d8d7612329d8c65d03560ffc0c681d2a75f1adc9d453ad8b1a043a999c5eb2665253e4ed894ea757179c26585f8a753197436553a7875e081a9d2c1e91af54cbe2f5932ea74706346bd49e393c626064e28980a74301ec0e14337903e0cda9cfc40f03a106460c8860c9f6f078c7db539d8bde1a329cdc85f10f94e66416884ca72f01ec0df53958996451a960c6bb25814e4e32285c30d7d4b0624492c0a7231a9430653658bd64d92485c95b12154e3e345887c91f7275447d4829905620a437e538d831200aa9c5c6ad25f3218c43e49cb93a2272a7dcc6af03c21afc4cb89df033611e47dc4901a5f224029c4c34d245d4e1e2f586a30c194e162f5860c89a7134c304538381b61aac9c0c5cd0a5615c2896c7150f31448689684a722414dfe2f58608a6f71ab443c537784921b2a9bac76700194dbe0cd8be4a6bb13cc31d535b8d3e21f29a7c80b102e1bf2996c38d08814c86356887ea6370e3422253198cc6074a97cc9df132d3ee648082129f6f1aec24581b3044d)))) (q (q (ReplayFast.packedGroup 6 0x4f0aa40c09300554f0e0f493c2a8ff1d4c3ac86fca8fb1c74a3dc7670df951dea3b8c3528f3226461e5477914a223461b547580261aac06889baa7ef03c49fb8582a8e71d6c4285471825a084405c946f83b6082aa36c231172151ae335854ea8d303c4108514783c2451a6bcc24715ad17d629686ab0ae215bc0fb85f4966735e45998649185935e6321863d16692b4e1238ad281ef259c48b407581ee01d432e8d7928cf01d412280f6a8cb1c7c27154638086302a2fcc5f903321542a03d407042151862978576a8bf3054105545d8c6a1482a2dc73525955166277859490f34b149ea8878a8af013c27054558d1215d2a29c10300555146272871f0ae94f4e35693d2a89f01ac148544d907644d29e9d3d31af5512e35592dd040d50ee275943aa893218c440544792021afaa22c39b0fe9510e3ab86fca87b198c20f81d4a86f1c9c9ab54318b7a1afa0ebc1a703ad5036a0685fca85f17eca06d2d913321afaa03c61b0b014ff623a81e128054fde3358210a7cb13bc2f053958ece1e6a972c65125c94ae603282bc93bf1a7497d48ff90c621fa0e0c19b01e223fc0e0407580ea277c07b896527f926e62658695137217ea8a3c47d27b5305602784e29827066c07881bf182323ec9ca4c0d820e4bd2605c0a501c93026350820893bf304c4ef940697fb13ac0788bfd2729301ea0685fc93bf01d45fa89de97fb25b42854bf38cb21b2a5c4c05304092cc630d81c295a31a1c2bb4969851a20c43a148c7905a2142411c049013501d69fe80f7046625a49f2914701ee1b143618075181a204c9bf942f10f901d65988b8900ea25a460493e5228e03dc36186b70b3e2b4432186951816301c03d84cb118e18ac411882d17e63054241897117fa078442c92b9120a24244b689e50a1a1f1c444497183d2218ca1848c7966201d4568807b0c86451c362859f284a1d1428693df12e21fdc463884d07ce4fda605c96918122cc40cd914701ee1b142cf807515a2173c3ad8c0b284a149c078882d17e6305424187a9286d25a68a380f70b3e01d45688b310baa172c6038c0b00f61934275944318221d2c2858969022225eca1e82331711510e07b8233228e03dc2ea8c070b96302c2758b310c9a01d4568807b27ca167c5c4819b01e24e544b688fb0a164fdc3a283e728832054425543f80c2026aa1ec19b287703c44ea54399032105442653e5a7ca304aa1bc2170b0650d64c08906a6bb01a49ae5433a7aa1a32a18c87f10fa1a3438e876b0f3550be430887b0e3e1e6aa16c815082a212aa15c56501c950a63bd80b90aa1509e9be851ea84b105442854238ade013c27248f98e4621ea0dec8f90379508641783910fe9506e95a80e4a28f03dc8a3869f13c64ff2a0bc61d12de142a8a3c0f70d42278c8a35415808a026aa03c89f18214fce0218570a7bf14344c3c9870bf14efe0d793f2a72b24144bf89d4a7271a844f152ed8c361422898c04301ca006c04d4f598ca64eca2c9d2e10b2614d2607c4ef0b2d25de38e87988ba314b4346407580ea167c4bb8c0f283a25dc03a8f59181216dc60385a51816196404b85d10eb6451a4edc1b513b53d664bb80750b3e1a743668c0f849225da4f1c65b0d8d25de60793bf181e01d42e085af180e302c04b865f0eb617422bfc9e30afd182626585fb0a9206664bb898880f3040409e80cb01aa3d6203ac07501ee176c603913118221d2c2e98c0b09d62cc432685d91812182403c92ed0d3e4bc46068651103e06649bf8c150dc21b8c38c87a90f66455a978c69509964f7c2fd52eda262451a8a9c197104101e62ed8c0718221d2c2e98c0b0bb2451c34f8c07181201e46068651123101e60ba84eb0c9a1a54265850712d608344ba8078a28f505460849a58a0e26942a4513181ee435632d89bf8d4226fa7acd2f5144b06b40154a21a276140c89f49e18cbe1d6c9c9851e8d9f22ec4f0888880eb182403a87a1181a4e5486a941b1822288434f869d182630243fe915310a6451c2658c070cb21b3a510c6090d9a01d6510860921aa01d4a0b4a2180ea303459891310c122884512817503763d64041808d012e4bc41f68bf30d4e4b7497682050c4e032c01593f3871e05ca978c609166244c40dd81751eb2025c046808300ea30345108a2518221954976c6a725ba182c9c293f3116f1c8c2714075981e2cc4324939500ea44c434786bf13324b64a034075981e304403a93950d1e2cc4324913107ce18247ac86bf012e26644cd8c0725b225b447d85fd037e1fdc30d92f080eb3044607868f1662192435f8073272a266496c85fb25da30244cb897b0222182445b807517114e562f991310c122cc45108a2502ea06ec7ac8083011a025c96e8c0727e64e52a0fc52b0b29507634f86cca72b30242709394a837196c36751318c1244c4a0cc6a10d99505e0cb8c0ca263303c89893bea68f06b40b948b7932e26644bd92d90bf6132497688b71812301c35580db270615c49a3815f181614940738580a263182420a9130a82b227c6095413a66222e2001c00300120ed2a08c69f0cb21b1aa07c71909c5503647c81bea6570a2c995540b8d36194436354098e961432a03c8390bf94fee4318444a7e30e9414c83e2a7db0e341ee53938c6a213a0ccd37f270a0664271537d8c6a21429bbc05309c54d1e27484eb1816) (q (ReplayFast.packedGroup 6 0x1252ab7c6b90d762e8463e80f115cd55b633f867d0d76271424b8447189b1aeca564adb8d721aec5ca8c4d01e22b6aab5c78d0df955a6052810aaacb09c4ab28d94aacf1cb41425565862638b418d8e452aca558c3e28e48aacb0c4c716831b1c8a1f5c72055558d721dccaaa55638d724f163b993c4aac30fec1f2555f815e1eeaaaec3b10415556e33f866f0415556609c810eaaaf19fc33e955693cb18f44f25557871a1122aaac73d0f79554e4ac892291eb23d41ba555180be0b3aaa7c6b90d7602bc0358112aa9b12143d88efeaa97198c4284b8788f612145c35549807613344b080c2aa8f1db418a92b2aa171d9c39e950aaa8b00e47fb48f591ea0b3aaa1c96711a155061218202aa7f1eb42d785829a3316ec68c553d8b4a16ac68d4d198b5e170468c553b8ece1e5aa9cc6550d4a204c9bf54338d5250caa9bc5150e32012427245f98c7e17e2a9ac7150e3a21220b6c16d015a00aaa99c6ab01c6082aa98d02522e60c2c916552f85ba0b8c054832e939f1fac4e7552d80921c6428a84e2aa571db439083190f3554a60c7860aaa4f0b8c192552589f61d7247cc71f11f1548e8be8307206545e68bc91f5231a0b9c9155179a2f20ba417d916ca2f345e417791d4aa4354848c6904d05fa48aaa90d521205a0bec7fd5521860e0c048bc551faa3e462c178904aaa3f0bd41778ff8aa3b47cc80b830722d5546e1de951982de0e72a7dd51929f6404c1798ff2a9f70be4a7d5519a09e463c17891f6aa2f545c17a830722dd545e80d82ef1ff954561a182ccaa270be49425511827605542cb550f843602b4084550d8aca17828bad1cf22ea0bbc912550b8b1a1edaa06c40d06ee12e2935c63d281949a693487d324d5542620684b8aa0f20fc81b550591d22682113c237044d540e31e8900aa03172c36354ff849e2462a7ecfe305de3f82a7dc30b22c953e63b982dca9ef0244a7ac0870055513e39e944e957b171c2dd8abca9e7146415c851a8c3b08c430e54f18b0653be33386bea9db1b8c3db54eb83d2082a9e6c441088a07cc16f450d8c9e1d2c03d81c3279a1432a74c1e90411539e961887ea9cb19d433b8446a9c714cc01554e182e600aaa6fc6eb0eb915fe240857ea9bb012c027860a8aff1ec427585270afe222230ec1e3041108364c0861c811b079c0f2808d010600aa101c2030cee0832a6dc0a50219534e1be94d2a7d303549f454d78462535aa6cc0f709994d1e0f59346a9af1ab4a6ac1e3040d534e12384bca9a31aa4a67c79510fd533646789b2a99716342f054c98a4e160aa63c89316f553164498b1e975706745d54a258362289250fc5b70a4e13ac50f54bf8d3a52faa61c7b120f1530619793090649505e449889f16491ac635884eb282d52fe2ec86cca97b1bcc3cd54bba90e0862a5cc1e9040d17e634a84cb0bf1304e2758c12a96f4cc446b54b1a96252e4a5b91cd060e4032a5cc2e705fa0bec80954b785de0bc481254b1a96245cc7f782f522bd52c6a588fed06024592a5ac2e705fe0bec8fb54b385de0bcc91654b185d60ba47f954afa46240cc17a91daa95b52b4a57848508f62e8aa57cb9308fa30faa56d2f108ee120c5ca4c97a95a325c65c847b188952b69788c5108ea2e72978c47f08e612045db46479126337a320c6470c81274e02993568c131a5429392f10fa61822367c4eb0d9d21064e98840982701ec60946418c82193c5b747358e6a1ccc31d45fd8d1e17f2a55c5b7137135265b886491a9152a665894a7912632d2a4cc7172931529635d8498a947132c2fd5071888a4bbc2204bab83362eaa7e0c31b03893cee1bb832e91eb26c449b44d99f823cec0919070832b13640ca88f4a76b121c1c693b497bf120c2428bde920324044f254a18e6e0a429ccc013013510162029398a93f18fc304549d815e00aaa4dc4870971526638a887aa92f1d6c60d549586d604caa49c58d0bc552463ad85e4a91f1dcc16f49418eda2502a43d4350b09520e05482dea8db1ab49e44fb1898e1a3260bcc37111630ca600c40d05852cd6450888f18752cce22e84b895a7121461249e58d1e1afa274c075049601d459984e928ee279459a8ad3182e01ec7d882311716066c3568a2b145a30dc9e48c01228e241447d81c307ce2054425887d0eae35e63a893d493cb52344f28d79278f22646184d7980ea51dc274948316661a3c44c946d183635e42e0807b0d5e265c4cd89a1022223ec47484050d5a066c0df8175291e521c25c835f026a02e4105868b278d523e0f48487041612e405c835f0269520e5999482a91b226459c548393ca226441a948328da306c6188c0517f61704347944727f9522e3ab884aa9130dac0778132a90f066c22e93db042e07840778be0a90b11fc612c0ef042d13a6274865f184a3ec66198c2d912630da612c65f13cb22ac44c8c3a9213189c31284871f6122ee23c821489d32ccc03a9477290a2cd46168ad304621ab45c58c37112630cc2748be317ed13a64498c3303361ad42f3882709064f24600914710b2241448389091176239c4f284e911121e8c3e687cf0f52309440a887d10f61a1c430859d0b2a039c2e481330f3601cc3aa871f0a3d52164558899290a2f8c61d548596722ccca418c311af251b45fd8c050d1e171c0f084750d7e24049ed54838d5a4f2461d53c3890e) (ReplayFast.packedGroup 6 0x243448a935f11b20e1400580c0aaff38d477588bd0fd624349af8386aab3119cabb8271019a0b94318863307660f8caa7957b022a55fc71a8ddd007222f404f9559122955feabd83792afb12a42558e90aaf71adc35d818d04a555e635d8496aaef0334337867f01720822ab8ce150d760ff425084971c2d55b670a84a91c21559633f867d0c6218cc35d844507c6125aaacc8d901814c1e14783e29e133b142568e9488ef120c23b8bb09d7f1aec6258b9708fa318a759c6bb09293a0e02d95749b6f11d4663476586aa0d446e9954f1ca5148e1a0833b1bbe553c72c43c788f211ec5e1438f9162226c4538d58859b1aec237846d08c22eda066c6b9078e36dc172838f078e148c0668033117224349a6890f126e09c499f82cd00e60d7c3b295552ac60afa6fac05b050d370635b8897115f22bc4518d58900b12ac76b476585ca0e3c1e38523019a00cc45c890d269a243c49b8271267e0b3418d87db1e410b361af82e5064e0c946e08df50eca55cc35c86b70d763b9c731805b05020a141df86d7059a10842128eff0926126c1ba811502523aca3b2c6b90d76201435d8e831dce37ac08e876506ea1084213842509363afc77f83d3092537d6ab98e869b831ae435d8df5014a044c087806b0272381c1988e0a8a470f1c1c7835f019a09c46e083270a460c926fac6b91bea4c1c7848dcf0662372a784c3330672393a6face87066637aa291d5731d0e36146fa82e50a4637ac3698e630d721adc1528f1b0fc63acea868f128a471ae435d85229d3b04540874e838d724c1a6e0c3c71b820c6cab98dbc9b3355546cc4dc1878e0e3c1af82711b820cba700c6b90d7601840894dc19b8255cc6c28df58296388a6e0c6b90d6e55cc6c28f210fae1f7478d8f130a2e178a6aec3fd092d2e9e24f84a31d89201603580a502250f1e3e7838f819a18bc31886330c420e3c1e38d5d121a4d344028315062636ec6d58ba71b3255543e08dbc974f0c4c35c8ba71b1636346dbc7b91b79363602e83532ae92e9e18986b90d7602bc087811306f6015c24b87b9077e36f43978286900b03341e38d5d121a4cfc1c782e50d721aec4028dad1cea55cc77f826f2a2a377a402c0cd1aba243499f86b90d76119c1bd84b3021e20144e2c7b91c452016172880504de362c19087c11bcd20166ce83210f823a0a233c6bb2ae2125a1e3c0cd04e20b9435c86bb1b42119c1938e67078e24349a6933f2ae63abc1378dd3014a044c03580571ca60d1caba4523826e043a233c38f1b420334172831b1d561c34134890d26be3a6474a86bb08ce126c24b8495077e148a233ceab0e1a09a448987e901523a542338eab0f761f047574523884210cc7468523070e37d43f58eb3075e12a4748446788424dca1c7c0cd04e20b9433f867d0d7611741c78421088e11141c688051b423a5418d8eab0e1a09a448987e908ce27146248b9308e2114a4e2c6b9174e120c2348c7d18c610347078e910786394caa795551ba63abcab7857d13892e9e74a86bb174211ac9b944678d762e9c240847f08ce2f0c2068e910786394caa795551ba60d547574ba78d721aec6c68ba7175e1ec42378eaf174a558caaa8db1881a0af26c6c6b90d76121465780f91ba655647074805862a0c4c4028d8d1b6212142368f3b194536c66c686bb175e3cec2378ba49b1b1aec240847f08ce36da402c6bb100a36345d0846b1c01363624184691b19201635d8c4917263cec2388c40871f09c4402838f062a0c4c6d88dc11d3a31542368f3b198d3a766e08db108e2121479d8c4a9b8336c435d8bb7172a11bc79d8bb09b631aec6d88dc108f61194700cf3b172d37066d886bb174211846dbcf3b178536c623e846308f2363679d8c629b0711d462a438f900a03341728da11d2a0c6c755870d04d22434489934d12960e3a4e2c1531d450e3e054826105c61eec37586f30dea3abc4e28e532a9e374c1aa838f003a0a2c1ce8c4d1d1a108c62a438f88ba18c43198291077e0ff41f08e91071e12741f8802b0086012c6b681bb1be9271635c86bb0e5e0d44142805700ba044c6e94805819a09c417286b9138a368474a83271cce0f1c486933f100a1ee475743c784aa18bc31886330c4209ac45c83c71d3a00f4759856b10a637d24e2c0cd05ca1ae435d89c51aba24349a6933f1b063634402826f1bba0de40874d8d9b1a1efc73f4d8d856a0a7c73680fd1c9d360e172956d100a36741908e829abb0954172826b117209a4019803d0e0e1c443868db71b060c846d88d5d1b1a55946e04d839b0638047928f092acb181ca9b49c5819a1ae44e287b92ac936de78c83211b6d55b677183211b51559617286b90d7636f47438f1b1dce0c8438384251e4209a43b0890d267e0b341a48deb2a2b04ec08749c5819a0b94ab98dbd1d0e3b9c19084251e421d843868269121a4cfca8a829f1cc503361388d952aca033247ac88f18c1033606686b901b223d43dc8e4891eb38d471486b90d76043c4e28dc92ada0d34aab849515b6109471c40cd89360ddc71482e50d721adc35d8e2d064e55cc7248763066a03340878dc9014623d4090950d1c7d033619a876305ca1ae435d8115019a23d41ba8005014624e46e4891d022601ac71295758e5e0a12ab9c6b90f71271671486b90d76043c6e4956f069238e44e29571aaae))) (q (ReplayFast.packedGroup 6 0xf926fdc9c50c6218cc14e82b707ca3bdc1548dfb1c720ef41d9803d0fde0e74383816504da4da40bd4f139e2609b2ab8c0a905b55586038802aaab33bec2158e74aa9f1aec1498e4f092d38166c88e05060e38529ecc145021d0f361e684969e031aec6ae4ebf9d7e36846d482fb1b293afeaa78e2d060238d20b8cebf0cfe19f43378f0102e24f62aa7c2fd060e3a529ecc49b0d7611dc20084969e0319fc337820b0936002c33f867d0c5e18c435b86330cde18841d783a1075621f4222847708020b346d58ed71e0238e44378307186a227461e417182e221f29b8c90d04d93afe75f8dd49d8b4c741404ebf977a126c76293710cfa18c433786211c96556c0ad93d907523afa9ecc49b0cfe19f435d8eb3076a112424b956504c2126c005867d0cf618c43378621053e0a34428847710fe203c40e876d0f361bf42618570a6e3556c1d28eb30526559275fc87d1d7d3bae0f093da9d8f3bac18583071dc527164e28e99095a3b1a98dc915119e01f2792c8ef11953b167628ed709523b1a762c4a1094a3b12789c8cf12293c26375879a9dd738d41868e449d7f213423b4ea7a69e2132748cabb112a2a9a746c88f1a19370635b86211b813756abe8f089b8329fc53b8895111e29e45f18a7a9b6f1adc53f8a7b111e29da23bc6b71b82390445488911aad0b3635d8dd5059a11dc6db8bc28dab1b541c44e538ec20b3a166cc4d059a328a727c6310c660f941f189b508cd390635b8e411b82356c44e8d549c831adc68b8d0f112a344a703cdc51c0e0d4c71248dd8f5231ea1e3c6bb059a23741e389349c4b1adc6488c891c0322546464d858d7632445cf8483188d360e64788ab1915359606c82089abf12cc7054ba7974e0d4c1a38dce974f372c1a68e4e972718c4319956091bb2e4c166c2cd11b92e4e35d89351762284e2428cc6926b1aec6318ebf0f5e24d249cc7a9173124d64938b9708d62e4a493c4710906310246ec6bb11ba31542388b9491bb1aec23184651741233635d8c4d1742360c624486d8d6e21b464588a1191d21b6447888b190d1ebe33f867d263505c61d7820a81db21c471040cd819a3bac4368ee2819b21c44378f2480174f6400580cd01720b941388377081a0c94ab988dd01da37ac3e78dd281db233445e8915119e236401c86b90d6e027c0b880ed02320ce41a080c51cc614dc3f087e51e363c4c15285dd1b0a13ec1c1c05900fd03b60b8809f119a22f448a88d912261fa4486934d00723abc74a8d8d1ca603b45d340c1822e0302076ceaf013e00e412a849b0d721aec1528ea70e0e1cac22980c1084203bc07980ed294a2f3c50983d30f5e22cc74683830dbd05c646688bd121e24dc48a88d912261fa4486934d0072126c0b893711b1a3a4474a8e531abe0a9475384530842249ca5248cd9c5a39246e4834111992376aa780af1c020aea466ce491c5a126c35c86b7013e4dc408c8939126a24dc48e88cd11ba0e5c6c68e251c823594017805900fe031407d84fb0a6e16842ee8e3e9c83392471682a50f9639029ecd40d001505c60b88eaea66f045c02c807c9de73bcc6e783551d0d3bce1a583491bd5387620893d882e339246f588bd02e24dc2708d34d1b1935b63378621074a0e9c9c24d5f9ada374c6af812306e935b604f9337174f030408b8d6c8a474c7445e433fa63a3632005c00b019a02e41388523064a26d419f88052a9a27165d38e95093a3a424dac6bb08661252291c33f019a02e4291846706f2392c70a8e172ae21d9624e8e108a47033405c852306f2392a291c3150d7227143e08e20867f09c406680b905ca1ae435d833f06f2392c08787b91c0a371471188bd121a4d3499f8d8d04de381c705829f062a38743df8e20867f033405c8271065e0c943b6800b04c619fc33782090416064c0c38e4b2a9a55cc19f82bb058a26d4aa787150e6e0cf451d86fd07220e5436d82e2867f1ae435b86bb027e025c04181592ab200ac16a8495067a317462c8ebf18ae16a4779433d867a148c19f87648a47148c74c433d9bd63bfc19e8eaeaab31ae435b86ef14d629c453b8a7f14761ef42d487b11e25553633f866f0742082a5dec67f0cde0822005c00b04e2033405c86b72aee392c1bc832f064a1db41308bbd2ab23444abf8d0f2a9a222c686554d8d721adc67e8d1114ee10541da934f0ea20af4146873d18ba55e4aa6557faab2002c138957f082a20541da557f8d6e34444498d0caab3033405c82712aee392c1bc832504c20cbc3b6800b0d722264681957f1a2e1e5467d86912ab222ac68a557f80161ae444c8d03019a02e413895771c960de41928261065e1db4349955911423452aacca7f082a0ecc1da81750fee20649a78d0b0ea249ac16285a9012e33ca5dec00b0d6e1aec5e188991779002e06680b90cfe19f4abb8e4b001655e422283791baa201275bc7111c5f1fac4014dd58d7637545d1c47108d611945d14dd58d76375464d8463175d375635d845f08d22eda402c8051d31002e1fe95771baa18c4319800b07c1375617280cd04e238bc45e891511b200e405c8dd51c9719fc337957b0415375608a8eb70182027c6ea814509563a32005c6bb092a10841df957704e2033405c82e50cfe1adc337955907fe094c1058115075e55fc0058e4b0fd60e1c9af895110de1162005c039117a) (q (ReplayFast.packedGroup 6 0x18c433e83a507621fd413b825d0cfe1aec22288cd0eda24e401386fd2aca0a3424b48cd8cfa19bc44086310c42233249cc00b038924d6005817100ea03b47078e15126a0ba41818e0b1baa3882233c00b02e201d4076867f0cfa112423386310c660f841668e991dee3b5a49ace0f1c2a0c046c848cd909a0334720447785ea36b21e3c89918090d5635c86b72a1903b635c867f0cfa03b41aa845d126a111c1e38477172623341be82930f723bcc4ab89391bba0bbc6e449398d721ee435d8adb2ade109423e89391dcd255e35c87b91de61aec6e78e8715b655bc3d4847d1731233635c86bb12ad11de35d8c4d119a26d4978847919350d561aa80ed08ee119c25986b90d7637144abc37d021d11de35c86bb1bbe043c0a28e1686ab0d5407684772ae6255c1a68e751abe119a4abce871dce0d141778b8688ef19f435b866f08ee21f440a886d9b0622644498c8688ef11dc35b8c891132324223bc6b7111a229464543cd81e231da1aac0ed02e2002c35b807506aa12bc1e68bf111322faa1e6c0e70d7218c43109573079a0d345d38e6d053e214473f883f184e1ec461d43cd9d0e0d14731829f1da61ae431886bb0c423c6c428883f184e03e45c6435581da39d40059573079a0d3477f40ed82e2002c33e80ed08ee551c3b6957305ba4f3416f84210f5e0e5400d802701522e141aa8e391dae377c77f8dad060e0f341a98e5905221b843cc88bd10d6255a1e6d5731dfe1ae45f387a917e10d5600584772ae61db416e80ed0cfa4f341ca82df004e2e140549547126a21b41aa8dc9060e362a1aac4772ae6002c3b682df01520b74076867d279a0e540138b85126a21b45c7835507992e3e6de83071c910f3607683cd110e534cab74b85855636ea436d5732a8e37747738b8f110e1ae4ab78c7d0afa38540ad8edc88ef03b433e866f10fe11dc49a8bdf10da37747718b8f0f022e125c7c355069e3b9caaa8e5690db2f7c23b83cd01da2e3c6f3886d06aa0d3c79095551cc121b6337867d10fe18c43108b8510da104425d88512ac63c8444382472add2e3e5ef80ed08ee24d4337867d10fe002c1868309171e21c45c24bdf81da0f3435c86bb29a6043a5c7cb8f1b92362c14988d51b960d446f54b8f86aa0d3c5c388d51b312e1e72482931cc52e1635d8d85173e32443d7847d18a511de337867d10fe03b4005867f0c62188476b8efb10e22e1c5c283090152235423b8e3905b63bfc6ef8293088a39641d3839f06a621347124b878d721aec5f78c3d18522e3c3d880f91dfe377c5c1c773256524d600586bb126a2e0c5f88bdf08fa1ebc5f0493580161aec6ca8b91126a1ebc5c34d958016121423c847f180a1ebc5fd4b859b5a365476b49b58d7623349788c4d175d24d635d8b91170612045c243cd81da002c1e689b511aa11dc0b88e171c4637141aa89349b771db4130862f0c620a4c39087430df926d61e680ed0cfa19fc4da84451b7655cc005876d05be009c1ca82610c5e18c4702872105561bf414987429b7719bc005817100ea19f43188621177a0e7c1d380cd1102213472049b5801605c46dd8074879b002c0b8807501da0f340a889b51b770f1c16e8dad1dae1db46cac30d1df526d600583cd02ae05440b8807501da19fc33e866f0f5e1114aa6955b074a0ea45de876d05be006c4da82c10e2a4d124dac67d0cde0a443709344879b098400586b70c661aec3108e4b04a655ec054841303aa0b6c16f8043010e55dc9b440ed8d7603b42598495136a0f347809564879b03b425989b50d76125c24a800b02e2519c1308293079a0ecc1da957b02a22ef43b682df004e1c7414686fd101e1e625e6c0f317992ef67638da91b2a0c246dd44778d721aeca8a40ed80161ae431786310d7619bc3108477054e09dc14982ab2a9e0df43dc8851021e1d0c70394a501da09843b6952b05be1e6401392f9101e4b12076c6b90f7219bc33e887f177a03b470a4e078d761ae423b82a72a9e0df408786210c620aac42887b90c660a4c005867d0cde121c1f189a9074e21fc0668bbd9c0e388a23bc6bb22a611dc24b83fd1c9d11de8a9826100161ae431786310c661aec31084af06fa043c5de8d771f8210cc42883b3056e01c423b51538c62188414d829f10a22ef47e0c261001619f433780a91aee3f0416f843310fe1b8c37983b322a60ed2702c00b02e2381403a447784c202a402582df0dea061c015417188ee05c4ab655798cfe19f435d8497088e37560548fc082e311dc0b88dd4938b18bc31986bb00e20a2c24b476584c6098422441718eca11dc24d817102a255ec31086330d6e1aec12981d505520ecc1c682632aee002c33f867d092e111c05482df0dea27123bcc7790df94c5612b9314aaef19fc319839302e511de3b283fd082a05c424d867f0cfa1aec3378497088a111c1d180a91f82220423b5559a63a09b2a7ac38d092d0f3633f867d0d760f3422253698dea00aa6fdc2e71c691d9635d849b092a1d924e2c17109361adc31986bb0c4255ec12981d5008653d2402cee31d2a0bfc71a476589361d941e38ed68ecb20144e287651c2d2716402849b1bf6385a402c17109361adc35d89c51bf6104c129815110093bde18182e92ab137ee1fe82cc938b05c424d86310d6e18cc35d8621138a0544129957b037207546fd82cd053a) (ReplayFast.packedGroup 6 0x48c42fb90e69de713cc038445f88c6117a776c5210a363b5e38c93569da70794131839d0df24b726eccdd91bae18ea587c5bf0b76169458749878bce1a544754507930e141a4dcc5b70e9626e2763c3bd07661fbc1ce44138132104c0e84eb3831e4cba755d3d32852080a74cc6ad27d511566bd818708aa082273fc197040d39d63508651032e4e125d7c5d30d92188c31385970d1208920d8c695294505ae0d8816b0055117e22f8465175d39b631f94aa80f3054c03c45938ce6164a4dcc63f13712a3e3b68a8e93c310344f04927890a249a731c5af2a793986347926a9cb31c1c1344e4f85ce52ca6a4c6411a9117a60d1948482d317a40b449398d4224e2303c7230c0d392e34e9500844f069c1134e498d5a53a2722c0af05b524261fd890884d709541354279862a09e26bbc2611aed390631e868f285d08de0d382369c731a8471048cd8ca223320b8c24502e138d632e94fe93c71a7c4f14101845e0402716c863066d38962cd859909ee538a711c1e3045a081a4dac38d04ee09d44da4237846e4b022c9c0b10b25388612492fe93af149c4eb49d98a4e1a644ec4e17877a0ecc3f788209c0f07bc35d88630d521a32702c1ef044937ee03d94948c17130c35381970c15127e890849d093e44726f3c6ad1ac9377e2ce85dc9b9f205443d4dcb848e36f26e4d20f24860ba49424dc5848e063410181d1029a12fa6e0c6ab27f136f61be84be946728a45198783152536ee10094fa9b6f1bd437387991abd36b6356938f0411366635682089b2b02e41014a298efe1e045144d5f8d56357a550c6a71541364626184c727b9362e328869b26fd30a626386f5098a1bbc2e98c289b0b130c26286590bb6025c28d4d838bb215c26b6c8690d19357e26184c701b615da626c6b9150130a63da8594982f1ed42ce4bef8dea1b9c9634be78d1621fa5f0c7ad0f52293a5efd51f2a392e9e3458675048e081a5c9c68b1e992e163458d7a95130994a7d83092a2d2a1621c868c950716e42fc4a818d5a131c2f68a848b6b218c34645a98b52168c2da8a828b532a242d48a809543195ca9440958986131404a86610a35271644e8ab88bf71bf452885fb114a22c444c8abb14fe1bf45c28ab91542104440a884b27162e4c4e28a1b29ae08c47db9519097e2e6615583b4938b2054356887d0cfa4e2c534868f13ca265c08893fd14ae271450689d1149d2e4e26185c70b7616bc4fd8a9527062a6a5c2c4c32a722ae24e2c6630bda131441681ab0c75084ea8182128bf71bf42fd89c4953b1ab45424a8f862a1e6a542c86314ef07a43464a059baa11222fdc5fb15b527861388377058917ee5288aa3098654e440a8a9d0d5a4e2c43e887b14c621543458aab113629dc2088231048e090c50a89f3140a066c8a381e108fa190c4818905129e4b6447d85fb09d22a140ba81bf00e601ec4f04a8594c60edc1c08431059229022fdc6ad098654e454e88150f2a2a3c2fd8175077a0c8c10545fb8d2a190c26185fb037e132c03989e193c22a124e2c6fd138a29dc44d8aaa938b1bf45c28b9314a22a8c555888d154e0ddc20884bb0052205443d879b0d524f241ce848b0f6a0df44e24b938dfa29445518411170a2aac4468aa7102a2e3e1da8b878556212a5c2c6fd14a22a8c59ac411097d2b6e553888d155529464558893155527165208a15098e1314013802113e60424077859d20f21eb454b49a38152268a4dac3dd05160a340f892e90889255e13883b48a6703fc29985969273174c12486cc919b1a6c30546078c0e1392337c813271518ce3a894428c5f1cc43b786fc82e31a849d7400b8cde033407684bf001603b433780cd048612fa005c00b119a05c433e86310c4213a4a1c83370c6618ba49ac4e50add23360768ebf067a3754402c805119a39c417d8e28919b0ba46fd48059d2a38b41778e668cdf103406646338d6e2cd460b462f8d6e30f461c88951869119e008801b01c90cf6402833d05f60c24755433d9c5a0c0c72242cd809e1c7c9b340cd81da002c0b88075019a3afc1668e951c5a0bbc1848e671baa3aaa166c0ed001605c403a80cd1d7e0b3471a82e9060638a46ea8e44859b03b4005817100ea033475f82fb05ce20146ea8e70819b05c433f862f0d6e18cc35d866f04ba09d449a80cd082610541cf83ab052a0ab41298173041604e406580711271033633f867d0d7603341669557092e111a166c0cd126a119caad800b02e201d40768eb3067a0b3476b8e7505d23a6219ec27504ba05c433f86310d6e18cc35d862107ca4cac9df8dc1052e00ac0ea80cb04a50336066800b08ce55c4aad40cd926a119caad80a904ea09dc12e80ed02e219fc33e862f0d6e18cc35d866f0c4255dc46684450f5e0e9c6b6895703aa094c09c815301b64d5c28d89b5005601c4aaa9579067a22040668c60936b1aec53f8a1114a229d45378a6b0906132c776495784ea09740b886310d6e1aec31082b10296213c1298087127300ac53f8a77112a29e2466c93508ce556c13a825d08660edcabb81710d6e02a4466802b14fe29dc6db8895102a29e2466c6b70c661aec31088cd04a6021c0ea48cd829604e44e24467874a233423344778aba4d2a233c00b02e201d433f867d0c6218cc22484671d660f841668ed708ee39d2466c3b1001624e44d488cc9273))))) (q (q (q (ReplayFast.packedGroup 6 0x585694891fb05da48c29c7c263271d2d1e295859887df0fbc5a355cd8a5657342ce55b78b6256da9dbc6b9276d2c4e07c8b12ac1f583c672560790c6207c9d986212c0d584e2b2855b0b295836355960cac234b443ae560fa28e22ec648560b903e582ab06c68903ee15dab05c6ab032e184419b887b0d1615ac105560992be26ba9fbc5b127ed580e0789602abf31a9cafc56078d5607a42f595f9032e269c3085439830e50e2b02c0ef0f5a580e9fb861b0b094d9e9b381be9177078445d55ed8a561724a2c54ef8a561ab43ca80e310fe21ec2ba85c92bd9160648381111302265ca778580a90b52144cb55fd88f257f2af6c68b0d0e57b41055601842a0d6c4988906a8631a44a18539d8dfa4ba49ce55ff8cd21afaa03c0f1280d57f61b182c906b557ee10893f70cd225ec4cb9400a9e3241c0888981132e53c245dc0ef117557e60cb94eaa8df567c2b85333903e065c19b887b0d164cca1ccc0b902ea51ba0b9c39902e533a62d78ce8abef13d431d55f58e3e4d5a3b2c1e90ec957be71c95eeabe70bcc88755f18e1a09a2af7c0db0bb237043449450abdb15dc303c0530c0d57ae1458070a6d34b144404ba388e22e8a251c18d0405127624e84a3223d44769b480d522393bce1458ef2a273127c89c55e984c6098422055e791f24d5a9bfc71f0e3a4dfaaf2c98312160842a5dc5ab09d603e4a5d53258b9a4c92af1c47918c557863758798999317042d78cc8abbf0634aa055dd8d120822aedc6f70f3152ee23c87ad29755766030802a99af066c0d18b4c99a300cc1364ccd999a335c6685451a8a215c2aebce59263a5012a2bc55f28ad569e2ec87a098f749840994ae598f603c45724e7fab4e08521b3c367026524f63538e7e87ff0ffc49e55d585aa1122ae9c38d07665746138837e8a6b4ad429a55cf80d60422ae6c6290d19558e0718208a26b176489a4ecb8992558a6ebcecb1d1e04846eb55cb862e514aae4c2e52835571e429938aab8b1c7c26f55c38d5a53aa59ec0ef167956b640e880f0df92cf60788b3c91af247446b454f8b7e02fcad6854eab471964ad155c18eee14d2adfc367026156f607588b2ab7749ec2a3904aab7305d410555b781e204c2adac6a1049235929b2c65126c956ce32c84ef0b9e146aad8c6690a97152c47155af8b7204d2ad6c13112f323a44bc55ab91c204caad4c8e10261558e0ba88cca9bb1944a6e9562ab2b4f54aca4eab92ea3aaa66bc4cb19ad153e2df80bf0f06153aad3d2610261185e35a852701e2169c96382110c2e56964758902ab47173c3634add86ca2b72986d30d03b1568638a875c8ad34c5402d8568ab1f19d4ac75435a86a5322a7ac44929ea111aacfc689041556764608920ab37206c3c88880ab33169407c9344ab2f169407c8219286a4d12acac87f10fa203496147bb8f76555cac9c1e70d19564604b8520ab1f1a2c105558d8dde1be44198f1a9adb1be437a84c71ad9562e37486f10eb9562637386ef0eb9561e39a875cab0b0aec01682c4982f1bbc26286f5098e305a6e2c40f1b89560e052958180c20422abfc40d06fa55baabec40d2af70ddc25f4f018a261444780557989c2137c9a580490e320b12abbc8f909bd55be12584bea7974f2c0994e998036079c74c556d8e3a2a3aa8dd51b076952ce0528108a8bf1b8c3728868a6671a9c30893332966517aab2c6e90dee1e6a95cd2b901160b12ab1c65126ca22dc466555b8f060dc405f902eaaaf02d417154bd8dca52f2aaac76d05c154f612e826106491546162947f2a7915362a686670aa1553eaa7847d08ea32d2aa7ccdf09063252aa6c6250c4e0f8aa9ec2c505761cdc9654f3b84e23ceaa07c511281d54be077836b026154a638f876b0f2d547e3b68796aa3b1fb443444f389e6022c28f51358ba614d286bd0d722695456191879caa1b1b8c3798820a1af435c0dd8f5caa070c4ca2955018e4652ae0279356a8e352aca3854ff833651a21eac3d707aa18ea9e6c6a7075a4f32576c37115d9538e190879ca9a7188434654b38e3a1c7c30854ab8dca1bcc3cb4b53889e2d4aa52c4f30a41514e05480e481ff03fca2954a3a94611f42428c4ea947337c23c8c8aa92b1a9c9e6d3332799521608885e8a8e31c74410546b864e2184a9754678d4e1a322a5c9750a954ae695c82c4a88711e47754af1994e01ec57852b9a572026a9c2cb59270a11e45a2543983ca4efa9c2cac316b24e145a2542fa8d64f6a612c19b184905ae0f192bb045202940b553e58a3e4f9428e54299eb20b3428e539f848606349cf53f98e3e274a4adc9a10b7a256a9f5c5990b3a13bc2f253dd87f6121c1c684b907ba0a4c1d953cda69618429c7c25d07654e160f0938381de08529b4d2dd1d314d9e0cd8175037651c226bc65309ad35960f48d64965f0da41b78b2e9937515c88e84e0974711a42318c9a88bf2e8c22f8bb6a68b1eb4a6452ff8022004c08452f18cb2173c5f452c78a4e03c410894350b0149ae2a3923aa3c319449d95153a2f6393c8eb49c193162702890c0dd223b064c1015099a17242141779098a067079c06782089f830ff413882ba9e433c849019253084e49da790cf2123ee108c8f04f21885e10949284f1b898a17b431d4f0181ea0b12759caa10cae22dc7594effa06617dc7eb4efb84c6097c1f14ef7a44e) (ReplayFast.packedGroup 6 0x4ee69dc889b1162355a9dcd3b91a1957965e9889317ad555e5ed888f17b1550e05782e2aa0b5414098553f858a0af40328290aa634d349af8df50db20e22a94d543099953c676688391e39521612492e482d707ec0b5544580b200bc08b807e9da71c1498a84cd12be246a6fdd0fd05ce443a30dced31bf5185630a861b0a154eee32b93baa8771dd417053fd8d76078c7d853f183c618746058224a7cf1a8436353df8eda1da422353858b2a166427b8108a6cf198c4265345813e0312838c05d06720a12114c1e304513b4e769907105f60bf482750719da640bc18395309da70c2418582ff204937ee6fd8ed31fde0c34a984ed38606586a6fdd17b1ffa0c048c74d418eea0b7268fc6ad11fd3366ac7887e99ab25ec088940692e317146fd423d8b7a511c2f44105820a25c411e86730cee165c31b8224995f1a8412586ca980f08cc95d4baf8a06133220ec41d2a952e8e4498bf08eef1ddc16f4b7597264e8a47ac1e901a2038c838421583c2118c10a421191ea22ac108824316ea2e8caf28baf0b8e27925d7c8991a152e8e108824319d12dd612193b891eb08441218b75132e04445d193fd0cc623d45f18899194523d645d88f518c52e8e1ac8211048622646634b758422090c4cb811106b222ac66188bb18bd22a65ba889d1152354a5bacd09111e342a533c217042a1854aff49d592f60444b014613920e53c44c086130b09242648488a913a929560dc821093a3007c0128108933716949a2498d83d23b4a22fcba308bd25c611e8bae8b271a242c9496f905e51124a2c5572a5106c631f81b08db71ddcaab43d387a610cc36d894505c514362e2850c8c1316ac30449018d5a25c22bfc8270afd1a3e15793f08b0316b4a1d44db8c7e4f7a269c643180d08461ac88ab113208445bf85c709a604444cb89e50c1a2dd2269c1152709084644c84db041e1af408a8253093625bc2c0868f09a6084448381111262265c48092d12bda53bc07387a309d257f42e389e5190924062e38111132e241c4c089e52802350433380f12a7e3212108c65f033607849fe821101ce03c49688be3195d160610786bd022a094c4b786491132136c24d85c70d1e183448089070222239c4cb89e51a3e01ec2c08d4129de13a41b8813301de3212480c19b03c21aac45d93fd1dd6084422e80e701e231f429584111b9e205425c87890f1e21f4425885f120220b45f18627053e0f92480ca5714aa1bf431784f50b391a3e44c85c709b622ac4c68d510d1e24024c6d60b12df22ac3fd889906b218344c6899702222294b07490193a2323a322c74f109116062e180f10b01136e1ac86ab115622645ac8ce30c92136c667865f114a33942e384d319b22794a428cd525a213bc2e480e712024d9a26dc35911322d64324819b1156338c5338a69041e1af408a825309361aac2e1807b114a339426d8cd90d1e2794322899b1342335447d88e929de06fc274817506e204d440a80b911fb563c7a644dba7221954409953902ea21f426484db037e4f5447e882b12de4f9c42444d39026134a202c655080924060398900a90b265c0cd948518a956f607495bc880b204c202563781e231f29bec62326f958d63f983b6ac6722c444c8afeac6303c40778c78ac571aac9e456298e7a099a1acd62906b2090c35588ab279258aab17c497088957960c793908b0703c4af28582ac530d6412196288b0313ac2c0562d83d254cab15c8b1277158a64588ce893ab344c44e8d5a8c8b16c407886450d5e13ac4cb858112f62752b0dc3051fe5581e4158850ac0b18cc16255b78e9e2142a42c97b022203e4108866b2a7d4fde7e7812321450d66458835889db100427653dd8f5231e21acc359048e22ac674938b102a4ee644c8d1499d322644528d16921334543d3c88f1a250d6635588ab19d21aac3d3860d2792242444c93b906b226329dcc8a50b8e324465d8d53290a2792480c75b0a411e9e324820f0d7a094c45587a70ff6581c9e188991972323c6a885e90b8e2402674c9b5279229364528a4991322e024dac89916fd263645288990b8e27946a94909914a200644c8b248ff722943d7c8991ab51e9e44c8b228f4b170467445fd8caa4e1a276c82d076a212c426862727e10d664d088e913324b644cb897b125e044410786bd04a6121c1c68441058e0fec1ee827d0d5622ac0cd85fd15a60d6410786bd04a6121c3d7890907f60e349dc81e9088a1a0c416863b036a219c3d280270212171c2768c1715350d660cd8ad301de171c1b596051bf60d646a28d270f4657b22fec6490bfa121c0f4838d088a219c1fd87a5004e503483847a5871a0f7414695e9136a4d3c1da45fd890e0e341fd83dd27ba12e40ba819705263204b0d83b489db19240cd860d132e25ec088960501e250ec5248c91190a2934636936709da1d6c039837113c213a2276c63d134223a44cc92d9132e25ec08880f127ee27543d387a52b6e04cc10884ed017200bc0ef81dd29d623040ba85fd0ff620044c6536783362684474899b11f6265c08893670385589e0108027098a04242cb56258336085ab11d3e91375588639082710f3556fe07795bea813132ca0455cb809a572aa17c11112ea50ba649c4791925587e3ca832c9f6317b47d8561d83920b0ab0dc7f70bf9586608b904cac2f15dc2b9852b0bc5)) (q (ReplayFast.packedGroup 6 0x533640c884a9b2b3654a2654958c6a2122a26d44d21f20c1c887544d85ea0bc487e51278e9a53340404d9581723654893911b0762080a893cd950172449c88691458756080a893c201292a365407a9111055644543828503017220ec10183a50526442cb4f91029b2b525407a82f52d3a44ec17a820105563654b4b9145227e0e941d582930e1e140c893944d220a5a7e1e0872d1bea554eaa9874ca92b5254b4ec3b11b295a6e153884aa92b065ca4a56998a06452ab4bc3ab05565134b49883b22360bd48a25693a22a0bd489f544da21a0bd4895515ba2b651348aa5137a26e445c17a9140a26f0c3417c910ea267382c89b883f22b1382e41c88372265080610096931c155a5641b9608ad274fb4180969185d6443a9f6cfe705d23f8a705c20122123f9417a911e9bf71bcc3cf42018402382c9f682e91bf5385627d809a9c17080488490f905f6443a100c20105ca5a3c026872101ca382c7048e0f8f3a1e6c356886125690806172804d01ca5a3cb4882011c2a0ba47078e0d2d2538567098e152d274ad43b49620ad230b9402680e503ce5a3c6bd879cad1f5a3cb48911705d24502b48c30305da443ab47d109224a0bdc88f48838bee00fc441568d84922592b45c10127d15a2675984e0a84f197ca1356878cbe20b42049472840b505404d804304095a169c69390ac47289431d533389d616b42c249339266260a5c3ce8f1d160f04728408f90be5082042c085011e588a308c6ad103e065c3088337266621ec2b5958e8947063425181d10086021c5c356838d521e5447f5681903217f2b3fc23f12313816352868c846b069c11a8e04acfb1aa4ae6567ba7064984adf5447917616f4a23538388da4e0a98cc22d263135e640a887b1e9a03846bc884aacf302e4095478589961e148a55675849659d2b3bc24b25c959d620684ba89ab189c89040d78d1219dc2eb84d501ae15c2b39c58d0f713aae3558eaa99b31ab466c567184c6097c1ee4baf8e0a2ebab37c6d9050d00163978763068e00124cac99523420c74832499586420c7c7fc46d7a69a4cfc98b86d7132959b68fa91bb068a42dab35d66b21913d2e86790c70a063d2ab35cf470a064312b34d2070a063de2b33c50323313cd601a8f34a7db442488f82ef21f52c56591888f163506160d28185162912de1c6848727da0ed414984b6accb4c8c3b6878705c1578644c8b90aac7007c012810c9d5707a4ab14cd19fca045c7a849618de60e72063c961018d310617c915e97e31b84af04bedaa1a25da5f5c71119a110be6258b9708ea31021e2c42f06860f1461f4ba397d62e8c03a889b17e12e8e5d18a1d17d92e8e5d1824b00ea225c5f84ba397ea2e8c5f6496b82ea1fdc755896aa51b4a349d1d2bf25061efc942528da50e4a2c3ea928e9c9f4a34a5a8e4f23994a368b9918f05da459263fc6550d4a2c5a001c089190e000c645888d102a3222627c17529ad310e0c6939f05520eca0f6c1ed04492e1e96e93a29483227c6444003895e000c4258089190d000e155800292231224245839c800712bc00183b4882720fc20947f1911a3222001c003095e0224643884b148228fc1c88c891e9a21843194391911a322a044c8931915000e1bb8beb00061fbc3f983952cca313a001c003095e12cc89540038722310c0018c870fde1bb425984af07da2cfc3f8808918d21d2c209c83925190226044841301320a441d282c08fe3321c1f68b3f056e4e7a001c7ef0fe21fcc37984af109a244442593670cbe31fc3a28b3f18d20e546278b87077a05d41be8377056e2b845f582dd0b8a01ec736800318e259947b18f7305e20bcc79885651f3959962278f4d19112e1e2578b86acc7132c26d56618b6627529ecc21f27b1582601887030a0617dc26796090e99597eb2f91a10e164662b2fc7130e1a4a92b2ec1a704723812b2dc2d5005559662448231097505ae0c9816aacaf10541388633057959562e886fc9f2320b47c851218d4244829e4c6a10cb6448611986ca9f67090caef8b192242033c7d95319834e2c6296dc27325d52c660c68b15882e4c6257bcb19162a226c57b52bd90c607a495e8e48962f21f4425884d0e664f52044c1a901124b6a58acb19162a2c5a95ed2e71a3d2c5658c8a1d11322c525f3c6ad17cd2c5e4498b16a2731a7c9e4449f8c5a187c95e40e1902e1c5442540d381a60384015449da272127c24e912a8ef317b42f786810d061de2b25c70f2c9533a66748d11111a343ab29c71909c9594629e85010999593e172879aac9b1fa422c564b8bee0e2c9a98806ac931b8c3da48838fd6059c44154ab8e3252aa9dcd3b9115a22ac4498d10ac8f0c244c847618ec20b4219fc33f04d959162ce85deac872f4c5ea888b17ad545ea8b889511422c92a8bcb1f11162c72a7dd4fb2a2e0c3417b8feca1df590c01e804121dd590e86c803f231105f60b3817cac831c4401e826cac7f1c1c1365531878254c2002c285000a0b3aaf7c1a3042d4e8632693a0a8031a442de9400ab4f569caf7563d80c2536a0f5c1eb044958ee11792f49eaf14dc2f984cb19363d5aad4c0f113aa56a29d7c24f275d58e60c980dd041506f60de81b0820b174c082561b82ce05eab07d5fd27cb4f942f2560b89e2147ab01c02700320392affc025002e0392afec65f0cb61792298c5310b39) (q (ReplayFast.packedGroup 6 0x1554a0d408f901e023a1e3c415058504be1fd84b6820b0f1c0978105080a225c03a8a3526c910161e3812f020a306c32c88ad195e01d2097c105106a434c1e39137078e4b9425181050c9605c435086cd0b3e10142bf8c311856174c2e58ad7025e01ec2658695113e1d2c4dc9409187a25ac26d457f91260412202c4050209128e08283c702e215fc25184048aff0f1c350859f0b5a1b7436644a3820a224c1e3857f0dba4b9427581050c962b5c61894bf025e227c3a586090a4e132c34a8c3d094626940ba87f70ef64f4a36ec105078e092c12486dd00e915fe08283c7145a2774119824b0afd28b603d864b03362ff441f8b7493bb01ec27581050c9627744bf896d0e96142a4eec4eb020a27744498b9093bb0f1c35086cb0c4e1af497a80e70b0a1eb45d1457f80ea225c5c8440591262ce2097cc23020b0f1c2028233080a277461d83c7020a4ea44468c38820b10144ee90d3080a277459b83c7187601d44468c390d3e28b448c862717e630649608c0310b2041456a859f00f610144ee8c3b078e223461c89190c4e4b0460188590d3e1af488d8fb7180e4bd4ab78bf908ba039c30e835f104e2e8c05c812e820b167c35e81050bb2309c6108ba30afe3edc5fc49dda7920f1a097c7ab025e22244ee88e0880b10145c54b8d89d61ea4078948728d1101620283c70cb632bc44d807497172e341e38b8b185e4b9461d889b226d2fde3269396971730ec1e385f31136223403a8c390d3e38d459b84e9145a066c3218bf30b3e30645c58c210bb2172c56a8c2700f62ff43d487e122552e2e61d888d18720f1c2f9889b00ea38d427489190c3e1a7c5f98c19166e1adc35e911b0a6e240425d8c0308ba07845c58ad504322e8a5c5cc3b113601d41e3888d187238d459b819b0d7a24e4613959717452dd607885ad09d6066c60893a0946b19646574219833603bc51a8218945f1a749d74a2d878e502c27486cc9457193403d8bfc880b101403a8a2b114e30f2515c3c70cb644845c881711672066c2028075137e2b5c88d8a2b102a4e2c4268c05105a4dbc5fd890507d223ec9d094969457446ca204507843e043a251c63f099616842758506880b28741e3c3c7080a090c25145178a2e1792202c4051455128ea3b83c71456446c5168815145e4e942514a2da8ee2dd41e34a2b945a28aca3b83c72236128c5fb8243078f0f1c5c588a528f130b612384be97170f1c61b888d18690f1e5c583c717ef01d444d8c3697170f1c202c8b100e90f1e24d8405185a20546e78a372236212c25f83c7077e0aac1de83b52716546251bc85f263e52f21e3ca371e3628dc1e38fb72bc128de1e38b8b17ed0f1e88d83c7145628b46bc8c2c946b49844b844058c2213a21e3cf1b078e30b420293c6878f126c2f984e9185a523488d84bb08ba50dc1e381e10336084c88d88990b8228dc51a93f5183550de24384ba9e3722645fd423d8d2208f25d7c035175d06de0108029036e3c6aa07c18d271d4fc68d6909d068a47329d2ca37112a28c2619d3a529ae1262517cc33145d4f2e0f1861d27e2012c10353bb875e080a611c89318454d964498c1aa26f092c03a512b81e22754ad54b8b9f6e2e2a88dc415081a01d4869c8ad21a530ce5158895146930b66168c3b113230ca616c8ab1859444603d93cb2741434e44d8c3a940b07a450294ea9e9f0924a0c4e2f8d221afa1dcd51d10d21fcc1dc4c158ece25da110c221015a2d9e9c2810e8bfb157ca0740a7abe6029c3bd969c82fb1c6460a40a78bfa05f417682f70ef60b9489b913b223e0aac89f80a70faa44f24e4c1bb00620202053c04d02aa157ca1b80e513921a9c0538206916f138445b93650bc9269e02789a72835271e12c80a300b222ca1fbc94b07ed17f6385817d05da0bdcaf9877b05ca5a7489b911f009a0a9c15482ab052644ac7aa913f220a00d4281805b0e5a0f2c1a29075014a04ec0728537175e25749a08967269a26cc4688df50e9a0fb404043cb8a0600d43c18ed2871700fc1c5417dabe643e40be8f4f05525a8a0bec5fd221a57cc87c817d09f60f2c88d83b1074e434c887910b006206ec181816722120a4c881805b1c5d17f6af990f9054e5a8a1e5d5f321f20f2c88182932d450f2e38495f321f205f427d805b0bfa434c01881bb010223444ac910f06064424155911510760f2a4c7c1672a6117f638495f321f205f427d83a5221e442c18183c122120aac88a883b0e5a554ca02417dabe643e43bd96a11e9e5a8c1558293054e4454881910d0e021cb44c791110e4e015427285f302fa446c41d85fd074a443c88588730782201c6fa86a3a69a271a2fec0550e4e05f488d883b09ca4d2c35193bb21a617f40dd8b670a0a444c2af913682fb015439384e50be6181c1d390d3221600c40dd816702fa54c4476498fad4657cc87c82ab222a0a4c881872d2d423d3c02d82a7221a00d4281910f131e446c1d883a721a6442c0dd81671c5f0204a9888c8931f140c380883b10e658243a690d3135e0e944c78e2f22155a86b5096a3a2120c0c88756a1abe60aa487c569faab20a12b44c5132d12026a89bd1371fce3f8c17b8feaad3b43e488082f721f92fae388850317d6244c48b935112b2200c36c874cad2f5a5caf9c3092be55a5e88b82ef22813656a268d9504020aa47a782f51ea9) (ReplayFast.packedGroup 6 0x2a4426186f50dce1adc54095b5049238e45588c0514621e7c5438785153d184e30989bf04962ae44fa8a710dea009c3778021148a04343de80f3298526fe30986b7005229945408ab91562224453c49b98d7626e2309c613142e1aec551802914ca26e65408aaa8c2726e4538802914ca009c010820f021627d45038aa30c261e8c4df4613833603c42d886132bf526fe4fa8ab901e226fc6f58a81111e2ac24dcc9f514e2130c4dc8a1702e22a8c2d88aa1153e27944cb89d5137f2ae43d88a44937300a45328027004226e4551810d2cb926e655c802914ca08dc44e8a7880531bd437c86fb0dde1b9c2fd8a71137e00a460189b9171a285c55c87a90dea1bbc3d98e352cfe08fc32c9589150e4b9454f84c3003200848a691570996140c5488f5f297e026a5c6c9bf005226e46018a710d5a2e34551824b1c6a2fcc5038a87033630445224b8d8dea1be437d86ef0dce1af42fd49b9805226fc4dc8aa315572ac454ac88f157126e60b88029137e281c53889bf0052300c12589b927c22a1c2d586a10d6e108437a86f90bda1bbc55c87b310d235b43d493fd03b6285c0cd9151171a17644fa49b9937e00a46018c05153e092c3508ab114e21bd43738a910f2e1dfc2618bf32b122a1c4dc84cb0f8e4a9a506c25125c927ee12894be93e3222c555482591162a521d7c8a1185d00a65288c03137e1be437386a1049630145f995890052208420691328053300c12586a117e6209401483af107e10341078a710986006401380211b9644bc085809b20e63d4c078850313e10ebe60189bf104a092c3508bf32b1227cc1078a71004e00848ac83af1b96042c83b80f101f227a21d7d13f08420e8c9d383af22522f9c1018427085644524f9c24b081a382a014cc031b8a20941078c0314e21bd401386ef0042042c3d98029276227cc078824317c241e24f9c9f313f500a621080290df20e74121840f031a2832618c0f120f527ce44a89f294371034ab74a199436222c50c4a439d22222c5214c2f912a2aea615d1f323a60bec8b54a53881a372a412cc03084217b401088250d6e1a841258a5303c62e8e6b689190d9a189c5d14a539126286a412c825142b22ac50a4825980610347db842100521be41ce80270042372c0868dcb0dea1bbc3d982311f6e29c4114882514a622544fd80f315371eb483c4a5394a62aac54d89f2984f1ab49d34c238d422fca60dc5e328a1300e60189bf1836308644d8ab8983722b46014bef8d42130c26386f50dce1e5c5f78d829147225c4518aba98331ff453a4c1183c252ea602c6510c15300e4df8a79112629fa5fec1e103364b1a5fdc65f083651ca54dc11514e21bd401386ef004208ec07987b10f7a04341488a9a97c70784a7f4a9ba15242bc1e0908e952f0414544ca8929f52846318884c941b07441d982a9097d26fe2d48171137e283450e93c9142128364df8a71141a2a5c50e8a0315365a344f74a9b898654e453a869503c2185c42c8a7e952f287453d81e11406215c34c861721aa27ba30bc19b0c2d28360f089bf14e22a5c0788a9b143a280c0cd85b328d2241c4c088e7259a283254bca9b0cb61a7450e8a9713dd2a6e50e8a6e941b29ac275807b0b0a1f3c09949bf937e16a40b8889b14192a5e2ec86c694af226c4538aba937f1bd437c86fb0dde1b9c4df93c90bf526fe45386f50df21bec37786e7137e17ea2d1c5a31c5d26fe44d8abb152e0084013865b137e042c2318a711136126c21089fb01e22f8c2498a57082a0fa48554a979136286a538ca9714e2226c54d4bf983d2124a54cc6b715012a5e54d8a9711262a625d1c24b0c3a4bd409e94da952f287454b889915352e46b4b969c8b531be437d86e70dea1bbc2fd40958b3e02542d44b8b8d0619f431d4b758eda4aca59cc7c721991afea8286be966f340c3d68c6295af0d2c62a48af915e24246ab48af915e345c4508d109457066c5154a4391422aaa50fd045107e41aa4eec69f0d8d27663818503071526e627584cb13b1269625c84bf027e259610f958087231aac104423b846208ec0838391114a08ea412c89f0475022645580888d9f292c44c8a3e8d63078c6cc423b820e08ec6458c910d6222ac64746b1949e292c25bc4111af108ee44c8893020e12da106d6931fd1041e10681070cb2246411d8893192108ee44f820c820f0834083889318d90836083820d143a31ac64686592cfd0836446823a820f041c106823b943a323a106c10704762b9c4ee820d18ea227c6488e35168a01ec62789b8841b041c34e820d275e2d12106c69d0916041c62488250e9608ec57385c513ba18fc2f3819d00f61ac463e85cb0d99041e4468893020e28746464107891622344498a1f104e269442c86b313ba18fc2f392e508ba259471a967f0d3e2d0431386cd033a041c2e593dd0d9e31e2083c89304762d045218a450c7e13ec245820d03c6082497a93cb019e041c22a4a1f988e259462249dda5ca321444688931906259464049a5891231544d28919111a314a4d2c65b112631424b5c1191e5515fe2bf8c8b190e222c64446dd881a12fa106c6b3112631146358c7318f232040ce882709d6287c2f3820c8477103411d8dbc8aff15fc4478e008aff323c4508c9089b7095c39789aa896f321c0018b3489470aeca5082c4880b196c5f143fb8d1a)))) (q (q (ReplayFast.packedGroup 6 0x1e9c41785bd0fee02e43de813300e624246838eb30cae2fa2484ce6102ea570c48447a7a7161e9a54fc4b3028a0dfc0e3832d14620b0254dca9b0b7e16ec5824a9b9602171c68d4a99948a21424cec145043e12cc9ec8495092e267454c82530d421b1c31186250c4e0e341f195cf01624c2c2ca88670af529a697f843714d12a6610f84b3092e12541c68a988b231ae431485910d192a6610f84b3092a125c4f98245038e102c44bc8af113a225c4488d54950b22b469e4a81a5fe0754538958094d30f8c53895ce94cf58b40f492ff29d629c4a818109089201b45c549f383d2218c68f954708912676259821f1ab920be2de87bd02611c5e355857489cf00740118108838f12cc10f849513e607d40fe84b3028a0ad41bf829f043e4f6435c8497038e0984057843b08660b5c0848fb100d20f8c38b882e838f087c259849709ce27cc0fa81fd03f6051415582b506fe0a7c9ec86b9065a1c54540899d04a6071c542868d14d210dc533863507c52a1631586291df6165454285e50eb64ee2542c5ef0bda1e3431993b8933b07d40fe81fb0966267434194f4933b12cc155837f065a1c5435c868d14d2172c533899d270a13d401292e89503087c25981f50d0e53d238bc2b50e2d139e4f981fb09660514155837f0e621ed413384e694ff585c2f249f3843e051425982b5092a27cc24b4a718036009401380a5137529a6346934310c61252533d5ed09660dfc35c85950b96094c0e681c70c761cd4522931294cb13eca324a4f921e291e01988b88e2f1c5c4ab4a278ec60d1c5134a45905a125a51ec763068e0284513ce83144e0b3a51dc43b150924fe828919106164a3a417c82f127d27f677f902893d327a492587d3249927a63e087c7249108fe57280ef1625089e03d8fac820f16a45278a3b143a00a42d484c5098e1bd437787b50b2a173c51e8a0d13d2041c4fe807b0042006404d8027141e04245278a3b047e1b9c522875d0e963d6a083c5a9141a00840138a0f0212293c51d823f020e38d41138a470cee4bec44f8a44949f226c5274a638a063ed2530ca6114760dac4f74a6186d20dcc4f44a5f8a06133a52ec0a5027a1634035810c94b700fcb25442f88be10ba52bc0351da51826275860889ab010426a4a51805e4cda518c0af12c9220e3878882891b19342464a2d8e1659424e2c027138926e601389b892830c644a04107847e041a50cc40f281d285e0398f34942b04dcac1438b8e1e0e2a4cec4c7133925be0da896e941f305c0144a0d985200a22c9c6810b25281e05a95c08eef02d43bb49ff9b2200a22a8d6050aa127ce24395d293e359c499c47bb8ee61eea22ac6ad08a9153e1b8854e93d7004495c46098c7e18224f2c6b92b9927567809578938b009474c49bf8d2a527a4dcc02528e92676b13802892df022c77948cd8d365372451c197279920ce41587372a951ef647088e70222267453347b790ca25ba3c2c61b065e0412325c1bb010116d635586a726ad168e05080c689ab1c4ca6c826a875f124411d8498849f1c347fb4237957a2afc2df8b68836f06dc8e28341211906de19d833921a1069e18281a706760ce47e941a7a0160d047e2412fa00640c41a98fc8822746c49268353214d025604a9107066a440a04ac33b06624462014c24f012a00a411b83ae805300a411b84d5012900a60b882370df2025441a86e7180a2084014824b0d421adc0d3820f0dde04bc41981b70cb2168c6b2811317de5624519840d22b5168e01081a7041e009c0858095106a00a437c86ef046e1b9c6028821049604bc41986b7036e19645389589282e27cc618448d8b5a304a127c237012a168c3c242378b6a2a64014c095005208dc0d3820f012a20d40148a71004e008424681750f6e2974ac4864b0b561d2c2d487bd021627ac0788c13049e41da3deca5d0c9613ac1288a0d297e29843048a5e8f6f025451a8a508b6b294404a448d812a294401481a7012a20d453884c30032233453086a102e232bc12589ff0cb21b3452e95890b3e1d2c8a48a2d099627acad38a5e849f093c4ff41a7812a00a424681a7046f296c44b8a68834f08dc01481a7091a298c11986a103c61aec2f68021174512360d382370d7602542468a8109ab27c4553448d846e135411b81ef091a02542da823325821e1653d8613911629fa2dac095046e07bc24688a2834f08dc04a8895005229a404a889511421aec0d34237812a285435b8029141e02545408a18812b168c11b809514fd08de2d180950b5216d435b888d046d025604a8a1d0b5116d62d180950b5200a450e8a5a8b4700a444d8a690b522a6452b448d8d6e131c2f6869f0b69093605f9064846f2a0453d42358cbe147a0d3ca811575044e06d8eab1c9236da04ac613005229940898a17012a131c2f68e07045e3aac6db4113812a184c0148a650dea1b9c0898d5f01b63aac724879882270254309802914ca09241ac8aa2812b168c0148a65012a2a8c35b865d0226285c0d3848d2b19044e309824d14e200a45328a45046a1bd401386ef0042083c08987b7153502560148a650c26168c54884c3012a08dc5508a9f13ca265c4bd87bc846f08dc3c2423581ce03e411a8a168f0b271453c45a3952200a453286130f0a2a8c5038a710c92168c4cb897b005229944dc87bd942e29c4acc8a448f0b) (q (ReplayFast.packedGroup 6 0x39f2484c4fb0a06141473b94571cf122f602c811d00fd22be0fd8df08b2301242f584e50e3e1f5c74043f9865204121c3c83f095a0fe2064c3870bd622f448a88cf01921c4c38687110e0e39dc7408e891cfa0b34a9b8d9b1ad200e402d8a6900fe01f427d81bb0c0e37c2064c387019216440128e088b2322f445783c11cd217bc1df85f1073a39bc21089130fd2245a064c0c91b361644484814b1c11242670488bd115e0f0473485ef077e17c41ce8e6f0842244c3f48909122f399425382fb08a5242645e8387115e0f0473485ef077e17c41ce8e6f084203246cd89130fd224222c8c8bd1b9a01741c388af078239a42f783bf0be20e74737842104c603246cd89130fd209f4314862d1ad201c448b8591023a3824732890989660dfc172832112123a022c8c5911501245e2f685f127d122be7378e090192366c45e8913129624349a684a907e207ec6f888af037635a44ce8dcd00ba50141408e7d06720adc73240c9917a244c4a58e6f15123a2406483bf095220e41f940c981920e1c45e890d269a244c73782650be217bc18389171cd20e7421087e915312a261328387117a24349a680c91cde0c1c48b8e6901722a2254cc4a908a52a2634286710752082a48bc3c1122e37c405c86850bd619c4104818d15120c9473284a709d12a260128dcd00ba0adca028e7c922f02e434286712b71032645e80c91cee010448a88cf11b20e1c13e83e71ad2016c534807f1c1235a42808e7914d2010413285eb1cde0c1c15d815b004a2bdc6e684cb2689032648a88cf11b20e1c13285eb122e366c01c8a891cde0c1c54c8d6900b629a403f84fb09c214dc0644a998bd654dc73e8a990fbe39e2533c6810bd619c45334a998bd6144c270855d065a0412534c11714d12a261c3804900a635a46f8805b037616445288a698246373470480251cc9299ea2884e0922f245c4ac8915119e17ac0278a691cf2299c73e95372ca635a427d803300b6192c540c6d11be129a602785eb0bfa157c73e950109c21cb474484fb10761d32533c5eb059a29163ea8e80917b29142f588bc870f17ac1c3891b121e299c45ec7130e1a39dc74082cd1b3622f41838e6e94cf0e1c48d890f148b09b401e80391be2366c368c1fb1c110e1e73983c30bd60e1c9af890d148a50141438e7d0da209b402080331cee54dc6b44a458bd6000402d826d2c7e35a43898e7d2a6e39da1c3ce6f1ce60f0c31583e70c5a09f41f286850d0617bc2f88447073a39a42118385070e001cb37499d808617b42f880a52bb12426254937291bf177c5818e78915f0f9c9c74897912e390c17b8e26912f0c241778e80905f37e40dd8d728f7b37cc0dd8d6a8c17187ca694591806606ec98d826c8afb263c46440fb8afa363449088df01f5162e174904e8a8315042c5900d05ee40922c5c30d05f247322a0d02f23ae0bd49164407880e0bf418282eb22dd101e2038ffd05ce406a203c2ed05fe3fb21edc3b115110f665428cfa8793151c78142738b2a08842c841c78dc259220d5c5411e0d04ae9309488804b087c2598497038e087c0a28109014a009425993d90d7204ac2c481ab092a09cc36183d9039e4bfc0b889091375071e0d593d90d7204ac2c482730d86087c25981c7028a12541bf81e90d1a18ac31683d90d8a01ac03081711212082c533831d07920b021ecc5eb14ed09ce10f84b3092a1ef413943d18bd6519a139c4b3039a182a0d5c21f096612540d5825d038e087c0a2812b275a4f642c58969039e12cc974827306fd073e01080270211073641a88af112e225441741aba7b204ac2c581c7035607341e882c107b20f6c5c541cd843e051409586750966189431386c504a6101c0e68a69092906ae095821f028a4bfc25993d900c226740e7821f028a4f6425992ff025601844ce81c903560acc33a8a80933b094c2e7809a92af18f411e463f8c7e4eaa305c21f096612540f4849727b204ac2c4858b028a4eb40e392ff0d72255c2f586a714761a344318437133a094c32885cf06fe25a41e88a450c76182c0da83d90212026c01292db0581291652289f31a2629c64468d1493e7226c4538d5a87a30f3c1e88b8a933b1a9c0d5818f0cae2e2c1e88a8092af087c25984970256071c0a289570d861ab4129840b0d2f225c34b4957843e12cc24b84950256071c0a292ff06fe267412986c5121253ac5388a15063a573c08482c100d20f241e88a66921304ac10f84b3028a094c36293d90b9612541bf8497038e07ec1c6827107fa255c4f98909153251c2484c4b3028a0dfc10f8908933b087c2598497038e091420593b892130cb454f87a7815e573a34bcd151d1a344a095c4b3028a0d7c10f845d01ce26743d382530d424e4c36386590d2e2efc57d8b6119de01ec0cd8217120a241c47d88e717ee04ac0ba80b929d6125234bc21f0966267424a84970f7a242410f84b3092a05143d382530d421b1c32c940b133a0d7c22e80e70d2e222c57e8c6116c633c40cd807b15a6241448388fb11ce2fdc0958175017253aa34bcd0b16ca2bfc68b8cf30ffa066c34b807b042e134c483817511ce59e4a7549099786222c5e0482f9116343a3d3c245133a12cc073845d043e0d7c0a293d925fe071c24a849708161e9c4558d111116343c3dec38d13e51e9e68a8bbf15f60914686835919ee) (ReplayFast.packedGroup 6 0x39ba000cdf11cd200042068e6b0936192c0648e65005a389c12e81bb1ad2267414b82b11b9a393473e83c1018a247c4a5883f07e500066f88e6902ce1034735849b070e39341e083f1128e25249a6935f11de0e24b0d86d900020a1a1c3ce691be2103473580c91cca00b47138297053235a473e80312c36230c4a683868fc717ac4418e7701c603d2325c0c91cca39bc6cd8301005a389c2bec271020913a673584a704e201d226ac5eb0c52187c28f85210abe03d2268c0b906e903260168e2704e203246b4802d1c4e13441d88df100620a4c15382ab1c9a39ac73e805b0e5a135473b85030c9623249a6828707820e9c73444d580b600b471383b11be200c42f589b709f60e9c325857d1cd11346064802d1c4e17ac314861f1d12134414982a7055639347358e7d0e0620ec26a80f5136e14842ae855f1cde3a046cd830d0209135673e872d1ad2016c0168e271cee140c3a689ad269a0a1c1e083a51cd113460168e2709a20a9c73544d1819235a46f88031005a389c2f581bb05260aac7268e7d00b61cb4381883b2c1239dc4db84fb224d0dd634286710415032601682a91c4d03163969070805b032473e802d0fc23992016c02d1cd60acc0624329809257d215fc4d10b720e2a064c0c5005a0ae473540c5818a0ca4732802d056a39aa062c2bf1ad200cc73e8909122a233c0628115019213ec282869700f639e46cd8a51122e373474087bf0bc6163474240c99cfa032473c83750f8e3a12064c0c51ad20ca473280c9024a366c1908a4486eb39f406281151ad200cc4848915119e0ca473282bf019200b473585ed0bd617c4314862d0c3e0dd46e694451b3613542f280dd019e147c9ab829b0dd255821bace7d018a045415f80c904ca18a430f858d2996178c26a851f0aba0cb2062cd690066242448a88cf11b20ca473282bf01920b940168e6b09d239e43e38e8506ea35a427d86971b361f8c29b80c5013e37340a494928fc713ec53485e489d314141bac07f00b60a6c72643299ad200cc0168e6b121224349a683291d0a2a2472682a30f9639f2194c3751cf20ca43f18e7c865335a41ba8e79025200cc4848915119e17ac398832909d2097c00b8e4d00b601fc27d85012ca639da194cd6906ea39e40198909122a4d041af80c904ca17ac314861f1d020ca45168e770e32013c27280e31dd90dd66b480331212243c49b891326a20d7c45e84fb157239f446f8a571b9a04741ba8aab1c990dd606482e506720dd455d8e7d0e6200b473595a109d220d44228263114e3a2475b8e6894af22f446f84fb057e163455085e291bf35a41af88bd1572295c73e48bd9ad200cc4848915119e0d7c0648265117a373446f8d9b0652048c03f805b1c9a2afca858a8091bf35a40198909122a233c45e8dcd057e04f446f84d529962a0673e8d6914af2a8c74244d581920b9426a48df8066242448a88cf117a3734486934d0f963a1452e8e4d00b64c541b5807e857f35a4019826514ae39944848915119e2a0446f8e7d157222f46e682bf157e297455e4abf9cca032413283292a162af63e58e84957303241328697122e0ca2550c1471c11237e7328033121224349a6802d1cd62ae455080331212245446788bd1b9a2a049a089130fd20324172802d1cd616341518e4d00b601fc08a81231c12366c0fd8df1157a237c26ac5370abe135473b4abd81920b942f785eb0eb21d6c2888e7707163a24410886b1cde12ac22d4abb8fb63a0255cc4fb15712a865508e84957339940168e6b15463a143988ab9082a568255cc0c904ca0c9a555c02d054639aa551c033121224349a6802d1cd62a8654482a31c992a2619d8e82950319c430f86c694af35a40168e6b056a39f40198909122a233c06486710c3e1b1c3e987c71d023a141908d9b122e5114b398dcc922f17ac27d85031cee1574ae2490981920b9445c48af8e6213a2386c6710c3e05540a886c88d2f17ac48441cd839a1a5a2c8c50314ad0326064802d1cd61c3473780c9115e041418385911b3522be1bf80c88e1b12d4704459182a23822064ce651cde0bec082402d84ca0324726825f1cde245c73284a705f6164439b870d1226243c4a58937115e0dd40168dcd06823a1454484e98bde17b438a947a805b39bc73284a70bd600b41df82a507e235a40dc81bb1be238240fd832509d122be7048e65150237340358e6f094e22ba540c11d054a35a2457c73705220a941df8d6907e2048c0dd88af1b351c3648b8e651cde0bec45c826915021c347404591922e399473782fb04ca1644544c3270209164654085911c112a062f58041007239dc1668d9a8b2303247268a811ad2019448b8e651cde0bec73e870704d2245446c825f0bda17ac2f88a890092164428995f5059a00ac73c85371b36027409380c495132a046b489171cca39bc17d8e7d04ca39dc5448a9f864a0412544c0c91c9a019448b8e651cde0bec38382691226252c021814b03f637c454484fb01362a660dc83869513245c7328e6f05f61c1c134891526820324726825f0bde17b43e5838b1d0a3a2439e947c9503245c1f3826500e60b1248bce6f0192393412f85ef0bda245c742873d053a35a454087670dfa1c5438e871f1cfa3a2473b883b10de2faa540c0c91c9a3a0414f87d31cf929a60ad8e08922f0324726829f0f8e))) (q (ReplayFast.packedGroup 6 0x226c6994c6b98d631b48c6830d1ff531b6184830b209931ae83391a3060e4a2246ec8dd1a8e1eb464848dd8f562372629cfdb21e60be486f4c519152341261ec677089130ee61d8c3d05f60bf48294c3daa4648c261dd19322fa0c048004c2b985630f41778c3a987b30f48c54c4f82721b72626c6230c4a1d0a1a0d1f90682424a624cfd71e5e06ec8114c4790c61122622d22720520bd48e84c41855e12fa61ecc2b05d245da61dd1f305ce48a261ccc3518720bbc17d9108987343ec17490f8986b43f488782e7223d30c626284c70b2a00a2617c1051853393c6148c2f05d20c0c8b74c2fa2f60bdc8af4c299c9e52d418491528a8315040824c17982e30a48118303208130a618683012445305e90f9037060a496a5d9c0a908562ea6a1d887e9213553c5d489091765304e05482e0981b188ca4a4c03882251025ffc2df016636625f7d047204e0bec7fa463f8d2a18fa5f5c9a91a8221fa5f4c04117c31c4c19f4bd98d4a217c406887c97132e24a518b9b08f62f5a5d2d4af174a414c17591fa974b0c04174901e8b17162c74a8da105ea399a2c5c58b1ce20c046ce458b85d60ba46d445418a822e945ec82eb0b152f665d291f70602406a5d2c303060a0bb48094339867246a25d1c5eb1c092e363d592049713528c5d94b698b6e132c2a64b31814e445a22fc69f0c162462203c40708be2cc41858c4096633fbc179900c962722ac5ed43e18c5a18ac1f04ae58a4e26fa55fc35f025204749fb4abda2aa452c27f914e9577074c0d28ec6931b0ecc7638207003a26324dec68b0cee533a20cc6ed1379074620c94f703a1117e203917b23ae0bc481741f385be1ddc16e81f30d1910be22f842f157611cc23f8bb09577324c5d24ab9a3da20dc8f44aab8d5a5122551c1e3144a303422a4aa1ab5a2a669ea8f4c950318ac970882894d3106c319884a8a1319344b688fb16621422533c70b00761332086c0af0219295e2c685de94a30aa42ae8a50929318ec4a481450d0a3702528c9b7055614824a4c63b129205143428671027605240a08b890bd63bb45334a4585e20bd47194949828a052431d89491c3525363708f08929318ec4a4813b02921a0433885710282146c0a286c906fa358470c85010a7e339c4588d1a929304ec0a28d8e86531e541944569805e15a24a3c13b29b524de02785b4922f195431d46418c8222b444f8c608c83317c4538c8c8c7b3524320863d0c862dda484c473173508de0dd823691bf22ac5ec48d9868a0d348df48c3a35a0d4c9174325864a220ea5881048fc70c9c72781048db3313401443c98b9614aca1193ee835706ac1e48f0e8da31b443e287dd1e211b4678f87d11e1d032619d80c88d470174ace4697860a3b822f6c5ed1e2d192e6ff8f230bee3c1a2f6cf2310763b3a13dc33b04f50e1e13085ef0bda0e1a274c8731e39113634085eb0ce203d44db85110ae90e2613085ef0bda1db439086fc870f1db49e7428387ce20fca78405f80be394a0d5c53f035509ee1e080c98e5e0a0a03ac27b020900b64398d7280030004368864a8003192c73780c91cca00b471386850d0617ac6f883890002129c228844d1cd60e7c1d684491d1221cc7408323059a2ffc2fb8e7680030e240008df10c9639bc0648e65005a389c34286830bd609c403a8303089e3a041668e77070e0e7c1d684491d1217dc66043879cde0e24000802d1c4e09c403a844f1be21a14341862d0c3e39ac2748e7d056235a40ea81bb070e1a5c5a744e99cd6192c2f580c91cca39bc000802d1c4e09c403a83031d020b341c4886b0c52187c3a284e90d4614642b295148d470324732802d1c4e0974325899d1b9a0a5c72680c5123e252c48d895f0bd639bc000827100ea0c0c74082cd1cee1a8c27f8e79029e159454c91308d47192c2f580c91cca39bc000802d1c4e09c403a83031d020b3473b8389089e37c43428683197a0e2c34bc449074e3a22274c7451cd637c40168e270c5a187c6b481d509aa06ec34b8b5a8713000473780c91cca00b471383891d020c0c2748df107123a040648e651cde0c0c0168e27073e39a41d68e89020a192c01687e31c4d0e266f8864b005a389c2f582cd1cee0e241cf83ad1cd2220c7444389805a389c0008e6f01923994315862d1cd6129c1c483a71cd21a8c15882971cfa39341f183c11942205441f8c9e8d4737c40168e2707120e9c73481670002192c73780c91cca39ac25385eb059a39dc01f862d0c3e35a40ea81bb16c620540bd8b6111da20fc4c78e7d053239321c4ce6f0192399473584a70c9617ac1668e77000237c4316861f1d121b642fb870f16be1a8c0ea40019be200b471386830bd618b4338861f081a39ac00083a71d120e2436c88c31cee17dc38786a303aa21f45b946a38c960324732802d1c4e09744ce82b1052e373473e8e4d107603143518806918700b4713864b019239942f580f5059a157c74087dd1cf11b667448e6b0c960324732802d1c4e097434185eb0c5619c430f81bb1ad238244ce814b1b9a1b6473b89b7059a54dc28988811cfa213c73c883b02422c8236cce89005a389c73780c91cca1b6474088bd860615f236cc0c91cca00b4713825d0c9606ec6b4899d1b9a38240a585eb0bee2bdc0908e7903720c8c2b282b1226239f427d883b14b50e26744838790de) (q (ReplayFast.packedGroup 6 0x3a4c9168e950fc62f9c35692e1215e1ed24b2c0a5081a25923f1c7e3245a15fc86987d30fb248ac914967305324fc23f1c7e3245a434e13390af8e6240be3e9922a9b07360c8124a61823e42721e4ce7314c20f224b2c2c30972259425f4a618d5a21fc857876f26a90f267398a61079240ba866c7310e725092817d0d301c6440c355902e95bb0dc41b78adca05f041446a902f2ae60e3c20d84bf03ee4b8486687b4a207434c07180db020a440c1e4d2cd0f72071c2e5940b0791440e1b88f34a1f3036408250d585ca0b72370c6e129d929867398a6121a52bf657f888d15f9434e869832aa1531cc41334a619ce6298487c4a8184ba212c854885094c310640e395732206097488386a10cb6287486a86cb14c207dc540942504ba18cc97087db1dc1441e881838f211e106c25f81ff03ee07ec12190af2ae61cc4158875b0f6a17949708edb1bf23b0c11b8d72a20710643f182610ee6235413386ef0e7a595a87cce7321f209c4082910314360d94320510386ca15fa87cc7e321a7099c866c731215f1f6c3f09288a15726e4b1682e2a1531c94540508f882230b2846c6bb2c4541ee51292f48a6b0c5c46a422b944a08aa19cc1ff0a6a3a02198c33921260cc4844433986660ce283cc2312af941de0948123209541c61458498a05f3b8417680009d133a247cc81211e8140a615e873d2a7d3bce7799074919b4b940fd88cca04710fc3f9839ca03f013407181f707f5406e6e7838e918f1024463500b875a487a801c9db07c5400604f80c29ffb0e9c90c4ccb9996188c7254fef809a01542bb4fed8476087c19a4fe982163c249ac4fc5849252fa7e0c81527713ec62068c2c9f5b00bc03f4f5f90a621227adc4d11b4d3d5e61682472289228e45180f49e57092c10145419e563cc408c8f4086570cac2a04f538c46167279ad517162b2c545904f2b823a048c7e54f1d82463e7a78dc87b07623362788c9251052214431187429e1f06ec7ce4f0980d2042a780c62310913bfe10f82529df73ba476c85f71bf1001699f80049de704747aa43418462042219ac341066a0ccc85d4eed959a0d6458f4ed389f6177a09fd277027e450275bc72b0e5e46ea759c0e302093a6635581d89d230cfc8de4e8d89f6138a744c129023a42d2742c11502113a060ff81f70d1939f613092e9287539e60dd961a9ce739cc9168e778f8248ba739c7db0f9e4a3a738d3d5264139be87981fb228139ae90f81bb223e07ec8734e69891612e2733c767062a26a40f98863038e1e62732c77311ad030e017811701851ede49287b692a7254ca5b954492a700e44a948d78626520a061cd8d11ae030a4ecc21f14290cde19b80f481ef590407b89d88b77171c2dd4e638d5a347c5d94b018dae243413540c78076031c26645bb8b76170458040c1813e030272cc3c32809393e021820a9c9b16349794e3585ca0392717c7752a85389e7318d1d0b6e34aa712c5b7161511ce66f8cb508e6322a70ccbfb0bc9383e3b686db0f0e0b8a705c52712f934de0f095a498fb1b6c9b64c1f983e31f469b4c1f8f021dfc60f4e098dca1bcc3cc4db780f619344b688fb1b6d25f635a88eb120625f4a034e07814e4502702c2fd21f938068bf82f123c533d68a08cf521f937ee8bf830b24b537c63728dfa9bd71e043c18cf89b9b464482882f123f1372e1a191cc9b8b03bcb1b4c818f5232026dec7ab0f5231626dbd2ed17ed36a68a18347221d36861468fc09b3b4cc472c4d9b874e311a6c8cf81245214049134d8fa3ea49d41a191ba9b073e0408b909c9af3541c82641cb839658726b6d387269535a6237846517290fbe3c592c328fe582a1f5c3eb07dd136e26d89229acb14ac699943298871a44a23440f881e310a674cc311c49297e3828a5e993f0524a65438f871e33a2533c033116928c62a38a66827f04fc5184a2d806a28b24dcc01b137117f602785fc8b2719ec2c94551993e15426b0c0cf1c1d31fe4098c7e99a313ec7ab49a5815e26925fec4151af128de2d38bfc945728dc43d42218d1208824b5c6b92cf916b62d68a2a89b31364668811d12d5357e14683dc9797226c5bf4b9dac622e740798bca9abb0e4c9a34d5b913635126a4c89b164534ce35c88312bed2a2e26284c715150a2e0da828b07c534c62348cba9123224469848a9a5d259522e8c82b10524ba42e84891912222a46a54d3191523532697c597005130de66f8c8b059230da696c78d2a4d346e99e87989a1f1dec5f34d0d85ae0b5437e802b10624c1a67ac30b1fcd22c644d88b1191521e6354887899cf14c42ef4cd38d524e021e4c69d0791332e2e5941e99931a7419685770aea17544db4c9f84be097415d41f1836a276c0f895d499271e4cab54ad586de0dcc56a4bb5973a11845da4c8d8b5e3902643d09d27124732461c8c3213930be0a9851a880f15542b1868c864f0c9c61743f9880e0fe2642d1bb0fa646f2641ccc9199633242d58cd299031694a644c7d8f060412639d3eb0bc125fe339868710f9142e2e2864d00f603c451587c70b8a13ac999897f130625b4474850b0fc204ca636c73110a12f464528bd0951b1c6c392884e95171674014400f801e24a43b044b798e634cc6368d2d112a223c6978d31151a2a2c25b4c798d4208cc3664c6d98da33d46998893143a34ba639ccf518db) (ReplayFast.packedGroup 6 0x157c02c9117215e00d42818baf12ce2344040914b0c051cfe1e483410e030a7c3994603832a12ec0dd873e8bc3573c7db944e8683022406880e30d560f241a08e652ae24bbc3ac81e9261a3b843e08ee486830f2404480e3020a2cd44d68341056e445c8ad87010e5a1f4c2af9673231e47dc85c90af262e0104aac43418112038c08283c90bc2180c4d68b41083620d459a90b100b620bc54d8340968315fc54dc105166a453cb398a390fb247dc5c88343096644ca4d6c08901c6041459a83c90bc21ccc15b82b52162016c4d68a9a962b29345bc888d16f52a6e04480e3020a0f2430185e1229a15fa3fdca810ff6355c4468d549503224c455889f1ab12636a5c898c9497395476183c11d6926b641a882f06960d02417c08901c604141e4914b0bc11cce48787328eb33b8c3e08ee687ef20bc7614341a266126c0ca84bb078607ec1408341123e06ec1fb473f83f60d02399d2890f824a2a301c87b102a022407181051cc62cd4355887f10c2180c88b87010e5a45ec3e387d30abe463c8fb928f215e59cc02091072ab24c5a301c3c90112036c07186ab10fe218433e86831cc62f9c43d8d1f0bc2041406880df056e0ad4a4c90b1032a1d648bd89ad0e7e4b2cac4958b28b61ccc84686270c06535c10394b309ce12cc9958ec68e7f218439f49ad91b22e4412181fb096608c41a0913303762e244558b408eb31cc43ac473f8b921d4c01495631541180eac38603273e19922f0c08901c6036c1bf83c881130f24044829301120f2415585e102aa456a2f0c3c901120a9c154831d009a0aac12e95cb2c06119c07292dd014a02ac39f915b0bc231cc35c89ad2bfa583c54087270b6926b6642857f102359b43e991f7068a42e239fc3c906fe097468f86ad10f621fc1d387250762218455082070e5212cc1a483dd078a32148ad84af00b60a142f2892109f6233c4e490f10fa643ca257d25b0fa64962044c3c901121cfc40881550bca12bc64f8e650e7a1d641bb829f053604142339117032a441c148883f2d0e3edc58a857f01de555c5e944af879220440aa85e10bca1cfc0448377053e12bc0829117121f1f1c3e9928e8e7f022412f83c9277220440aa95fd053e0a6c14e884b10a2583c39f84c30e4639c41c7481181120f243b7c29f22b51d66356875881130f24408837701110f167b98f6d1f2a0f147c6475990fe1dbc3da4089811220d440883c9020a1d640a680432bfe580c233950301ca4b7420d82b7166a0294055911722be1c04396915b2bfa17942f0851318e6214427d86b90c5620ac3a687b5135a26bc970934d121e36ec14290ef04da292a3acc3c910220df4082808910220f2420d82c10eb617940be91531cca28e485890af0a022a6a1a0d0df21b20bcc8794195a3c6496c179917e811320441e48089068215fc1bb8105032a59cc732914e832b05541bb85e10bca12bc46c80a501ca024c0ca44af86ee13bc46b95032ae214c497f840d2cb106560aa83770bca0d2c46c84af014a0b040728759032a012c70b4341811220441e4915322b639941bb837d056e041423383411e6929064558a4093472b8c4558ae0868328e4858811f220e2e440528340811320441e48d1f0d5a21fc430885f134645ec0aa85e509f60ddc08295ff2c0628fc59a947f220e445c38087d30e5a47dc1a2931712462564044874ca2fb12d49d3517ba2a64d548ad489d8e76165a408c3c922f605541bf80dd06260e3c2f293b92d0e57f43ad83c91a3e1ab443d887f10c2217c409881109224d5cb0782b310a220ac3da834b113a17ea8bdd17b22b542368469378a2f74ee41c787510d5a21fc43087b522a545be2e28a9aa2bf016c02e90b128c6441a8add159250a1f4c94151598fb2455e3ef9288a2a7454c94387c12509454e3e687d9251d4546355820b13721a140ec410d80d604328a7d14b069135f61218d7ca29b0d2c8a5c4b3172145260fd8b90a28b3dcc1a18f949e833e64798811b1e8139ce73991b8928f01ac4a350afa15e49fa89bd28923ea0be4826502fa26e49f42828f9686930d24817513789fe14047cd47018e021c1c8c75117a22e4a221a4c34921120d0c8494349869e0d248d450b19ec63e741798f72a05f42c48da834523dd292e8b2915d068a41fa51fc467014a52cc072804b29ad28e68179284913b292c51f889d14710d3694591f5069a42da899d1ef230e0bcc93b51318ce6567a895d051200a0d1c8094c5191b20d461a5802506a122464488c50a2533e6cb0c90b6a24f42e47e5830b20fd446e185904695bf2b7c8de4b35966a46f288bd18d05e647d288ac23f173d441e6d490b8a20720a442850d3804a081a6d4d07f05e6424a48bc5eb122d0d466d4910486970d441a591bf068647e21a8d1ef24f20d1c8da434b86a20d2c8d44adfa00a0c2c8ae4a978eee39140578adf00d201b42ca810f04624b02196c32d152d31c6942918b0616412a56fc10d0212165411886372581236646c91bf23520d3484448d995be2364637c34721752b7e8fc8353212516c66378adf0b6231c2857d18905e647c2817d1f305e6462a739d28706a642d259ad15d05e646a23f1c85f293218ba3b8c88d11362d8a1e4c3c9245a1f8c857902f07923a4c74a8e730e62099c3da832b0ee21dbc7408b34a15f406c3f140c78a8e031a3f1c3c91ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a443e884d0ce63d4a083c1390eb6052c15580891c3204e43a8875b02960aac04a8089020a39c45bb833b1c3a041c2f24b7784ba01345bb8a8b17f928f68d691cd245e3e0451e9024812b02541c743c786460294a1540958272052c04a83c7055a51021e3c139012a3d041e348b18d5a22c4101409582723d0462e8c650eb6398477f8147012a0f2277fc14b027231943a880890f161c8412e8e899862398e4928a989cc3022470cc795190f179470e4c659e82317409c808902960414738875b0ea23194643833b0791321e12e813d18622ff2632c72104ba38642fd87890bca31925bbc25d06460294072856518624b1209ccc8702722dec5bb4c35a45e1f1c915413982720ac40a541398272321c5f4cc0127712dee3e787e1251504e60a58c8727722dec09c8be896f7321c0a58b1b17d22dec61a8c858f9e3c748284c4185d63dca61acc8716ed2dee15793b9097212fc10f8089009a0c8c05280e50ab615945b34b7796f621b209cc1391ead29867ed90490bee414a09cc139188123665308f8086772dec89582eb067509cea638b76847708c4101414b84e60c9411d8c350296236462e414b8836052c15d4c5381b21e7261ac23b2772091c13986dd27712fa6198886c867746a419d91f8812b02545bd48d982720c9406c8c3502090d2e033859c847709cc192808918a6236420d82bb057a12e41a5823b0fe228545f48795020d2fa6a9685171c322fa246ccc5304e60c9446c886c9637321458d434b96f60d2c19882bb097e3fb450a4e1d9c323192629c27318ba4ee41e4834b16f6314c20f8eff0129314e1398b7b06960c9415d8c53142938663e687e5245d319691487cf250d2366198834b16f602542588fed142a0aea2d8c40d057509ce139837d1e810d462598c9e84e702247a0837704e616c463288d906a2041a367cb25114a319a083c41b01c2041c3f88e710f121b3c4d6c41b14d218cc78848d99e8209cc1bb81051b9a16c463287c70f9a2f7c2f2875b1b1d16c60828dcd01122364436841b01c216c44d687f19c3222643f84e199916229464849ad91b221b40828dcd011239c43c48dbb11b221b454586cf0c6516c60828e630f9a2f7a139cf4106ee02242d88c6508363864730856501123d0463287510eb60ddc70c856d0ab6106c0708e1d0f321da41398351135a3a2476e8f1a9d1317142e38c6884e7106c07083770f321da425d8273021e0d4411d4e1d986239c49629563283e188c31a8e1c9c3328fca714c6586a221b22d8cf4106ee022446c886d083603842d885651cc516c67a088d910da02242d8856b168e2fa44d68f0f0b6617143ad8c6497d346e48c59287216a2fa493d45b18112106c07088d906ee538c3cd876b27d63a2470c8b0f0b61386676e8edb1c313d0662883c883ab18b40ea4f1b9db63a02787c7df0f9a4a2a780c7890f1e4b144148f010e8529160008a451b4d3bce2b288bf98e6398c3568687117d3a268a187cd227939c64048a2a9cc71e6c3b58c729cc30b049be96132c7938663cd86ad03ee4cf26ddc7c71b1f463482682f123e9360e8c391ef05e2411a64fd44d1fcd321e628886c936b22ac4da4c85913222ac5914c67963e223458e4b1ba98a2c6a0c1c0d10306512a62ec3310791314e10f809496f746b48e68347245d22c610581e304a50f2645883c8968304e45a04b45862e55c219ac335190d2d06035821f296515e62bc848729f11e9e10f87a694c3489c281922a927f3a245308f80913b24fc7aa4833913a3d02205c40b10660a422a0c5411b052cfe85c82ed2125052e0a584be94c329849144b359de6447a570d1f32a26412a56fcadf0686404c09291f295bf49cc092904695a30d0c012927695372a6c6c74acf89f6179254dc025227d26b6570889915cd268e93b8025228124fe7f3811720e9227644e904b022e42d244ec125023e3f2a417d145004a3d52408c063159d0cc619893f08edf016c7d647599eaa3f9c092913c8e7f1ddc3dc826717062272380c6550cbe26da257c67515a10f26631889918b90d0633b9454818740147b68125237102261e4808901860a7c14987332c520cb2061c34101120f2439f80c304ba106c1bb837d05520aac0828f1b22b61ccc257884b0e0255cc39283b12a822c5450787590ee645444148e188eb344dc62987d31e1d030e39f834101120f24196837706fa041456f80c30ee6523c00d80130f6a106c415873117f6107404d82c0818704145de832d0e66454c49f82b70eb61f042f28ee1209e3e7429b8e99013a02bc06191268e7f406c1a0c08906823c6c3fd4701a9964eb4355861c86834ee41e4837701120cb41a087fa8c070df41c7440fabfa3d7cb0743419a3e1ab45f5408987920d0414983c90112038c06d834105561ccc1bf8e6522b60414355840f05520a9c4259573076220541d3880b273e2c541fb8e0703ee12cc80f92e1088221a2207c3c906820aac399915b2ce63994301840f0afd180e4088c84881f0f2404480e301b60d04155873306fe39948ad967322b2347c43d8be7074e1fdc1d883ad0552207c6bd840f095e12cc3dc834907ba17244d183c50c062d1444c8b3e8c0701ec0dd8c671cc231a22f0c815071d0d061e483410bc2399438045e18792022407180db06820dfc08280d10a6e1cfc14e85e121621dbc883829f0536) (ReplayFast.packedGroup 6 0x1ce437781cb071e2be420e806105720ab41928b83015e0ca215cc2bd10a2552c023865f287d050604480952606030c0e5814108360af419d8089012a4c0c0e58c0302830c6404a80890ece1ed439c87b92606030c0e5838f15f2150415c8141083e0ab419283490f2a4b4451e434981860c6457c8541011202540e593030ece1ed439c82b902820ab419287b90b0e0e3cab995fd109221dc43a83c906d63a4c53b8e0e82830e3c42881410f2a57f218cc09501124c0c06181cb1baa0d241988319285a0e3a1a4d42d0fe105061c780e128821cc41588c350649030e0e58089012a1d9c1a4954726061ee43da81c70e72030c1bc8141028a04ec0828799129a334c1a782a7193d0d3e42887010581030e04a80890ece1ed437886ef0832071c0e5834f012a0d24b3980892a8e072c1c7837f0642103c159841f0812180c4588af901860e8422083c515be0f22301caf9004a1d62207c38f01120254981944103950d260e58089012a1d9c3da81c70832283c3788349069f0ddc53488150f310d2604a80890ece1ed439c873b0f724c0c0e5838f06920c841bc879515f25104159841f1066103c458434998ce0dfa0e5c0890692072c04a93032ce634ba18cc965026e30020e5c3490ff64ee404480950ece0d3c301882f055a12e425f95730f7221b41988dd5063254ac39f877705be0b7435485cd25a2281c51d81cb1eb520be9dc83490c0636c21a8c8750c150d3e1a4809501124c0c5f443498ff64ee404480950ece0ddc1be81052ae64c0c3dc87b510da2c6c37786f10e761ce44a683492a8e59cc1a782a906a2030c3ac882f09662b7a1a8c089014a0134308939f285219948468edb0fbe3b7a1a7c095277202243fd8377020a4c0c3dc886d06fa2c6c3b387b50e7625341a496732a8e1bc4377834f06a22f7c3ef8a9a86a301843fd93b9014a28540f1823108a90d3e04a93b901124c0c20682c0869314ac354957325a2165c2b283510552227425983491cce39546ed834f1da90d461be83770ece211c1a8948f135a281a1a8c351069137769418f990a0649ea697cd2f0fca1f7c91547f5a7aa1fd49614d2fa4521f849414d199a32389a19dc941067532160448541166a24fc2b2960f059a07ec9c84c67a64a2532632cf7305e23d8a301c0892606025215cc2b918ca180a5fcc2eb20952e165c28f4c96f71aaca3741eb8762570a0d6c1ad03d52dde0f18bf8908b13142638d2e85730ae47e54603a13a046c914414b8eda2dec4d440958296025409c432981121db4130879110520c6c20f88b12d0a5054194865f29e62124278892485734094090904a812b2114301884506fa025404495471516052c3b682612772105415c4845812a0224aa38a8b062a1db4130884516ee1fec704897714d12dde42280950112551c545814b0eda09845bb841b05712dde0448095062a21144d4886d16ee1aa497c86a9062a26a443181c50166004c00d876d11ae551c545826117fe26ec25983a908892dde04a80892a8e0c540a588bf1e1e39ca423c2c1096a2272422c0950112551c545831502961db413093b9071e2be415c82a70566211442342b981c20ae2423ce71151602241608833117e1e3c2ae8f01258a20a4423960b0e8613d42f14af9ac662be444d8b1e908b022404a83152772052c1c78e712a8e2a2c3b6826108562ddc3c78565258a156c4148743108a18a454e4b778f361c749c54a3d838a281e00d9398935b090c5ff45b1953a145e2c48a0685733c44425414b811202543b682610e2a0ae418c89410b620b7c013814b1ce226b20a5c09501120ae415885170b620abc18c814b185a2c6a2d8c3190e2a28f49dc451785560ae604487150b622ddc6338c850572145c3ca87fb0eb61d446168095134a2a2c044876d04c21e543fd88291c3a154c2f1859d0c463a9a28bcb7718ce16c415c84bf0a2e056470e45178b62319c28b4c85811202542d88b7718ce375438a876d020a1e643cd8ebf18a21aa415c84b905be317401180b501661a3443a90230769319e15b85b098cb049c08c90b498bb121c16e4b778b62022438a80950eda09849dc838f18ba1e5463282b90eb61d4463385dd02862dda633c751071e022438a8e8898cb16c41c7808918ba1e5404a83150a2f145c70e4c5da772022438a8095147b1d4461a48459dce1f3476e45b18b6228f4422841b057531467198e9305fa369a422c5b101121c5404a876d04c21d444228a998df217ea422c09501121c5451e85b10ea20aec422838f04c22a6261ac38f0eda098473885fa947b16c40448715012a1db413083152a8e1e645458e710c6516c69dc8a3d0b612dee43181f2947b1fec9dc80890e2a02543b68261062a551c0068a8b0d5228f45bd855306fa21b45f581c510c602cc4b585e30ea64e7472b8ee706a637725bdc83306fa2c6a51ec0891baa025220ec41d147a48a483b8f98947b04940938f80883b409483b8f3082971db46ea82df015e1502083c41d17f6026a04ac14b012a0aa4083813996f630d2083c14b0562025662880950272106c616810686770cc43f8410798a2041c0a5808906760b9419186cf190a28f219dcc51020e02240828c5d06761fc262ec79d0aca3872628c10718a21fc2367c6cf1132319a083c0950272300c09c80950836052c1558c2d020d2dde54593d5124a)) (q (ReplayFast.packedGroup 6 0x205ca45480ba1d648fc2fb924e8d7f202ca1046918d2202fc35f48478c3e07646a09310908b078410c450d907214322a7c371017e03c429381310a9e23843348cd4905f0acc42844eb89961a5427547fd806239e23fac1e112f9197632e8afc8f6f02fc3c1813112f215323acc88d1a4d1d065e58b6089d713ac4eb46f1915a1bc239bcdb711ca1c0603d95ae8de3227c4498d168917122c5be888d16fd197644d88a7164917864538b808b0f33cc4498cee8af733c44468cf2881f103c44f8a70881f103c68b44a38ee22d92245c89f11262e02235cb23111a2c8220dcb61113e2d8a207c8931a25102e41193f280cf019c97b440997c649841e4440381ca506c052862d25e90f4e2388d6880c7018c03392fc840b078c1e9802104090f4e0f18205140e004400f806120f50f262d9893a878b1a640f08616874336547f541d78cba075a1c3c47d08f62e5a1a8c6e329bd0d366de8b3686932f042418ca086532d3c23e8b2885731ff425b42a18b8a01ec1bf8f86836706cc248427988d611c45d6424d8b7e1e0c126425f8242049c7944223824a3f220a1c0a71eb904e609c9017023e3f1a09cc117024a425a04ac715272a1cc4b08930481130254044838e812b02249dc809502720a6c14f94408113088c0a1809504f204e4044829b06ee1fec3ce81052a8e0a7c425937d182a0a82111c14304f2022409c9547012a0a7c035825f05360df41bb81050572088c1d08947296628fc2b286b92c2606cc245878f1862188c31484bb2a1e359215cc13906ee041404a814304f20224aa3829f00d6513c1488741129a0a861d09613128d050e04a82930273025413c814302720a5c1508349277104e60a193b9012a09e4035813905720ca4a59840d1cd25612194c143277209e462782b982864ee413c8095011204e4192930900d60ae420684a28273022404a8299044604e214ad02f1bb9050e04a827906520a5c1508349071e02541948143054a022414a8138869312e44d284bf16820c920a1c09506520a9413c81431a5d0ca620a827906925614b438095051a0b14044834d0652038412f9303070e0c942078e1c8693022404a8279069a0ca41c7834901290ca603584b9097e1e9c5a08507043e0c9408482990162212c9be94cd076226e411183290b290d3613c834d2b0a025414682c5185a0224070825f26060d441c3c38f0eda4c242fd8a990f6d0d46192813d1c390d3604a8299109630b42f0433b819e4b740fd94e084f3025413c829d04f2025419d82a502710a5603282a50542102c425829704be1d9c39e9029124a5a1c00c809a84f30a5413c87fa852b0cec5458095052a0a6c149829f04f202243f8838f06ee04143ce8351069a0f242b283c4863307a4223429581120a546ea833b066a09e43f842958a8209e414a86ce8573100ca4d427985720a5404a808904f20c6414f832104463bcc6ea840910d90c660448279012a088c0448dd505720cd4436427985724ee404a831905260a7c14a825f01120ddc082833b15160e1c419889d225222fc25986a90aa615741e48279038a218c97c80b312d6182c22285e30fde582c96243c98f8e37321c3c2b9052a2c6a18cc2b9052a150458d42b985720a540448319070e0c841bf4387870e0ae414a893f15f10e1e15c83190b0e0a5404a825f01121594b0784c30e3e0b3463f829b0de10c6615c8295063220cc57c43198572161c14a809504be022418c837f05361e543c8878b2c1e57f4261910286330ae414a854115f10ae618c8295012a022420d8349070e0b141bb82b904463c3c1e29282870f022420d80e1052a025412f87370eb6103c42283c90ece398a15cc387284e283c2ae82b9117d0e1e9be85e50bc61e242a9857b0b390c660448095052a0c64601432993aa583a18cc41b01c2097c39b829f05321d6c25c83250eda0e1c1e98701108a0ca418c47018bca178c35487950d72052a378cc8515f1180e25f81fb0779161e04a82a5053e022414a875b15f2150449f840f8aca17921e4c75b1516025414f80890e2a1cdc14a825f1cc61e24643437998823cc21a8c25f0eda0a7c0e2877701660d4214ac09501120a5414f837d06f205546ea833b079210261a683c59e1e1f1c9434379852a0de4082837d012a0a6c14f829304be022419d8a8b07421db416f877701664ee41a8c0e1109620a43cc887706a221421d0cdbb1b990d3e84982f120fd0cee04a822301110b766328f30854700d452f4295852a0cec1c742958112025450782b9052a375419a83c9211e21b214ac089012a283c15c82a327720f2419a876d069e0a5416e962b12990d3e0448095141e0ae415183c9066a1e443b693b9069e1cdc09c434f84be398a151c089012a283c15c8c2d054604e2194c829124a1fd215cc25f0ece1cf40e384190df90a561c7825f15164ee473892c5052a0c943b68c35124a18cc38f80e1057225fc150859d02c208d42ee429584be2a2c73892c50e420a6414b82950dfa4f540b0876b066e0ca21a4c29928590cee84787fa8653509c9be8dde863339c44928a688573188c31a95348397036c629414182aa0dfa09bc1372c79030e35681e50d1902560e58415081e0254061908f0395025606181cb011202543b393030f6a1ce40a0831908360ae416143198186022404a9303028259cc18c87670f6a) (q (ReplayFast.packedGroup 6 0x17ec01484c51272089c3cd85cb25ee31e40e7479b8b522a444568a6e844f00a449c80190dea009c3738093049650642e5879b01ca2f9c60440218b5200a400c86f50df21bec01386ef0dce14dc2fd869f2b461d7449c8171044e0084049824b0f3603945f38d98844f16a44568c2080430064010809b0b52130c53c8a7514d6280c4f7874b0996089a2d4c6f50df21bec37786e70bf628342d449d781de06122d4c5a90cb64484507499789fe3e924b8c6f5004e0b7c1964957882e063440a83b68fb7159451147af998232f42658cbe8ecb1d945ca8c5508e2312a3b2c76508da284a3b2cbb708de2ec236cc46308c22e82071c0e32c3d1a96352959a8c8f1f043e3929a8c371f3c3ed92ae8c1f0a34aa645bb85ee41f22a8c5511f860c34842455186120c1c7e8445b88b60c241838fea88b73f84186910087ff0ffc17d830922490ffe87d830322010f3617a91ce878f3f947f382fb1fc10dee30d957118510dde057877725de1a321aec3a70c1d0cbea2694fd193d024e049837b1f6109f633995dc84e334b419741338dc60b8a049d079081a024c099881512f2283c5fe41bf878e16ec7128b04835320ac636413384fa41e41bb81bf012610340d482bd141e21b404783bf2afa090c1398a9916360b9424d886b0112116c4aa891d0d5a09c42a8835d17ce21ec43f86d9103a4f541d887292a6604ca1aec79525861ca409942bd90da2a645c48479113904ce0779625120e04444738931132e25c444c8d350f560dac2df835d1bea04ca0d4c1bf03510aee07783cc84e309f41389079153109c613e81bf2afa22ac323824304e6024c3568b1b041e1034507886d01de510c48388e706ee503413883ff0aa2126404786d90f164b0c14682bd057651fc03983c7140e04b417180b906491b660df809328d621fa2a8d38f03f654f2162c69f283a2fcc2ef41bf93ae024c71693c32d06218c20686ad2716347cb2c81e90db21d943d7880f0f16255c121824b097209cc31e8b1b10da2a6422e8bab01de085c482890711f6239c138855100e606fc0ba95c3140a02e40678393025a0b141e349d781264f0c431840d13ae193c9c58d1f2cb207a436c87af101e1e2c4ab824b09722c6c4368a9908ba03bc0cd88ab042e52a41388551120a0fb403993d693af1ebc121824b04e5031e38580c6936b25ac65849719aae500469e4957862a12cc22347af83d2024c35688ff081a12fc1908d988b0b1a94aca44838d0619f439a93d48903120456f4443a7aa539a162d47f058a27aca4043ff81c616120dad39b2a35024e13e8092830b31ecb124093812606140da8fb7135a2f520dac18501263edc452888d17ad06160c280930f5e0ffc58e8aa7154a32247d98b79036a33740f0847904325a1c69043ff8f5e06141ff8649036a1b3c241889908850ffe3d78185036a0ffc52447af830a2a043d78d54830b1fec0da88a5030a1b3ca518ac703c21fc44ab888d0432348a4abd6870125120e2068a552af506d6049840d090e59c404994391f6e121c0f48f91276a4cb450781b52c72596a221cd3f1922310c6724093812609f6125957c825704ac2f4423d88862fda0d1c0f11901024e04981a313ae32ca0d1c093114a2aea0cec86f0111024e83c81a301262c745ea87fb154e2a947d98b791ab2120c2068c8901de17a4483837704e2239c498836b0f5625c41ae8d2104fa1d6c15e4093a0f21fec0d18185111a283c306819d037210345eb8b1f1552322c6a685e901de190c482890711f6239c4b88d2306ee09c43ad89eb13c201cc0499489037e4b742df81752a6634e20c2c7fb030a4c6458a41858ff6061458a41a3a0f226b4107840d0d9e068c32488a5047a1264592423d914a068c32486cf14e208f20d4c4992819068e3fd820f030a183445281a314e2255a0c2c243136a577c58c8a19030a033c0d48a0f00552c9611e8a55097508f63f8823d1583226469f41a3834607845ab43ff881a090c33195df031a12fc18e83fe83472cb45608b4308fe068c5b985c70425255e5b98b6b165a2b044ab8b429647065c1014b1398fa0b8a57ec6b51a6e3baa579c7d524552a6e3a8960694ef022ca52448195362b142408a7695bf2bcc566847f15cd2b661de816f07692b56415865f2b6d11aea0b846a958f223466f4abb911a32d254dc48314ed19163c592c31052191254cca3d2bc9253e44e894e936b03740c59540929f191c66d4431929e10c2139c9b504e52a2e27884f50bbd29de56c8485158d222e6588cb5111632ca538c3591d55283e0e78a0e94bf31d423f8cac8c1f0e946b6860e8adf15bc6ea857094a30c149144a3d91322c4a4ebc899197527563549368935b229444c8bdc92fb22acaab497984c64f421efc3df11420f7c4478cb892d722644558cb8913b226444e43df87be32ea348c415077916f62de8690908f188442345a58d2a598a2a7c5a50a9d25961728ad4928f0124b4449338c5624ca275c5a109d50f1e08a916e818704f41e340c18be2030a017c02f018108e60da95ea83af08e40eb493b84c234322e8c62b0ba10ffe1ff8aba9267187ca1245a385f2168a45fc0d11ac122c652880f4913b22ac6714895a962555430d45858f2a3cea232c89919c90d6e1ad89330b090f7e44a8cb6870f11941c342298cee0f7a0d9c22f2c7606cc1144849882a) (ReplayFast.packedGroup 6 0x31961728e0898ab0b9474c4aa785ca2a9a629d0ab02090fbe1f78104986f0b9461b493b92760412627ccc902092a86550810483e307c40824c4b85ca346a0e2c2e503893126a68810497670b945d94beb85ca2faa4a6c2e512993106b1c810483e70b940f94c3585ca5992618c2e5225930a6172957098430b94aaa4b7585ca2dd21fdc2e507f50036172800c94570b945154c1985ca4e524d3c2e5134d26564ca810497db0b945f64c1585ca50ea602c2e51a8130061728e448eef0b943bb4bfd85ca57fa4bbc2e512ed2fbeb168104965f0b945974be9a9de04125f1c2e5261926a617289a897b30b94ab24bd785ca514a5e5cde702092ec617294f8975b54cc0824b8385ca2e0a5d5c2e5291d2ea617292b291ab0b9446a481385ca4c8a3cfc2e525dd1e363c681048f171e2c08243238646041218fc31f02090c5e18b8104863b0c7408243218642041218dc31b0209037606e810486230c440824315862a0412189c31302090b5e16b8104819f033c08242db85ca0b6a1bfc2e506fd1e76172879c8f330b943cf42e185ca0b8216fc2e505bd1e4e3c981048f231e44082479585ca1e620ecc2e503b10b5616a81048d371ee44b446458f2a041226bd40b0d3619449c888132a722f6447c935b10f6014c430855d28ca191426b44438886041247cc8f91036362a06cc4cb2276167c103820902ea03640aa8ae5020a0c0c89140ff81fe33a25c0cda10209240695e890096ff411c8138bef060654ac82d416b82d6535a5b5c0ef21292d863568bb31a3e4e2c4a694bd0eda1c7437e4b5781c220545a9ca6b1e992cde54893b881c7038c082418381be060a0f6c1ed00550b9e0008b3705d20b9c7194b379d260bbc71549b59aaa113c66d496b936a25aca534b2d871a0ed2592c09304962ffa58fcfe506063faa58ccb1920420ba48074b1986020bd48e44b0f961e2c2e585830105d23cb2587cb1906020bd45874b1998920ba480881bb1fa92c5eaaa8ba8961f472c0dd90dc96173cbc17a8f70960b496c41d928894c30bdc8e749fd93fa2c1492449fd85d20c0c908480b94c2202c180830320c241bc2fb8fdc9017202c18689fc96134a6c90082f724e92c1617b91d48dcf1b9c4a74005a69a001256fc0a91d32119a530cef714c20c14879927f0bee4a4256dd28523160bfc9144abd83762aee789808087ff0ffc8a090fd05fe447a558c7730df920964128bd680330064b4544838032120a2c2c0190b09110e00c84428c8b006432240d38032034a4eac01913a90cee00c833a8fc700643f141838032060a553c0191cf92a9600c90029547006483d422b803208aa1f7c01907dd22a600c88a89277006449d4aa18032324a0f8c01903e1174600c85d0952b00645514a9380322a82414c019105129a600c8a6883a300640e84879803221e2548c01917f903fe00c80fe810b00640424a2580322892543c01927d129ee00c939c94f3006488e408d803202320b5c01902d5115600c845493b700644ed462f803218ba319c0190c6529d600c943282db00640b64a71803251fa03cc01900f129be00c944a94d700649ea4a4380324d3a492c019124928ce00c938c93e300644f849bb803226ea514c01925b9288e00c92e8943300649754a1380324b1237ec0190df900ae00c802a8eb31d646924a118f8e3e6a507c6e92bb5283668f894e940b28148d182ef2421281618482f722d91bee63886fb06120c347fc4a038126520a445c2f723a10f7e1ef888a86f7024c1bd810493ff0c241868ff093ef523c1964387870e578c5e147a58f4a33b42d58cfc93eb18ac31892e693df3a6c9f18df293d71c4c02084ff29b258fa4f0c019144a4aea412c88d17a9119641288a508c926f6305884c92e3188450848a196a62de2441d171060e4072412cac719b91e6e05983908df74684183906488b7116c67a46f98a0615a237ac03d03011bbe71e8e3f0d191b9e164886c8b5f2c3c37385af0b662c2a373cb0f1612171c69542c5995e092c7a982c48c27475480c830123e917ee4de81048b53182c36444c784c20974a9e8882898b092ca0e44c3a0660412256c19b2c4a061448284ad27ad0ae6350823329a9094600c8261293903964318d4080530c1c8b6402789660cba010c01910f6038434f865b162d006600c86f50df21bec37786e7180a17ea00cc019114e006401085a9115a2ac200cc021003229ec04980270f36008437a86e70989009e00c8021005227dc0138a7b0126041437c85a90dce208437a879f1526580c05f8a3320dd00a6506879a804f1e6c0148939003200844fb8a7b012604142d48ab10f361bd4373879913fe28cc5499603017e25c4aad8839054e410200cc019004e227c04981050f021bd437380210f321e6c2d4802909861bbc07285d31b0a09443ae8abd150d03963cd89ff0572024c08285a92c0627d405f886f209d009e00c85a9183229e200cc0190f36008437a86e7004e039404984c58f3227fa072c5a9104a2a42013c5a9004d00662d48019004f184c53c40198dce008429b86f50f2e1be42d488210052006426384c5004e024c0828a2925220b7c90b82e905ea493c837951101c90ae62d482b915211e6e2d480210f3622845218ab0914316a44508a948f37008456d422783c608cc60441cf8d3e568a010c0210dde1bec37c86e70dea)))) (q (q (ReplayFast.packedGroup 6 0x3b46f38dd50e3a024c60c88750d5a012c0fc83b110a633b43b5933d08be182c314808900020bbc6f8814d02aa544428d8d191c7937c66058d8f18e638f2676cced01251bbe68c8d8a8cf71ae433f867b0d6e16bc1aa8edd0dde0bbc73d4de78f3a024a6efcc4b006e3ab25cfc30105d240525cdc0df17352e565cf844f17292f2605280d127d52e6e068802a8577387c70183091c2503ce15d8b9b01e62f226eec32f01252ede5ee844f176d27c604789f099bf337c81b4acba32e416c1839276847f2c9c11f8aca981f06fc60785ae9b97496c17c90369b8b3eec7cd82f71ef536f68da82f5235536ee60595c91b1e31cc7784db1814e435a6cac6a11b2a30226d4c0ed0295368635583911b2b53a40f382da872b1aa412e93fb0d1a0e9c1ca862b0c521d0c4ea48f5968a23d40f486ab074a081a6c7c59f0b5e4b3c0df4d8ba22644f417790fe9b0b346c9444d6d80a201341014d69982a1a3249ac62d0c5217c449a4d658c46189c0384cb9997244ca2ddd0991b520c242dd4a399472359417b830922d5359690782ef234135867b082f71ed516ee2dd90989abb029c8aa4d45a0ca0bd49074d419722024a69ec20307220114514434f869e34aa69bc2ef1c05333e3558183199d346e68d9019061a484268dc2f705ea419a014cd8f00520bd468d4d2fa2c6404418391e29a5b497417a9042979f41b49478307234928167708db9060e390a4ffc3e713fe30a45024ba19b8a2f3c0798ba09a573f1c7e182ef1f95346e1778ffa9a1b1e743b5897f19db1c74b274ccf94520822654c1c718312f163bb8a3b0f0d10e6049824b0d4232bc21c84ba940b20fc423ca05222d10e65728439108d287e50f906b107240fa50fc837143d27fe4ff8cec88eb333c6548475178933f63b687210f3133d634f860b13b933c6174902c99df1ef474749ff98d620fc4ff9041060e4612676cc6b2a0e20fc6fd4cdfa0220bbc7f844138826496441b925e8f0f1ddc602878705b533265f895a0805300a480c4ae38eda2b8a2a8c551224d330601180151c6932fe6e5922499770bec8b34cb999720bdc17791969973459c184920299271ab4072887e98bb024c47f8bb30f092e760308abe833306c40cc8b6891c72384a1788e295cb081c104804b17ad29d625480888513136c1444a3f8dc629d24a9c2f112a518c61b886308d6328fc049416b82d61ac22d0c5a115c9102e130840a8d6308c43584b1198ba024a061c04d018515e62bc809295c70b7c0494ac984c61fbc37e473792f22d5a2dcc5b90e6d2a5e2d38e0a8f6f2a5c04946318b7e1eda19dc0dd0675174631885d0958b29ac43f446f88e211bc56240f9973a2c4456480f915c530f633a8c3c990f01ec6684bf793722a925e6c001167b2cf417482f71d512cf674982ed1dc12c9e08a8b2722292cae06880b6964f08fc5e64aa796562cf4593493580e200aa44bcc1310261b8c49a458189fe14147bb82ef1ec906560ca858122c60c248f5458185de0bdc8c242ff85fe38ac72183031c650bfe17f82fb06123aa217fcee105fe3a4a274c89700023b841798e3284bf2a9c4d342238d061a042c084e91dbd046e3bb8bab27090026111800904be046c79f4ab19562490a111cc9304452afea0a8e4f0135064e0c9818700552ac61849176878f2ac41e383011c092ac61e3911f060e43ea503c187032609424bdc39d0775259683283032055097e12f8abf001123ee3e08eac8b033c6478b868c83ab187c0ea425f957e097a205c73115610e5e38e964f183240943b6903129621f1c1d8902d05620eb458742a1902a1a42017c397005d019e1b8869d09f604540dc852b0b960a84033840b0135019e03080668a9b01ec0cd811512ca160444d8d450b8a13ec35b8115037214ac2e58ccb1c960a8430f8623140e2a7497b8c8706fe50fc0238c2a839f04540cd81b906e2073c677850b19fe153467b852b1996392c2e586230542165ca1f8b8306fe037c02383248a9b171403d83710f0602fc09a88e311ca25d447d8b690a9a2fdc7658d06839f073c9668cff0a9e33da2c0c3c911c204444bd8580996b442c1e0910c99631fcc434411b8242046c7974c93823e324a111d3f70252088a656c3870ec932862b092d4993f218c18c4c93957e4fdc08b902a990f1dcc1704c858e421e52530cc8514c248dc174920294c30c0c5304c85a4ee47bc176922498ff176434e8c7e939b1c8401b470b8e162732640c4150c66212a63fc5730ae21c842968794944b28941124c7d9aba4efc2484a758dd614b453a49179052245a63dd225208e0bac8f74c758e4209740fb81ff267a58846258a6b25cd2a369bf87989203159463c4817951a205c1da42d5a65a0b544ed435d8caa20641db83bd0eb60d72172c2e512012d861728b60962f0b9458b4c1385ca304a56fc2e515bd27de17289f681cb0b94072414185ca0502201c2e5080500de1728036941f0b946f846a585ca283a1bbc2e506ed04163528104912b0b9444a45858b0a0412138c271020931c6a60810481a7034c082409381260412605c2e51815211e172884697e30b945f8409585ca0252150c2e505410cee19d81048e7f0b9439f446785ca119a0a5c2e5029531761728c5c8af30b942bc4c6d85ca454251fc2e5147d2a5e1728a9697ff0b945ff4c6785ca4dd260fc2e5183d) (q (ReplayFast.packedGroup 6 0x13ce2128565009a10c412e85f10c52187c28f82a9179a02a4279802a813b0eac1d884250baa097434186810ce2187c04e8577110207ec0688193131e27ec3ad84bf039927ee30f86810ce202742bb825d01a213cc0c9498f855613ca04ec3a5075610c41d8842504ba17bc314861f0aca027428f8a7117321db4266c5af00010276315843107620eac99484250aca0e9402885d70a6e13ec12e85f105620a5c04582a9005602742d78001140e25044358799131e3a6c7588e8f1d163a94387803b0fd620ec26693531005263e1808ed91dd2376c38781192a911e66315862d07c636fc6d28d9f1b46365c6da83c110760dc457745af8b5e369c1748d9e8b5f0bd41758e92886310942ea825d0d0a1a042f7862b0ce2187c0498eb30aee19145508bad07560ec42188481909e0732218c74f03991096314861f0a360ac428c43f185562142150cd371c25009e08487890d561874150802713f628741258b252ade32bca0e84bb0406172c1d483f1053e553424c43f1812600a408783f1069e03e46bc883f1c010fc608783f1107e03e469582f508490fc666f82f51a5d0b161778d92804f024c01389a906490af615e82c4804f0a8440a81090d56187404989a901122a644a7886d08f20b2401382c5a2ce0c1c5fc42a182121aac30e8789012625e45158b9310fa0e4442a824b048e29a454c8b1b129e21b445d81e1076a11e41648903070210c2084c09302120a843ce956d09010a860848261058a024c15086ad07e22b8c00d801313760ec4240d38b13510fc608480930eda0a8420686ad2c9e1c7425c938b162206d21cbcbc918a10a8620681090eda024c50787990e421c7425c8b1116c108eeac786ad2b86082c3428c3482130a840498109058a0c941cb900d0e4230643e78cec8213263c1cb82a1058a0c94240809307620e9c1018247049608ec39083010f3a593c60c86ad0ed6082c20681e70b5e31cc1f881088b5f474c0df94590b5d0fc62f28c73011601ac1f8498f85420b1419284810762080c44ec24b01110e5e15082c5064a120404983b10406092c1cb82e901110e5e44e82a1058a0c9424080930762563c1d3849b204a3f5c81084270f3a21ac19b8457188a255401f88f1072e586a44ec2c501260a8419284810762080c12582f50111120615082c5064a1c84049858b09021e74b2786ad113a263c17a82eb1d264cf40fa911e931f024c3ce82a1058a120419287212c9e1ab42c5898f1b3e4cf40fa8fe4931f0b1404982a1064a1204390889d0f3a593c356858b05d2369c99e81f51fcd2276049879d05420b1424083250e42593c356858b00024cf40fa8fe305420b14192848101261e7435687212c9e162c000933d03ea4424180910e8c27184c17a82eb2455221e21084988903024c162958f1e9a1e72211cb6f11562dc2150c2c501260a841018423076236b43ce4425860e41f2211c2c50542377215ecd8305ea2fe2150c0930f3a0a84162824b011212cc25a82310486024c3568c9f08461da43b3887d057a0aa41d883a705260aac1ee8887084a41743e39058884b52b4212848116b23ce47ef81bb1a590af637b8c9f01262fe454882bc8903109456b44238966327c15082c50496022425a8231012612045fc8b8908461094b2780e11139108e049800d058a32a444342a18496022404982f5060e12cc25a82310542108c6f386ad10fa2184006884b09020af48b3448181261c84b274423812612cc64f879c854312cc049871d054207a464f93df0f310a8604984b30496022417a8307096a091c118879d17b2253415083a722ce2d5c15e43f388f22a62150c79d0d5a1c74b2782f500020c1c1f98e2922ce458499e8b89084607d4150889c87e70aa41d8829307ba0fcc24094ad017e297c5e343f39b7a43848f28f7523ba263c47687fc879b2e7c1e643f1864a024c18082f507e62c648ec91a70e5e0fc21f9c30105ea472a1f8c0931616126c1e08df5123e252c1f883f3161e20e41d88ba499db33b480e4cf1a03233c48264ceda0620ba48284c7598f62e7c8134c2b8dee1e625fccd83202a0bbc7fa4bc99b3e0bec6c94b61876a10cca8d4b53a3e62fe4914488391063732443d01d0f8e4062441c88305ea0bbc7ff46ef9d0e3abc1748ee68c0730ac3ef917887c33da41778f7a858b103404983e112f21e744a682c50e422d4a162c2c507c2180a162c8871baa0f84049879d0d5a25344bc84b31a1a21f453587210e2a1c7c162814d02aa04ecabf8ca90a3a166437742c58126221c259879d0d5a0f845c982070096302c4bc894d10fa29ac3908d0d1baa32a4162488787c2024c3ce86ad129a21f425d86830cfa07ec63a83bc8cf720e490a43e181261c746f386ad10ea0f8425f8c2d2ade08c40fb8dd508ce3064b278d0d0cf655a460586b9009a0b9c346467b9a1a31cc6c7808908bf117c99e8ea305d239ea22fc00105d23a821f0cde710ea1ab438e80931832117c12584b302a2090c11881f703f62ff4b278d0d16c24f7c305867b009a0e9c19b82ab055203b46dd8e35181657241f093e5090252b45e48d8f1742378a33dcd0d0cf61a34044800105de37bc7238e311be238dc4438043084a2d640dd8d6288bf379c356845f040e1a2434294d701da375438e8093183221d41be84672b9252cc6b682c5858a31cc6c78d8a88bf) (ReplayFast.packedGroup 6 0x17ac1d280f50d0a2f345d6417f812e17bc2f8839d074a05fc04b83a50c5a02142f586d12a6e4b7c28885ef01ea1c9c27d825d0d0618ac994829914e21d4c155875f13aa1a3c13f85af0712100a2d7c5eb00022f3416685ae84ff17ac6f98eb11ca235ac3de825700b600c40408b7d169a282c5b988c90ffe1fe436f827f16851a3e3478e8e8da3025c34bc3a5010a01542f580f504ba0dba347cec30bd60c0c34b82cd1d9d0ede314861f0bae56421b7c6850be219c430f820b1372157c53b802a82ff17ac0428bef01e9025e2be817f06be02142f580f5012e0fac21283031b4e157c3ee8eda812f02141db81750c5605fc1af80550bd603d439384c90be218a4316861f059a15742d7800107121d4c2908a77012e0a5c12883e30e864b44347869706de0f0475a83011b451a5e76183011b491a3e6cb83011ca90dbe01b836f06e22bdc5758ae9098a32345764425810a0d7c02a85eb01ea1c9c12e85ef0be2187c5e683eb1b72157c054802b14ee100e20586d082ff021434185eb0c5218ac31686710c3e05fc994840311622e6414988811d9e3af42f683e30b46397a201c08502fe15f427d85eb1d623a3c7458ea90fd60b342d7800107121ca43a98ea510761c0c3a6936b100505fe2f5808501ea1a0c340862b0ce2187c3bd888102fe3b0c747840301261092201c30d17320aa426a8da482ff1a0c338877b110217ac04280f50c5218ac316861f08064ca42408b9905520a4c26a852107c617540bf830d011105fe6df8da31b6a05fc6cb45a3878232da240c0850ef601542f580f50e4e09742f785f10c3e2f341f58d9f0abe02a4750802b14ee102c3e18eac88071dec201848089a34ca40e6448181261a0c3388881010a1a142408e931d1613442268317000211242138cc489a33ac4315861f109e3a9441d8d128903024c3418671110217ac04280f50d0218ac30f84248807024c34186710ef6220404285eb01ea1a04315861f0806109618e8311089a313c240440389523a4a042c0850af900b60168d86866b07ec70940c7866a3b640638da6866b18ac31683e30806109443984db066a368c2688d9689b73ae472d84d1884e0f0464c44259e160cd46df44039b4a0cd476443838c5618b41f1861f109e3c2c7648eb91cb63c14439817f878220ec65b408587060212062c3eb1b4e02766dc83031b3d0216315861f010a0eac1d8817f109e18a428f80c50b5e00041d2809d04ee025c14b879907d613441c443eb87d61a5c74943eb86020c34754417f818a16bc0008085074a0ec41d58051013a097434185ef0c5218ac31686710c3e0ac428d952b26520a643478a71110205fc2d780010d0a19c457283eb039a089c2e78425126a0b6424a8402884b16bc00086850d06141cb178403885e3a5c5bf83011da90fae342867115ca0a1612587fa82ff1a1433885db039a091c10440c5810a014404e825d0c52187c0628383179a572c0548425027a053c49a82990a3d0316314861f050a02141d283b104ba17bc0628ed91dd23a4c75a84c10e1e1fac0bf82b1115e29c414c8d731dca1d7c72a84db151105fe04283ab018a3b0c1d88ee90c564ca43908051013a097434186810cf218a4338861f0a3e146476f81fb133a053c60c883b0806376c2ce80f8818b021404e86290c3e031428f851903f6053cae58200818b02141d283ab013a097434286830c5218ac316861f05621a3c45782990a3654ac061800108920ba47458ead1ca22e1c6e8842706a630fa042c09d0d0a1a0c314862b0c5a187c0bf83a7075a03142d1851f25be15f445e8375010a0aac0008449179a3a3c74582990eb604243de842707c62d541f58b4e931f0bdc17a8db8917b168c30f86290a3e03141558e928b471a1433885a3117a0c8c10548bd82fe0e9c06285a305523a2c74983ad0e4a027412e86850c5218ac31682b1052e39441f18b8718323ab43a18389143200042138347187d168e062857d05523a4c7548bcd061a02146cf43358076151c2d18a30818b05fc1d3835f066a22f40008375018a2cf42be49639d9a0f0472e46a3819e00aa062c25d133a096419182e905620a5c6fc8ed91dbe3ad46ed8e55007e13040b380a30d46031245ec6850ce2021410544d198321d0a19ac4d1013a0cd40428f5b2a5622f46dc433582fe0eb431692df0c3e18a428d851f09a20d7c04e825d13f6369c1fb857d179a042445780c3066a2cbc59d438b8d0a19c4103417f870605fc1ba808500023ac44c78ee8870718a430f828585560aa428f417f86ea021404e84fb140e27bc6f98e9b071600fc4ae896312ce4d3447988d1050a05fc08a8425012e04f46b583831ba10a160498a0e82ff37cc000804d181637440c0817f000e059c745839f1d1e1ef415882971d4a394439683450509283e6f98e930d0617ac338832311023aa44398d09115a296a503c375140e3bec507842502a6384a507c5eb15ee021404e857d179a0db41b1810918b5281e1ba808513f700044c7c2e90af9021604e825d0d0a17c431486710c3e572c1038085185d1de63a1877889e73c2c4398ed88863369c4398dbe818f0284063409d8d0a19c404e820b013a10c421285d50b92175c12e86850d0619c4026856509e60ac4157829905561d6c5e680a9040e24d42839321131d1f167708e930f8a3b924c7c4b90399))) (q (ReplayFast.packedGroup 6 0x21434086290aca05540618c192c89034e13f80d30d0a19c4103802d063e05441bf427f81a60dd212dc0d3005a0aa418f872104ba1a1434185ef0c5218ac338820704160134155829304fe1d0c1c486fd08920e9c12d427f8d0a1a0c7328c19088e0344012893484b719c40698685041600b4149804d040e0544154825d0d0218a49ef8767004a24d42ce89b90bd602144db85df16063c0c6fe85f71e29034e01680510762034c0fd8071855218ac30f8293063e1c84042825d0cf218a4316825b04fe30643ce828514f2252403842858c5238d460592d30bbe2c0c70d427f863e1a146e0837e84b718ac30f82a70556213c341867102121f6c111c87d0ff5034e016831f07621a0c338817f01a61d9c43e8c8482ff1a14338820881a7097401682a900a20a4c01d80c7016e0094315802d063e0a4c15586290c3e18b433c825d0552014401d80c7016e252400082a7074a0f8c1d8884f02ea021434085eb0ce2034c3ce94510b3e05fc1bf8223021e52b464b8ccb08e611d4a788f930a063902111c6710c3905fe314862b0c5a187c76a82f51b55034e34183b10ce221f205bc6850d0202da063c29305560c7c314862b07122ec43a1403b874a0ec434286830ce2112443e8940805b00b41d2803a816f02dc49a403b8d0a19c410585eb010a26dc01683a71df61a0c338888100760a9c12e862b0c3e0134155831d109e0bdc00082930152073421982a9126a04ecae588f5050a0dfa01dc02d0bd602144db83a5074e192a016c02d1d7a19c40bf86851dc200ec000820b0526397c11182a71d9e0f04188825b0bd602144db8f0709820ec413f870f0fd6031c21089cf12864cec48f89ab01a61d7c5d48de4844717bc397872d1e3e3c5c38d840a81a7397c02e8286818f1fac1e08bb118023c7c6f2872f06a60174144875f21a900ee7708ebd054e3b3c2f58085136e3c1c34086710aee1a1434182c701a6109c224809309521eba016c29305520edc34086710bd602144db817f0aee1a1434183350622000422483b1110200b46d78da71b4610c42138ccc805b1a0c342831108920004315862d054e0f8c34086710bd602144db8577110200b401d8ed909b63b2201dc62b0c5a0f8c01d854707d6292c655402d8d061a1418884490bd602144db82a7000219c444080c7005a13cc33886850a060aac111433585520edc315862d054e0f8c34086710bd602144db817f0aee1a14341833506de0e0c1d883c111020fdc1868ed91ae6151c6528cab0a062e6411143f78bd602144db8daf086232ac2658ca687d7028499388d311b64cfc46287610e16109c4398ec0876f05fc1ba43839b4a0c34761436f9d6a0c346d143359caa0c346cb417f84ba1a143418671009a05fc14182a90892111414980a921a624d2141c31d05560134153808504ba1a1434185f10c5218b433883b11102112422282930152399401582a900e204ec012818d06de387c315861f109e17ac04289b705060cd41c1436f8c5618b41f186830ce2220434282231afe3aec4b18af116990cd619a87bf1e4e20ec76843358c5618b41f183351ae235bc6b3802d0b450cd628187811a490a0e76f87bf1dc905fe18e81cd000205fc1d881d505ee0cd20eac62b0c3e0a9c155884f0d0619c444081cd00023af42f68ee11e46109c4378ce082ff073400082ab054e17ac04289b7055207541418f071d9e37fc75e8f171b02140c0dd817f084e2d42141c31d05ee05fa0e6c31d009a097414980a918020aa449a417f85560a9c2f58085136e18ac3168ec31db23ad476f82a90526127c6b983f707c6395428183c1169503e6260803f0546271c4ae4085810a0a9c04280f902fe0ab415784d5050602720bfc17f010903e61d58084812f18a43158778810b02142f580f501f2025c15583b72ba1034e4c78ee105f2369a04bc3eb010a01542f580f504ba1a042f8867106de034c2d780970586144c0458575015200aa04bc08501f2025c43585eb01ea1d6c0e640d386de0fac04285eb01ea097406982c31d661132069c6810be219c4289808b01a615d21b7c57d0507021404b886b128216ba07cc09710d6021404980f9050616bc4a08085012603e414185af00aa17ac07a825d0be2187c04e855f015200ac2408a768507021402a85eb01ea0974155836e81f3021404980970bd603d4314861f07620e9407c88b117320aa426a92cd011221bc13fcdbf061a3c8a07cc62b01260ec4994808507d6025c02a85eb01ea097434285f10ce21a3c2d7827f076e0b0c045802b04a202a496882090c3a092c044886f050603e46f6427f812e09fc3c084251d510fae04b85eb010a03d4314861f05260a6414b84d50a4215742018093013a0fac1d884311b7113460c681d488070a6414b84d50d0a19c410585eb010a03d414c86290c3e0a5c29085d5012e21ac31583b109a1025e2f5808501ea1a1404b840309020ec45d64481810a1c9c2f7827f055616bc20587c50d2e1204754469786061092201c097010a01542f580f504ba0ec41b74097812e0abc0428055012e17ac07a825d07560dba0bfc0850bd603d434283ab1759025e04b817f0d2d02761f5809d1eb5073696681cc82ff025c2f580850d0a19c41d2817f059a082a13fc6290bd6187c04288b10b5e1d4c1c4417f812e05fc1c68085089a2d1404282ab012e) (q (ReplayFast.packedGroup 6 0x5c48908b651786066cad481c10732160a033c067106a4ee437881c318923acc32285fb259a2eb443d8607095d070e0338835277222b444986f107b2070c1c1824921f22f2c68784a6838704544498835115a4ee40338a7d0de21a7c0e18bc303c6089c1198c791882033c6118a950bbd070e41a889307b222b424f8d0b277205c45b285bf00ce1bc434f819b0386568c2c3807b099614342d241c3906a0f642df81151a161a542f3817116ca29f434f8d030a4e16b467986590d8e13143c5879115261bb454581c307da328c3a9869a8387342c2f3883507b21a542df8d030a4e13142d68cf30c9e29f40e1807307de4fe4166848c898b347c43f8cc710aa1fd224fc83527724784378448d8a4e193ca7588fd0416331c3fb81db146e335430c88408387340c0cd81c311ee0d34b304067906a4ee4378869f115a224c24687f7093e019c1ec8783044e2f0c2538aff017e16fc2a78d032b46161c2fc91e11a15129e41a93b9115a224c1248e391272521410185871a06342c0ba85a080cf127c41a88ad27724b342c3889302e2089c7e28b6517862bfc033850b1a05127e246883527721bc434f88ad1126127c966858702e2129c7e280d116ca347c57f839700ce01ec66383711a0610245e182b904660814255c3b107ed127e3fb8893106a0f643c180b9277222b424f8383049238e4a4294190b0e342c2cf85f8893f224c41a83d90f0602e49dc86f10d3e22b424f82331786153c68195a30b0e23345418d0a893f20d49dc88ad11264b946118d0b1506161a246c83527721bc4456889326b621ec515886110c61234215849f2c9e0f6447c94990e42342c8bc831f19822bfc25581fb077a0eec1fe839c8957224c4568835277205c45b286f118462e142c3817500f639b218fc249063d127e24686f1094e21ea246c835277222b444986f109564b342c38171044e23f47e28b65178605d457f848d093d12ae41a93b926b6218443d964f29321c8441a93b926b6218c34f8beb0051129e44988ad106a4ee40b88b650aca4b347e28c790b0e2bfc5e185ad093f019c6814481953e383c3c244758e221c4c95442bd857a360a239d1fd1eea140c900444d9dea3bf43df8ef8888b0974130832685f72b6c558830305f646820c5c0d10721060e0c18ccf0316080a218c6a129d510960268c0a882718d47f4440390c630521fbd0b11ac20c241778f7c87e320b432d885087d7563c60e43498692345a1dbcb7704150e8656583a1061a0c247fa43a1a236461a1cbc6ad072b347c58b438b83d62aaa1c4c0a707410e0e0638afe86df0dbc1c182f9061a478a1c1d01105ee372a1b7d1eb20820bd492d43358a0626bc4d9895f119e2ebc05f876e86674a242c8927e863f0554a0c428988260a2417b867b15710c1e7e48fcb05d23f1a144c28724e220dc9364287907e20e49584285849612ea141c2b7105d09fe4f487e10c35096e5458742847b066c11e9624848b0e5c6288301060e38aa120d123095644ea111ceb30aed07562e88bfa839b1a845e241ab818e2b0a0bfc0610055031e04b8af9012e031c32e889b13da04b640a84150041031e04b889b11262bea04bc0970822031a069c81512f22a42063c0c7012e034c3a88dcf102a1cda069c0971806031e04b8a1d0d9d025e23588931636131404b824b0d6e024c657861f05ca031c2b2878918123cac5ff8b9307620cba063c24b0d5a024c43d8be71812081c5d980b787622e4204bca35160e13142cf967715ee092c0498109161a21ec5f387830fee302405c85f880a308b41208243005a09742f58af709a207241ba899d012e01446fb8df31b86129c0638bba812f09140444051812e09042f58af709a207241ba825d133a08b41228243037200b404289b700a23a6c7478eb11ba200fc0c088ed14ea17ac04289b7005a3a6c01f84c114e62eecade83a702ce3a2a028c25d048217ac57b84d103920dd44ce80b900e608b41228243010a02dc02884a719d62eec68285c311560e9c68389571a121a4c35789a111d204b4063c0ef18b502de2f58af7005a1a146eb80b7175a15941818ece816f18ac30f86290c5a37642f595cb00020ccc2558c5a812f17ac121802d0d0619c43fb80971d1e3b0c43e84ab10de342204bc5eb0fee0914121862b01124d9c25488391a0d01462f58245048618ac2538d0511564d9c683402d805a187c65782a70d0a1a0c315867100a2082c1d8884d04450146016862b0d06014425982470c3e32bc15386850d0219e41558851012e111c1498e652b960e543fd4097854e00b430f8caf0c560aac42881cd000201c6373809280a31a143388d6d040e08241d883a500e200b404983b10c3e32bc044828303aa073417b800080771a143388d7c805b00b401d815106fe0c7201dc02d063a00ec1c583b1074a0a0c0ea81cd014d00b6342867104160aa402882ab0bd602144db802d00761a043388577096e031c12e817f02b602dc52b837f062201d41498096816f097414980b706fe0c42063c1ab1b5e36e429e8db2807719c430f80d304b600ec0fd82850d9100ee315862d063e096c14980510552097433c86290c3e00ec06380b712920dfa12dc0d3063e0dd4386837e81a74ee4153862b0c3e0fc2016c2a7005a0c7c315861f04b609fc15581cd0002034c08487db10a21b9a142c31f0e42) (ReplayFast.packedGroup 6 0x1be37b807903ca2a1c309813d029e0d543c481090ece0eac24e806f0a6217c42ee865b00cd12763c486ad1aca17c427b849c8be31d9c3c486ad0a62127636585dc8757176c59b40798f1204243568079019a4cf203cc6130dee186403c813d029e05543568355040e1e24084878b0ece1db431586290be20b9c2988a87074a0eac11c8c4720e21274217834d1df918663568355040e012c3b4876b0c16184c3c4878b0ece302c3658c7286ab184c3c481090f161db4356815303ee0d5499e861902820b9a30cc6290ece030c0428ce68c271dac3b486170c2516a60fc81fb0b51185e35686cd03ee33d2309c7890ed204243568fc110f903fe68c80ff037d17ee0fd8c388bf32cfc84e45a1864e02a417f833d0b4117b6219896121a9177e16d90d5004625822e1c24b181116b65028309061a364a2d5cb670a56043a2d2c6770d0a07a43c345a384c2165467484f704a116860ec81ff07fd102e8e0830d200d0d7681c9255061a498a04ec2ab0656027437990d4813b0aac195871b08161d6c1ae82b1013a21ec19589b71016168425f8c010496091c11180090d9d16863508890813b25c4195809d0f0d16467d585471f6905fe02180a502fd15ce4be96428adf1894a2e454d8abe013c5eb45498e3a136a29ecd3117b9102603d84088a1b04242b2869d0d99142634f839489e72a6c49244eb8d3e2b1226dc76d0f2913563e387d3179d134e5708d45061a0bdc80b44d185565a6a262d6671ecd12be63b85ab18d108163e987c1040912b6b298a7e8957159406d941904962b72253c1b71f464a4c2819296836f06dc7d08505252906de2808996834f204c6b4412f867a0bfc62a41138226069c461830d025d044e0db8112894b203440d86fc893f474c17b9228882f0c0c17b90dc881f105c207448d85d23df2211d0e505d243aa20fc41f13fa0c0c17b87d523a5107e20f87dd15e5107e94187d72451103eb0a840f249d105eb0a830305d2485a207c2f723b50c1e183909105ea42721fcc61319e10fbe1f783f906020bd488443f9ad22447a1f7d3ed1fc90fa6418828a87b30f648a0912506023faa1ecc3d9061a2c7a1ecd11f060a3f9a0c5ca290316064a1e6c6ab0add0ede3bb8b4505b62ec46008275003626e4639934901ea026c405800915ed0e6657b842314aa2f4219cc06b29650cd607a93e1136d0c7e0008efb05d227ba17cc8ab192d0b9663d83cd18e909062cf85731b1d06f638281bc844719cc3558c72840b41a417c9212839f1aac11141c38152204c60a8e8083831e7c3bb8e80837b140c39683350e9906e605780a507f1068e1d48c1c82ef198c0bb4179882e50f415883bc82ef107c54d402991061f1c01440d98ed221a2033d3b900ce03640b8874081b34ee403381b901b205dc2078d1519ee4b347e28587018e01ec0bc8bbf039e142c5f48cfe82f33f1496686a10d6e0ae4113823318f244841028eb301a2159430f82e5162e12ac43d417781b206e49dc8067113627cc542869f259a3f146938d4900f60dcc0bb8bdb044e08cc1028eb306fe3d420bbc06727723f146a4889b259a349c4f9854d0a162fa46ad40d9a772019c29b80d9113627cc55a869f034635242df837302ee349c32c95a32242356c5ed85270a9e03c40cd81791aa21a540de8ce303c210242c18cd50c2e01cc3e0897310aa152443f935b0992203c1f741bd9aa2190c32c912117b6066c34f8bf32b462ad40f48d1f2716310440795e7037a1294256807307dd06f634f878b0d6e218c3fb81e9133e05d4105833906420c6c74783a3188d05e603393b923c227ca0bbc067277227cc44d817723c235420bbc0672772068c6a4807b09f60dcc2df89f30d3e14dc2f984cb2aee05dc91384a9094206f4284922124660ff40ba88e5076e02e438041779136068c6a4837300f614dc4f984fb0be655dc0e0823317b6066c26585bf15662adc0bb8f97095244440778c8e82ef132c03d864d0b7e14dc15b82b3053a0aa40bb84a509520fa4256927d231246dc07587d30f8e575c93f8ca9250105de0cd84cb00f60dcc2df81bd24ca44448c0817702f21d24ade93708383132c8918cd1227612a4159912e8347226c29b82491c7224e4a428c9b1a4e356c6a88609099605d4120831f040503669dc86a100ce34540dc80d9018e068c5df823325ca308c6838587040a321a06cd3b90d42019c68a840f0a6e092471c8939290a506464d858719fe341c3d480d91a1e13aa0d1d3b90d42019c68a840f0b7e068c67f95a30b0e0e6433381c30ef60f6468384cb03821fdc9ad938b1986451c481890512ea36dc5b481750172563a0e0c07b0336070431f84d3130a05d408895c3228e330a0e1d3b90d42019c2078d15034633fcad1858710f6347c3fb8cc3228e240c96c863f03850e669dc86a100ce103c68a81a319fe568c2c385bf0d660e642468d1f10fe330c42a91471206261c1ec8d06891b019c9dc840f1a2a16fc35081a319fe568c2c383990d661dec1ec8d070bce132c34a854912e604444c5888527b50f669dc91e1081d0e6635081db03c2330c68f938b0ef61fdc0e0820b02ea26fc0e1d1e11a0d070629b80b9119a2a0c68341a38336068c4c1890b15a6317a033c8350de2224c45693b90d3e019c3f087c70fbe20fc3a5883d19e61964ad192cd1c42340c1ec8aff0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x22201cc3410a225832003c089000a4a3c7708ee30d42001c916803d21720464827914103ee4b8401c86c5023a3e7402181710a620324ad1809b10221ce43da40c9800a1ee4947403d807a01761199140807b00e4002928f0a624eb201cc007245a4a1409381210252413c85c8f9d228202241198a14800f186401c8f9d056e001c9444039800a4a3c02e90b90192413c09296732509001e02e90b9000a4a3cb39805d2172018401e91bd000a4a3c09f80c9209e4a148a0802524ee0aa48c7832d007222d4aaf890d08424d349af82b324b60f0c72c816f000e49fc1c2804924a20e4c128405d827e0324827803d237a017408b8f9d0552413c8c7832d00720adc159928924b6075c486934d1cb2501493b83bf078249442198490819314c48a080c91f3a06ac1bf803d237a496c02d8005251e39948fb831d231e0694944811f2172009493b834307860a04527891a823f2c0408f927f0bfa4a120d5c2b501923e7429882a7231e4504002928f1cca47dc01e91bd25120dfc0d2ca67121a4d3436b931515a242e2064c03d237a14c41bf80c9250a0adc8ab416f8b7e27aa064c31d000a4a3c73291f70a62032485c86d3231d0326030858d29b500f6002928f053a3e740b7803d0526032485c8117209e4504002928f053a3e742988293019242e402c918f053e4a245338915119e0a6c92d8eb301ba07ec87989c909f6140c45b927e81931cf452e8e4d065900f60b7829d1f3a14c49428125023e413c85c914106722d0414d925b0a623acc0fd93ff046608dc8794005807a4a14064803d250a001415592be82ff06ec03e403d807a17c2086cb410f4e0caa01ed141000a00f40bf8310807b00148fb82a705520aac149925b1f3a4a248de8eb700b60d1c74189211246233c4ac803d021a49fc38285030e9a272458290f307624a42086c00500aa1c9c24e89c921e60ec49719290807b00148fb82a91f3a0a4c8de83471d06246c4d882ab054e45043b185370666157c82780a105a600f40129001217100f68fb83471d06247c4a5925b000a49dc79083c3074e0e9494890f3160a06ec1fa402f82e20222002c10d237a00143c28327005e14c47708ee3007a2854a598f9d15be069201ec10d237a4504017800503721e141938445007a3b84771821d03fe076475981a50a2e3e7403081aa821b4504017800503721e141938445007a14c47708ee300d60ce4086821d0b1206ae740879f1c5e10fc19d41a5800a1e14916803d231e2a2498e862a800b4504002817f8a6222741bf4005800a413c8c7817f25120a7c15a91bd0a46496c01781ef231d05fe3d1890e800b186c7ce803d231e1e8c0b7862b062624348fb8005237a0a7c316416f8c3204fe298837e81fb157c0278c0a807b06ac7ce803d05664a14064c7d1245900f601781ab1f3a496c030918f0a623b8477180c921e600f40b780af274603f4b2081d704da4a4437f871324fe1454a9b8049104618142ff8251034a0adc39a81d30f0a07dc12f40fd83563e7401782a5237a463c486934d01fa04fa0b7c1ab1f3a1e8c1f3928c8193496c0d58f9d067e4a240bf890d07ce06ac7ce8045005e01843d182a504a246f40b2816f24a20f0415b922d0192246c13493350da905fe19f928903563e749a682a5237a011492d802f02fe0ea4928827b056e48b21f3c2b7064d05fe030897915b205fa19fc7c9250909a6022918f0a6209a413680390082413c93f80a51c6a1aac0fc818d0ab22e74a2c813682ff09440bf832c83af22e48c741aba31e00cc19f922d03564e8c14f81d7237a496c45c918f005e24349a681ef81fa268a0ebc33f056a48b20d5c33f245a4a1401787a30a623b8477193a30c8a02bc600877716ce07bc1bb85f3209e049432180730a620f9c0eb81ab037645040fe90f283af075c04445f3a50a0cfc91693a30c8a3b8c0178ee118021e8c29880af0eee2d9c0f7837717521b8c14f91bd00b6463c019893724fe1c4c28082b524b617cc55d4645a31e0a7c8de803323ee0cb403e85f30c870ad492d407d868e3a0c49088cf00b602042e2807c805f00bc2f845f3837639ba2f8c7cf24590cfe3e89284805f00bc85c85f31f3a0cfc18991f704de24a448e829d0be10cfe3d185f31f3a0cfc15b928c8c5b243c944433f8be63e7401790b9231e14c415b9289053a1c1c8de862d08ce251c19f462da17246f4017918f0abe0cfe93f8041067d17ce03985f28c57299c94485fd04d649fa2f9c02f1f3a42e4315811f250a463c01985f3053e17f48de8be124fd17ce8c790b9005e3e74315811f228207ec87992850066016494487070c5a0a6c92d81bb04da2af448984fb0a0623cc93f86f50be6515a316d18f25121c1c7ce80331d2242e2315c02f2172463c298808902e206ac019914103f643cc0dd925b056a0a6c94491bd0e0e0cfa30cc08904964502017d0b90a62413c3c286190c563e7408b802f0112170c50e8be708d500be298837f053e46f46c6802f123518ae3c2861b856e18663e392888bf713ec303453f8a0214fca94944481f701741a980fa8be336348de4531a282138e1248088893b13ec28184e324fd0d561d88355064a1db44bb83b106aa0c9475f8877075709140a54355876237542fd414f819a2e8a09ed17505d232ea03cc78b0f1201bc084837f0eda0d543c587890402) (q (ReplayFast.packedGroup 6 0x35dc10183b109a1000e04980b7000e06342088195077a000c0b58092832b024c05b8007031a10440ca83b3000605ae259823103f605aa001c093176212ec6bb8da10112000c2328c1f089e2f3c3d58d58832b02dc1d48195035235dc10141a981263edc2598c2902d705ac1d041958bbe024a05bc093036a2e440da8093000e02dc0c6819503520aa4044939f114236c41d883a5171d06d60498007016e06340ca84b3046206d40e884d0813b0e9404e41d18126065405b84b3046206d41d38b890556119458487d31e4106d665c816b81121194227816a816f0654003809310f6373c04d8cdb1aae34d43c180b7096608c47908bd3074e11f465c40b797ce21ec04980b71af506a60038093082212d40c6887b17ce309a0cac40d185a12fc25c82430462035c22e81950931035e19584bf03fe30b4193844510f6035c43f872514d5065604480930ff61fc436788a108ca20b42278bfb17aa2114690418d9aaa26d43c08004800f20d4049800706f6063419688931502009c43d8be70d5a1844407950110fe30dc6a68d3910c21e0c90584cb1a4606a48be819483532aa453889fe831b024c64987fa800f20d4049840d04ea09dc0c68c0517620b6c6148c01016606a40da80ed005a0df41558089000e1e1c50f85b504460c34120828724d106d6049818d180a30a416d80b3035230045d8827f14820a6408941a9a6f61ab4aae418d881a06340d4883501261b740448893048607ec071883f13fa0ac461b8c8b04e60d9486e81bb1ee106a6206883501260aac04481a9036a1f4c37391ea836b49b417b91e883530aa49cf809301120aac149840d107e0a241d883a703522f9ca6b8d7b171212cc58441a9812622846d883ed09660f740c5418d81260cac1b782ab011220fc68d40e381c60bdc1749222831732cc2278c94830f1e1417f81c2800f204c60290d50b4a001a0b5cd5908fa2f52090ccb316f20fb46aa40e3a3960c0c8f5408f8212009c047938b03d2366a06bc093064e0cac6e782750dba12e443d83a701c61ac471a823101ae1264146883107c618dc4b492d30ea6178c68c8b1b0dce21b41b191d281c7373c047c0930dce023a06bc3270dba12e4398873d058601cc04987390e76373c43d881f074e11745f382750d5a090c11884990516183c0718abf2bce14642cf80d6823f429c17b909081af2c6c436827315320d8c4eb408f81361034599808e818711740b580d681831aa453580c3101e21f2047c027081a026c00095090dba030413a82770126126c12e80d3048608c424c808f01860a3441880e3023e2e4c4bf812101a22cac5d280e71636253c4368a9906c608440f091cb2c0220e43d58d5682431aa413a80d30c22097413b808f01860a34418811f10fa19f4375943900562a9427c83a507aa23f433285650319047e12e83b1074e2fda071c02704ba0cac43d80d1074e2a92061ca6b14264ef2045c20b13761a240458c1a81833ec404dc02704ba0d7c1be82ab1806026c25980c30182480458d894f10da05ac54c81e101de1f1cb0040c198060974060886c8187300c03840c1929e05ac1f9409b804e0aac601829306fa0aa41af8275081a024c12e82650d5212ec22e809b09320ebc619861d07620e9405c80d110f62a8c3bd80e70dce0c3c496892f06ae32d44b5409b84ea0974354808f018226e41018b85040e026c4ed83a717ce030c11083e30e72284a060c08f04ea09dc12e83b1074a062c1f48878813709744dc8b8514de0e9c11c86351549009e0d4800b01c61aa401380d101be047c11b8121046207ec0fb83bd271e0ecc40a80c1064e13a447f84b3147e026c65c943901af0be448440c1823e009c09081fb07660ef40fb80df01a206a400580e30f12156c43a92e701820b9c06b84b30135048611b811f004e037c06881a900161aa430881210f121e3c2b280d3030e1a145c981f903ca203c9c7898d14de2a4c0e889db106213e431d8665031b29c40459428830f047c0d48121097e009c06d80e30ab615943c7878901ae08dc06f80d100161aa40e98d7b030e034c25d885f10ea25e41da81b5031a2a4c22a8911051e56045b387e30581074e0e992e6846f009c0d480e3049614345c8411f881a06a2013c1a9064a0cb406b8027023e12d49dd8b9281af4e2c43181e901ad08762979592835306a40f7c41501a5075e941920d05de467a0d4c1a91f8a4ee20e9c2a1000106a60d493b8831b0ff4a1c89f10c223d344bc83bd076a2a4c01589db031a0f5c4b784f90cca2e2a0d4c0e303520dfc19241a983a606a407186a90aca156c366861703f6218c43a83bd03ae0ad41fe8493085e12ac8ba41d783521594071837f0c05074e0d48901044d06e642f887512f506ae15c82270aca156c2d441a981c60c9c6e793b91f8a0dfa0d2c1a524160bbc8ce41a586120bdc8b4416f8aca156c30b413f864a159419341278002291417a82c482432e44071411f872212d401340d78632311c24384b3075230ca064c0db1f8a082c4dd8b7b01ae1374332409b8fde0e7440e83a313e1017601687211b52136a01eccbf2359001e1e8950c800b001430c8066800b02240038531143a0e0c01e800524ee11bc566846d15cd001601e8089143a1254002928f1dc23b8c04486a103d24b8401e8a1d0cb61ee43da84971a660f3c0d4403d80ba) (ReplayFast.packedGroup 6 0xf7c1b180ef2bde241c498835707824084186921c820f20a408341958212065420684bf04ea01c400184890126026c19587f10ff61b3c0ce8297134a044c39f82672bfa43320cec32b0eee0674283810d09ce2e0c16194910b4506760048c730bca2b54133419581260cac06280710d6e0732076c68d10ea312a06bc55310260caa038c0d72cea03b403b809b081a12e4038818d8762023a0c3c359135903b604980d7032a061c026967501da2f5c68f8441081a063425c41959baa0c6464f88671909061e15582af097103b6b3a80d704ba024c07684410632327c3f98867030d03b612e80a90a6a07a435582df04fe1b8c37586f3005a03b4454418d8ff60e9c2684187874e32043fd41698f820c3483441218fa61f1c7df92ab20da06f48e240d989a61f643ef8d8481af59d400140d38d3a392c2e5852b0ca25142061d0bb0f8e42da05bd0c30f8e42fa04dc0030136042435481eb25f1026e1c5800280ef000c1d3807710f64be4354810880ef000c1c9838d073e030c0698089016e026c1d383a507021084049849b03d257e4b2c820b2a82080c12384570c7a1aac4aa895101ea272c03b80d701b24104822903b0e1217dc40388ab1a95036618680d924ce12da06cc30d017e499c57b40d7a1da0c347ec407780ee0482069c093097217b41954077848e024c1af88df19ae22ac69d8aaf155a2c845be94310b7a035c03b81bb133256f40ee81688187000c0618109073e0e941c68393012612e42f68435086e13342c58ca126c22dea061c3a50186000c4a080ed030e036205bc3a7073e000c1c68393016e03b4069818d128207a406c418d811221bc43880d300060e4c1c6839f074e02dc04d927125420a4c8e383c307bd061e0f4800281b31c84a72802d1896024a069c00307260e341cf83a7016e0e94061c4b3040502de04984b90bda06745d2409b81260e9c1cf884b056202241d293c102f2000c1c6839309a212e42f68b0f1629023e26887fa80e3080c25983ea8017165c68c400788561e6c61040038126000c08486ab000e1c84005835f055203b4016939f011201c41be808f189627340ed81e3013602dc44c8bb6816f01c400380030e42002c1be82a901124e7c049802d01da04243558c4b03c6076c206808f139a0d7c04d80b71492295425d845d0336171c44c82130ff618346a940b781260224038844f08c9026e450809b089e2b1a04dccdd17aa322423c82c901de0864b008d210f5a57b46a1408f80e20224049808f1002024c0448071114a023e57a844f1639002e0058071881a034c0018071011d022e64289410ed21dac2c584cd0d19002ea848003000e1b7425882470486022412e81090d56024c13a800b139a32144a087fb162a1da43b5858b099a183434681f514522c3c04580610695002e00180070dba07dc08485650856022439086ab01262734642845f0fca1f343778dde800f024c00380710136002c2588c388017000c005800700e20c9405b80930212156c2b582e7027e009c25e81fb0bea3a0465883ba816f024c084832505ce009c355871d187207dc625409b80e2001c0498325000604242ad856b05ce04fc013800b097e07ec2fa83b91d0101c604989a90005001e00180931352000c084809b06fa001c25987fb0462090c04480030126212423287f1016e030c01b844f05922e346ac40078006024c63280890016042435587fb10921e5401b84650fe203643b5844f05920004625821d03c60cbc88c8565270a2372001c071048e090c00380b7000501c62068187031a0aac038800701260654154939e832b1fec58a82a910960ec46d8418d80e2350204ec09d000a437c17690e68317478c176921e830f10340038003185a12fc12180b682d705ac2468f8a82d70bdc1818f70813b105c211407180e230a40494071881a01c41be809c81af500405f895a813b577c0038003013a02dc25d40c3889e030c5ca847d1921030e23d8479176d02de11880890126126c52684650d9e1fc44d68649089e310c1088ac0813b01c4003809309661fec23287f10592116c0b58b3080e3577c0038003012630b425f823106560b6c00d8c011762204c0388c730b3e1e1413b82750656204c22286ab0aee26ec26481750762065c72084e507321444289932926920b0c415829080e301c438b8c0e80e301c404e8a5120950276186896480e30224921830120c900e63fe8f251391001e01c8007081a035a01cc6ad1b9e000c049887b17ce21fc40e80390136027405b94d71af62e9c25984b517fa29ac0c383a7084a357c061807110da28f45b58b1a830f12cc01c8093197221b45068479147902de049809d10f60ec48a4409d90f60f6c66c40399926024a001c093016e324c00140078d5a024c43d8be71766557462e4003800e024c0c68411000612fc00180b7012600e40058186807300e40498007031a104400184b90462126201cc039048e090c0018093000e063430680b7076e0e942764039848e000c0498007031a183405b80391826572c0fb81ff009a1dcc3ba8c0113ca09fc3ad85e3112d00e61d882470126204c6008bb104fe0ac43678009044631cc1058fef007212b2001c093000e063420880b701da000c0168293011205ac2598231038602741d383dd03162424205835d0782494c1869034813b212c04e8b9882d7))) (q (ReplayFast.packedGroup 6 0x43208fc8a701e5046e089838d080210ec35f81f11275044e16a8f90821b2054010c9790041042644d80f2807718a43408e1b1de200ec75040f381e60022083c0f115a61ec4a1a40f3800615ec0018cf3020e03cc4138405193903ce00180f31772042465e817116b633cc8a3885908fa242c4f388890f56315a084d139020f000c2c340f3a792019a071c44f0009019e001806681bb037435140e18f0a304c19340d983d22862069c57d0d21026e04d8b908183439c77b81671ff9029e193832b1f020164073807f166a07ec8738ef71392402a04dc6e91855002600193b903de002204bc5dd028e1672049ca6b10f901de001848e807700942cb40298cea1a2c1044009871e000e5298002800f53a40034003881a00a400480030076347c3fd4009849600a40048d4108721adc01480090d3a01dc14286b7012612cc5e2861f0d9501de04984b905fe2f12014c0090126025c03b809b005215244d483b5087a170a014c10901262fc49668009014e1d9c0148a1d2b41029e5f88c310f6a00a204dc10900ee025c0048789164a009a03bc0970006026c72480768137000c04b810901261aac0f4820b00ee218c9c583550966068a04bc097021200246ea802700ed025e125850c80ef1fec01dc0d30076024c03b8bf100061a940708a2309b6042404b81e9063212cc1c8409780ee00ec084809301a6025c2968bf100061a940708a2309b615b40f48319143227d430584b3109a0ea4a5c403b801200ec19387850152024c19e82ff038212fa01dc09301821ddc13080d90112034c00180092cb207a4355803b177a16b4105857706ee31545f1855105b221940538a6925a2181a01dc0d90d56000c0f49659012603043bb82610136167c044835f01a6002405c88d71cca1b8c3ba85d10c162fec14188510bc61d149db89e50076039c58a87f101c621c46c08ecf0376387c0fd8dfe81c71b3c58a82bb02622384472811112da061c6908d5917aa01ec30a8ad28183026c06c80d300060024049832d09d2158cb2c81e901a203044e895cf142a043c16093b70eae1d44511409b8126002406980d901c6000c04d84e9065a59640f486ab01a203044e895cf142a043c2d582c1276e10640e3862e8137000c367809304c21ddc39f81e90d561c5c3db88d7168e1b8c0ea809a81c70224004809314721bec73280a901a6000cb2c87b7023603ca06cc0090126038c3758a9b15aa57f406c81bf11ae28e2071c0d30006002404980e308ce5964a5980c10eee099c6c793eb18e60224079c0f3014f029c36740f3a1060c2486540c18012024c2dd86cf01821fc2071c00901260cb413380e30eb6135463540d3800600240698d1e81c706fc2f286fa81b3197cafe81bf0df5034e04981090f12009c354826125f213cc30f86210295026e2e385b30b8a347204bc0e10f2901de00184b9097e002404981e900ee10cc1d983b503f60d543c24077897212fc004809305ce0c9c192880502124b9c0fd8437076501c642588511056290a004c0770dba00240fb809b00e212c4004809301a6324c0fd824303fe0024049807114061b8c04b800308761ddc30595cb00ee013412e87fb0d9e1fc458a96810ba20d8c5fd885109ca0ac41e685e319de4eda069c09b00e212c404b8003091201dc004804d0126022407180d308920e9c43d840f10de20e41d2809d01b2212c9e082b102f205ac0dd8b1481b3022479a857f0ae635541b180ef023e0d6460540d380e212c4049809b00ee025c04480e300061224004825d10ce2194431827714461fec36787f102ee32041b18b15076202740dd816b13b2047c060c0ef135a209204dc0c1012e000c0048dd5021215b40fb809b0ff5030600481f7021215b4038855b0e4212c404b800304ba174406083a7086e26f2060c097000609743908009021215b40fb8dd50136024c5f88a18814f08fc079888f1741026e62383a725f1025e03b8a1a811f047c84e407780e20aac15484b3011e0024286807725ca0cd450e8a35005a024c35b86a1178a024c0a18d5d014e5a64083408f800601c425980090126025c9c58071012600242598003011e025e0f4804d074e0ec410386ab17ae30f2004c071001212cc04b809b031a080a04bc071001212cc153829305520aac01680930d6e4b9413a833500ee025c34e8a2f259a277c0698bc50f7203045f6848b08d6041c03d80d914223e7a083c759113e224c69440d981b21f1c46e886f1f7903667bf82f51e71025e038800909664b9419a82a705260aa415580930212025c06c81210f8e1f4c41f926e81b31ccc0b4915481830dbc1028d85107e048204bc10900120aac04980970e7e036204bc00900e212cc0168caf02121adc04986c1178a0e2203bc27700e212cc15382930556097434f8919283a2fcc312862700ee0424275887b17ce23fc12d83a714ae183c112849880ef03042e587b91899002650d80090006026c0ca809303d21aac0454009881a12fc03880030912065400480971dd9002604980710656031420684bf013606543f88009053242a40898507015e1ae462a4009812601c422e80770136000c2438489081a12fc60b819d0fe2041c195884b05860ec42bc810d0012088ca754107865609d413b840d04ba024c1588297134a044c5d587730036041a0cecf3501120cac163857f0ae6) (q (ReplayFast.packedGroup 6 0x1f6001806d018e24fc052810d028e07fc03e82ff067a0764193407d800601b4063810d028e07dc0ff81fb020613ec0028445010a03340878097013a04a401891cd02a60abc14c921f019246b402d807d0072272491783a711964b84918895f14e20afc0bc89a7244d054e066810f083e00120a3cf550252447a087c10300da000c063893f084a1aac04280a503b10436001806d018e24fc05280051dba48a476d913d05da0432081c06d020603ca086c1c123e5040e06380ed86e21714914406d80da3d3c04440c9800a025c04e81bb031502b671c8088812f3e041768f7280db0224001815300ab2fd40334021a3e214048f940038112000c010832b005f09246ca4003805e0c94001806d08ee01b4079802f00aa0fe446c82eb0a060de2036c00300d2008202ac00300420154034c5db01110156001802f004201540a383ee80ab000c0ae80550d8a022202ac021005e000c192872100aa0d440764055804200bc02a827702ba0c941178721098e01a431c8843090621f2034c15d000600bc192829900aa1c842668021055e1d44034806d2c9e1dac08680970c6e0bf40f883e5031901b600180ad004101a63b387b30b9a306202ac003004202b43ce4003805e0c9401081610006065410d810f136e01543068cc880ab155c5a9878900aa0c944db81910ace131c9d986550c02032202ac325136e03cc02a8721099a162c263810300d201b415295870ca20a2c17e8c8305421704257410f843606542b3810f0041086e017819500420c9410d8c7f0111086e0108195005e09cc10d80f2832b06543ce427396a63644175850106f106560018c67005e2d4c139830301e636440ca850105d7412417591f08607008408782778d3e0222139c02f064a4d2c0b6cf5901e9000e0108161005e0c9439084cd0b16131c06a805504e64d2c07a856f0ca64adc9ae827706064d8c0b68a330162000a181c2730f3909de33a876914d62a32139c0d5005e0c9401085670112043ca0589b6831b09cc03b82e4805f00843b6802f04ee03540b0871f015e593c26d8c210aae0bf40c68c5085c335cc76c85031dbd09de017876d004202242ed85d901e6593ca95871f2a421f8446c421b8d52043e710808881db593c056c5d9011100be010802f09c6058a035cfc5011100be01087150eda593c2ec80088043031c2a0827716ea031c2a082e1060609dc087841d0ac2154c04486b70baa172c19283ef0d8a008439080ed015a086c0858fe91e1201ac1d682c31086561a010c0c705c2022420e810f04ee157419285d501e601ec017830d055e09ec010806684f709ec2f0829084ef031c2a0832b170600141b88e76821f031c17083030a8210740878005065602bc187827706da3a541ec80890d860762187c0c70a82043c19580af0a120222087c10f018e15045ba8324821f031c1708303021e1e72181ce930246369a087c721018e0c0cb278769129a162c2a08089066e1a7c9ad933d06aa2054056830f0eba56cc5f9821b021d00e687392190072487a187c0890b16031c2a0841d044e080c362830d01e64bc4209851e861b0dc446c4303818e2dd42a042fd819a2a72170c541083a3e046b98d751e620c0c17e82eb000a3d8c7b9876d015e0b8418685b119f90c362a98a9d1281069e054828f034d0c26ad180f2860b28847aa43039f020c1479843018cb24f9a17cd0b70a0642ca174cf83204e045c84f42d98f0a4c24192415d82ba136406341ad803602940d6406fa1f201bcb2742958e3e15ac87c81cb0c26593a147c67f0b4907b68d6922f2aea246c477961b030248641d38ef683673e7c9408503251504ee913888b247d040603b827314c1035628e829501e5026e7068e130606387a00cc0cb01aa040404d89e103da006204dc0db21f20974130809b03c6098412e826321f2311c61c813b0365084e112844f042507b60f18193051d06b60d681ec85ab4c0413542d385ce16bc1d2831e8593140c07942c5864a3afc1d542819eb203ca063c009018e27e414082c1825a019a08dc7852a3e0c9206cd439071a046c06c42bb89de03ca153c65901e50a9648b84e48543112c16483612399053e193814d0659000e001814e8537000c1a442978006106a148c00309450a3e0018c7c8283000c0a0428d80060e1a145c0030f490a2600187648367000c0d9428780060ca2142c00306990a06001865c84f7000c3b84277800637aa13ac0030c8109ce001842e819b000c066426d8006249a134c00306fd094e001825284cf000c50042658006328a12fc00319f5096e0018a6c84a3000c67f424b8006340a123c00318b1090e0018b5c8483000c685423f80062d7a11bc0031a0108c60018cf8844b000c5b1422380062d22110c00316c9084e0018b4e8423000c52c4205800629f20fcc0031a2d07c6001849483d7000c63041e580062efa0edc003172d07560018bc083a7000c5e141d180062ca20e6c003092d070e0018c62837f000c68841bd8006331a0dac003198906a600194f4833b000c14a8495033a129a0d1c0030892111c1cd8496833b1284656419596163e043e88f9e831b17ac04289b6830f0ff41de41798fda58d20bbc51d01e501c620a8070813302640794169a7c203ca0a1d45901e5047e3908796821311b461240f3821203cc004811f115a34a46938121882a) (ReplayFast.packedGroup 6 0x1a49a5805c80d303cc196814f00060fdc2808505108e05f40d2405d85560aa4001805d1b8a01a428082f72411002e07a800b005a03fc5d8877310c655cc0f9400b812e03ec07b859f01ea2ef407f8b8313ee2ec43b980b3016a218c0f9860b13ba18a400540ff81f603dc1cb802384c2167c009802301fe09244e240fd84ba098401340fb9f8a002207cc2ab02da147207bc0090b3e504207ac69f001103b682f8f3720c6147416440e5893e3722065c5cf01e5032635e8008803308bc0f1801918120022060c14b006207c417240ad806207c409e40a78cc203ca00cc22f0031027e2008b2c813b033462a409781520e5a044c3ff0f0a0bfc19380a9019a070203fc1e9089101b6b3482f700d7298c95240699f761404953405d8a0a13fc7d782f71eed016628e80f32cd6141427f8f44806f129c0bb403180620a34144403588fe09b40e1403187a61b641444021846a03ca003d23b0a064902001c021000e000c03582ab0069008600180070042399401b80311c0e054405340318e2a01fa010c00304d2008400180071baa00c4002815102aa1f0c89e40318006001c0a8914280430084018800304d201ac06a871500fa001a018c0070282000a010c031000e01ac001800507ee0bcc0448141004200e618080f28063001c0019191006200e40a08a3880731f0c002403780d6001c001803582820352018c06b23123d8c0038003006203548c685650e5600f438e919321fa07ecb4a90d8806300c4036918a806300d414f82b521fa45fc0fd8030800f01ac04b805d00d200dc02c803920fe045c04f8007013a03545ef8715015a457403f80fb110502b6035809d01aa0a7c001409d807201740038037012e016483f8117018e02740014007806e025c02c805d007241fc08b80c70006001c0344039800609a403480ad0006001e01c815b0eda2ffc3ce8561000d00e602c8038815b00dc04b805900ba0d3c08b80c705e201ac8f88713142e000c29f8bdf013b056ca26405980d2000caa3803700ba09a40a2944c806f01ac00180591f9600dc14f809c806f000c02c8fcb00d600dc04ec0d5029209a201bc09700ba3fcc802805b00d2000c02c8fcb2a8e404c03590490e26285c01b90510e5e0d1cb4f40378e2a306401b82690e62334c98240598006016404ac11504d101fe60c8027006d016600180c7013a025c02e806b209201a450b800301aa412c28080f300b2039c14f875b200a01fc04a88c91c224142034c09700d6017450b8003000a01a405680d50df628b4280896711a2030414f8269200a045402d807e81830014516896711a214041858125053e1dbc8ae40ad81120174065832c813b056c7f34069a0920c2c8c4405d80d6000c05380ad00ba025c035904901924134281806901e5017604e80c1012e000c02e82ab00d6000c06a80e5014e052417c40e58e4203cc13481150292175c85990b721122a3c60c86f918de424a02ec097013a1c84060806b0006045c063805d019203540ad80e501e6175c60c910501da0d4c1a291f881db045c2b4820c81cb000c063806b01ca035202ec09d0006250413b805c813b027404440e582b60c1204ec0c9013a01ac06a80cb800609a40ad8d9481930aac001409d80060aac035800301aa027413440c18526000a04ec15b1c0d025e053809705ba01ac001809d015b0aac06a4097812e1db405680c1186102b604b800300d60354053815b015903066ba8d7304ee052a056c003011252fc3ce956d01ca4d6a053c269000502760ad8f54812f000c798800506163d8c1558f9b0fa60012035c00304d201ac027805309c6080a035c097015a01ac27040978006138c04b81551645025e27187a1011100e6271815e806343648b2817f22b9000e018800300721c7c2b5803c8103147c0794039811200c4001803900fa1c5406a8721039601e496480cb0d6e38e489a85d301e61ecc17088d903662a743e5842b22f101f606d806f039500e601c80c701121a84363865901da03ca01cc0c70062000c01c806d06e223649138003006201b491591731f0215943ce80792c9e1c74918807d1c6a012c07b90e680fb00c400185650f3a01e4b27871d246221ac036922b018e029459a81fb106e296c873406d8aca1c5401ed64f00f21e7201cc031000603342b2804d1c6a1c8406383711d2622fa018c00300da01f408680cd007a00c414c81290072236407980970102040cae540978252000c08680cd007a00c414c803911b203cc03e806d02061092040c129239a17e40518f8100b201b40638b3504b200e4001810d019a00f4018829903f6027404b800302523e0402c91cd0072489c01a810d019a00f4018829911b248ac053808101f239ac0b3839f2431025e7c09227006a130491588c9119622cc4af80c1054500e60948f81021a01f403680c7000603f42af854d166a17e49a580f5114607ec02c84fb0a1e4cbc1d38038807b01b406383711d2500c6087968f021e000c086804d00fa01b40fd81ff03ee0fec0948031007a157c45182c2807b48ac8d68005012e043403e806d0006489c46c83cb01e60cc401e84250b92141a018c005012e04a48d6805b239a0274018810d00fa111400185fd055e1c6c06481790c5e48bc1a381ec825301b41b880c6821f000c086806d01523154ae5410d8b42000a081c5d50111)))) (q (q (ReplayFast.packedGroup 6 0x32c02e8e9d01ea04cc3f0836b06e6050486780f103b504ce0d980490012032c02e80ad22423a7402880e100ce00c4099866f059900c601881f124720c840d741b380120124056912100ba032c07a81b90376347c0da80310c8e06ca0ddc7331d3a06ec0de8b3921a106f6593888d174106ee74e87c10fa621c459390ce8373012400481b781961ee2093c17f04ea118423c81d5113e049a0dacd1f03e1046638f8119268506ce94e87d3253d063e0c793f882df1a9c0b781550411054619382cd064904ce35695c729d504660f481e303e1012600480490e3e157407f860d00cd012635081190e4617ec02794eb026604642fd8723009e1a8410581e72b1e0dd42be832d05721adc3dd803103e2054400880491d0a06bc3e0905b2182045c7d341af9f52417408b90c282e72374453828482a31c8c07e881900cd013e027817282671a842be81530292054419684c329d2080c17180530dc63a3208cc57d1cea062419682270d6e21ec0d781f1026600c42e587b9023203f402980d300cd0466371871928be0b8c2268118835f15f473a8189065a098435081e905ae310407e86e51902019a099c0fb01fe004c0994189809e3acc07d401d803a06244dd41ad819600220d5c7b904fd020e04180c6829704540a540298d7600a20d2d2e10e721bf2042c0850415008e011817680531adc0aa40238052008a0d1c1a30c4e448400441918db606420d1cc070011067689c817e81f30a9c15d80f882830dcc1b58246811b00240338141272501a6046806902ed065e4388458832b1a8415386c8832750640044191aabe16520c5c38d02fd061e0a4800881231a840a480908307374c6e88787060d05fe004806702fe229c44d81ef19c905fe0338211037a223409681b482fb054c101416b8d4e065c1054091854e05aa037c091010e1aac037818282df063c0b7414f82921a8432d814f0d9105e60a8800882e73acc746416f8d4e082a0b6c2bb0b3505ae02e86c881f303cc76b80f882c708cc00441618576165a0afc8570789045608a8e1482b704547694159822a2b3a0abc1151c69042e08a810a82ab045412940c782c6031a0a9d0f9018d05462ec80c6829f174c06340db81b6031a0a6c157018d052e0ac80c68293092406340838106031a00cc019018d041e2d381068117002c045412f838a04ba0a3c28f17c50516b358176827b21940d14113abd2044a094c53d03f1049e5da81e4806b11a401a41258016084a02cc74500b1035e2aa80d6824705ac001411d8d3a06aa08cc6ab0439043e5858002821b1c1c23a410580161e72081c00b020903fe27d84de81fb13ec27240fb89f61382079c52101e503e628d80f281ef172407940f58a2203ca070c51301e503063a980f2816b1d3c07940b38eaa03ca056c50f01e502ae32980f2812f13c407940858d42002203fc00b088501f644a827080f324a4998826a80df07244dd406d835e05ca02ec0f30bb6031a028c5d501e5010e1748043023a048c7e640439e6604647a1403d80161612016d1832366479c36990ac801b27f4002922b05da47d2005c00b001a03d45f3887f10f6218443180e1076200b45d98009040e08cc017c03103e22982006c02f1352003400584cd0b1600bc07a8009044e0302006cdd5001a00ae07e8a9100cd009e0b88008801b009c021800d001603d42338bfd1c6a28a4055802b007a218c03f805d055a0bf41d3808505a6014455f405d801620141738a9c807b003401581fb004e010c71a8cc1001603d401e880505ce4ad443a8187037100ae006800b0401009e016805d001603d4013887f064e02a42014027801200b402e8003001a002c07a802f1766009c2338cc117b202b415c82332242012c31381ad005500be004802d01ea218c43e871d005d00b6005805d005a1e1201ec72100790176004825d058100be0b7803c805b03d41624029acd213fc2828f768047483490485011ef5001e28e80f3004600a40038f86805313fc2828f848047147407992411f12140491e400d805e002c014968f001a03d40118029938a0714014800b187100a600680db00f25882006c00b01ea003400c8d991c9200a410186850cfe0ec40608880801b0f1c005c0090016089c006802d04d2092472481f100620af2016c26900160024113800d049238e47e28e4901e64d2c15582a903e200c4239802d000500be1248008801b0024005802f04d1002e00580a9072e3754005c00b028209a40a680db00ba01e4006806f052a1c84046405d84d2036c0a68141001628e402e806d00f9023600181d70a3a03ccb3482ef098901b607c80f3269601b4001407da41a4ab417b928280bb0aac51c402d85ea416482a85031e65008e0548394801709a4005802d0eda008c4e282de8047002c016954701f62f6407b859f01ea05441248d190d7208ec02e80230b3613dc0c9405d8d72399c5d586290a6500b6016800b01ee03cc02e87150e3e01a40a68157065d01a6001806900fa14048cd82ef241101f61f0800280d31604001405d805a03ec00580f70b3e593c60c807d0ed6049c02e8599028a0cba02ed64f0ed601f400c8bd9129a03cc2cf80f51a321adc4f18249267a2a74ad08203011a4ddc0ce402d801603ec390964f0ed603dc15582a9005a4d2c079801905fa00c40f881b6801703ec07b80f30016) (q (ReplayFast.packedGroup 6 0x15f406f80832d1d0146350815302920142049c0cb01e901fe087807f016602d4049410f821e0202089c71f128a035c0a1410f902a3032086c13101ce289204ec89b013a042e0f78066800300040c74105800252aa080c0011d1903fe000815881fb00040ad40fb8002055a07cc00101f503de00080fe81eb000407c40e38002046a070c001023d037e000810481b700049fc40d9800257d206bc0012a750346000952a819b00044e940c78002164a062c00110a5030e000825e8147000412d409f800208c204ec0011a7d00e600485c50b3e00e203fd499101202d403f409b94ca000600080092726019a045c4210321021e06c817e810710840d3407d88420b6203bc11302fd01d62108b1280e31084240406f863205fa036cc9f02fd01a62108c7080cb10841434063953a05fa02ec4211c5d0146a74817e809351b40bf4047ab8605fa022c4210f75010e21086da805f10846bb402b90c605fa014c44902fd00560f4817e800710840f8400180063acc001803100d2002402881710086005401480010f1a14b40e7402980d200242e58227008600ac001879300ea1b843c282b70375005600f801702290006034800900a2172c11381710086017401586ab008e0d7c15980010d8a196ca74817f037a00bc0149075095241ca000c0430012011c15982b7055200ac3558003000200540228fb917de012470b40018012014403481710086011c15b82a90b96089c02e802b0d6e000c0188537022a019418a80c30506028c03185ef000220840de8dc71b1204344a94065808601a4004805102e21adc0018031039e1a0403640478086011c032804300d200240288171022a006c35580030d8a53a42be807c80cb010c02380690012172c113802b00a205c402e80650d6e01b606180a2808f000c022804718a604fa032c065037a09d41b58dd080cb17bc319893280bb018408a80130215010e0158065001205c411385cb00a21adc35580030062167c03480830086073c1149461065a1e1434082c706be2c4c21081bd00ba2554998806d1e7a41fc840908500f621c427e87c100522d0c5b684a106b501b652395f11e91017602e800508b2229c229405d8fa61f040cb90bb278a42da021c0030012172c1138065010600c40348537037a010c18a87b902e6421c84d8fd300de431a021c00900d2172c113800300a2020c3c9878d037a00c4263806d02ba1b140218071105210543a88a431099010e13a812706d6010c02e807717025492041ce9d00d101be389895280db00242e5822700d2019474e81e900a21adc355800300621e142a987930f1a06f453d80670ea21ee40b98f4a80cb000c2be405d9e7e428428190a4805f229c44f829703ca10241284029846e07542858224801b1e04071400380d20254001825d0019000e014800300d204fc3bb802f0aca15844d48b751d7e091451d8043048a002c033877713523afc51d8c6d06aa068c61d886f013e0172017c13f0f0a02a4032400d801a00bc03680c500de0b6c60280cd0d564c3a037c02f0eee1aac0f485770e4e020c07a80c680db01a41b8802f0152158c46a879f019a051c47d8ea8805f002c4a0400d801a00a42b2810f001215842b2808b0d1601a41b880510b9601ec08e81e902e23a745538182801b00a4001800b005e0034228806d05ee00242e587b911ba4762036c02f001600242e587b911ba4932017c37100d10036195802902462f340018069001a002435b817100a2101c03d81e902490036195855f027600a4091800300d200240b8805100f6140c092800d10ce21943198066805300a42b2802f013600a401780d1013a1594b47402f82c600a42b2844500da2e6c06b806f179a00bc0fb86ab00d204f40d4867d038e069404388110d8a0552036c02901a207ec06d80d70aca01bc5e681f7088a155406f86ab0016038407b806d039a0e4c22040f7a8720402070c1fb03ee1aec11593471d024b8421b8cb081b7037c3558069026e018450a80f71c46045206bc0290aca034403282b104fd01be01480d100ca0ac42b288d504fd0196097813e80531aac034806500de07a41058045039200a406b813f048a04bc5e2801b03460454028815481af01bc0f486ab0562002402885cb011609fc3708082818f03dc04581aa80df035c03284c70d5601a403780c70036004c08a805101c205542bb81a3043e26a496b40c7898e01bc03286ab05b6225419582b1011601a40f18155031a1b14463806680cb131c355839129d2080c69e8da103c6079c44a8065031a0ab41d281f107b9020e355832b0eee0a3c2bb8fef018d01a60bc80db0d5601a4041857480d301a406d8083830e09f2034c0690252036c3558571030e036c1018053164603f2034c08301b61aac38f87210e2a1e4c2b8877704fa05340344129801205240b44083830e020a063c16b01f9020e06d84c7018e020c69e40a390220452050ca27014602847e74119a116045c80440f1886205fa061c82900cd02de328865702a902b6a05815480bb0a6c13c812880930fc47634031809200240db81b30e3e012400480cb00ba02b48908e9d0d42014435b80f501c202dc3cb81bd0ed21db40b98de9219e04643f08319006102de02480090196017405691211d3a03d403380f1050a226c5d080c3094202dc46381cc81e3002402480ad2242) (ReplayFast.packedGroup 6 0x67c5f2890b007a02e42a2853b022e0cb433685910086216c42e82b702c21b7c3a392ac807b013400585bf2342010412a84c1006e09ac48695bd033e2f9448389c311ce4cfc1b99065026a0c4c039805100ca09bc3f3402f809a002c0038463007a16fc1078547007e00bc44383fd095240f201fc04d0016150c29c854701d2078423185bf032600dc00386b5065a07ec0288e53085a24a499888f104d638ec86d866d15fa00fc485817b033e2f92028c04d001616fc0c9832d03f600dc0038463007a13041b9820f22d6438c12a804104d62434ade8165033e059c5f291df120e098c47380dd026a13dc0398239110d00f602685bf006e42f48ca929901d209ac2a3890d20ae4cfc1898e5323fd00de06f808c803f002c02685bf0326009407383730d6a007c23181e1042a4a4c77792731cfe240c2a2853b0a8e23ac94c842d062a47fa00fc04d001616fc0c98025000e007c93d918b24e611a401b80d51f320a7c8dc805b1d8a09aa01bc00b009a16fc0c980250566495a00fc00d009a002c2df8193004a001c22c895512a24cc499f801104d612849494011809a16fc8cc80111ff22654189899322d5004602685bf0176151c16591a1062a45aa003c04d001600342df819306e61ae4236803b0022007c01e8007006e0254012919525260b549394037809a002c00685bf06e648a491d917705aa003e06f82fa800f002c026846d0b7e064c1b9800f000e037c3c19242801f009415582a9006d001e026800b007a11b42df819306e6083c91a923b0982001c815967b019e07ec1918b41062e077c0ee8e8521d2490c8d791d300ae00fc12b800e800f013400585bf06e648ec260803d01de11b405d80bd00d603448e98259000e241c9c1821703ba0684460892b05a21d7c3b180e1248a031c0314007809a002c2df837300d603448e9923b0a8e239c4e1836700e6001c3a282990fce0d1c8d7403d80160134077846d0b7e064c1b981e1117659ec48380b9017e239c4e1836700e600f40038069247601ac3a2829901a2151c3f391af068e474a01ec04d001616fc0128037056a495a00fc00b009a00442df846d01de083c85e803d003d0086005804d0b7e0dcc85180950041007e005804d0b7e0dcc8518095003d00f6026800b06e616fc85182ab05520512008c00b009a03bc23685bf041e1324318857d002242f400fc00300410046005804d0992007c05c80ef0c6211b40c9820f002219d4013958f0e3e014c0008101006b0c240aa401f801601342df967b2b7e19a4335854a8023002c02680ef099218c41b985bf08da00ec0c9820f0d72004401380b91d0259ecadf85252b61004635c80131d0a004400f84f700c2036404d80ab02260204060803c8027004c0f380b107a20362019c01101b2026c1408112804f0134006857d0b7e1e141968025015e4654939905725323a1405e824f09ee244c045964c80430134005800d06e616fc8519083216a008422c82b712aa36748644021809a00342df90b521063d1c22c803328262552006c8a70017009c01a800d00ce002c004865b0442070c01093932242092c065808f03a5006e15c801b044d00d60068067001600640048171029e02440e982210496066c60881c2806356ec0264021809a019c004800b02e208849e481d3033600340f0820517ea05249c9859f0cb61a84293815f0a9e160c66a81f900621f3c470807f0791006e05c804d02ea07ec0cc809c801b013401080c9001606fc04c81f900ce1834120800d06e21dfc00d400d80ce002c0a7800d0495006e02680df012a556c892808903f6006a010c04d001603240df81710442019c32d86a1040a183400a8051188216fc02a823303a6029c0788175006a20b420080770316070c22e881706d603bc11e80cd010e061405a8097004100d6064800b037e029c078817500aa08cc0e980510d42005462080670c1a013400582650b7e05c411081c3006a03bc09585e9047a01cc48380931302566412540a7809a002c06481bf00aa08cc0e980510b7e1a8400a8c4102e2088404c81f90d321dfc03380b9038654bc471845d08fe01dc13240998192019c005819d037d01963a2806480d70134935924280cb01ac0bb404986120022006c04d001a02440ba8608807b040c01e4039814e0264040400b804e013402a804910b200e413380090466052403281d103c20a4403393930016135c11f85e70d2a2a5c12180cb0166088ca01890325b206c431f81750fee034a059c03900ce00242028290809300e4054804900cd02a600480a582e209ea01cc03900110206079803101010236026808d049900e602a8149014a02a403d8039021622340f540a9809a02940cd810b00aa052435082a7111a1b1c0658237020e07aa052c10b00aa08cc44681d481473fe4135905e80ff01cc03d807e80ab0154004409f81fe064a04ec0cb032901360048067009a027404f80a3025900e601c836b01de12140c2409d813a013645380a4801b0524350804d040e037c0068014804301cc01040a5911a030a047c1e108f20862041c05301f101360a4817c8037020c0a48039009a0ae40b8800b01be03ec1b8801b014a02a404780e501ea052c05940f582920dc406f8039009a03ec05480e5014a023c0058171024609ec03d80b3819606f2041c6a10d6e1b2c103861f002a))) (q (ReplayFast.packedGroup 5 0xcb41b98007004600ec740800f03ee00dc002820f0b1e000c014806f004202dc1ea81cc804307fc0828189007200d2001c04d00160dcc2df80070022008c0078193065a07ec05c8037041e078473f80e90006007e94c91ff24e6465487a805f2c8d00760b08597002b013c0c486230e464cba008c00b001a064c00881fd03ea003c01b8313000a001c107801d003e0174013802b0029007e34381610b2e020c311802c803b003c0c9801103fa001406281f5006e0c4c130820f1102007c00e8021016e00b6363816e8043071c066401d80a633a40b6801d0105007e005800d0326003c01b8007041e009c00ac471192100460058193001e00dc189820f0d720dd4ac79131010a19dc00a804508c6009c2cc400f809a003400580050b7e064c1b986b924523a848bb800f0022002c02685bf001e0dcc75086b90e3e007c18d80e3004207d40b580da80431ab4ac78071008d007e026871f0b7e003c0a883250d4e013c0244005801a002c02680070b7e064c1b986b5000a48a491d9177001e130438982550082007c01091d3064a02e40fd90e904d624344898915267e23cc3f4934108b2118c0f0842d1cfe03a4ade82cf033e14a45f28903120e261c47384cf0e020602010c00b009a00342df800f06e645dc91482d50016013400683730b7e003c18d902b0a7615143b691770082095438984c11d3e48a435a81e100fa09ac851890d122656f49a8819f17ca240c475842910b6217490d86df115a1ca440192470e3a2b2200fc04d001a002c2df8373000a45dc0078ea12452064c35c80118f0a490c19380cf03f607dc0ff90e92c8e244c3f4807508b1001601b8007003e00141908315005e008414e80108043013400585bf006e007c0028315005e0c843bd8021056612a401640238016003422e847108c601b46484011809a16fc14f8145004603b408b8fab1f1e109c0084021809a16fc0108f471ef23d9c3698f6e8043002c02685bf06e61ad409c8119014200c48628de11f9e016401085450a761f9c0f0842d138100c602685bf022e1b5c48680a2805f01342df8037003e001418a832124f6462c85a883323e60a7458091b8800b01342df8037000e00bc93d918b216a0014074877d00620c4c8f98079059d00be02685bf2cbe064c01b8007005e466486292a501d603a401e905f017a045c7fb8591121a0adc14e934d2546559c8e1403d809a1df40fd831321ee481caa88990805f00dc003802f0023003422c895512a24cc499f826b002100be005804d0b7e0dcc23181e1005e432c2a38e7e805f002c02681e1098216fcb2f80370d6a00bc78691a104aa0104135890d2b7a) (q (ReplayFast.packedGroup 4 0x3f415c8227009602e40ba800b03c6004400a801b003a008400b80231312130c00688e70219003e00c809f0001002e00c800102e208b404f40038012000c0a480548007000400a80a500f6002ca44800280172384088800b000500060048091054e00040079121037a02a400180070016241c4c0801f0025001e00780068007003c001400b8212002a011c5b9009900860d8804c803f266c026401d89960132006c00d1411005e3c1804c802b16dc0264013801a351a008c3690015003e44d800a800f00346484003801a2f72000c1ad0002002400389e3001e000c005889b17b5003e63c8008800f002463c800b001a000444d8bdc800b003400588ad1a9d000600081870325000e456800a8003000c0008005006e15f2002c00b009a16fc1b992430f0615f2001c00101be15f2000c193041e00140018007000202b406d4007800a000c38f800f006e0c84ac79131000e16640b085970ece035c08080f70c4613d400b84a5265d001e0018005041e1ae400980331d09000e005804d0b7e064c0078037000a001c1b98011065a02e40fd802300061a1c00e80e7004a39fc0ef801e8007013400580070022008c2df8193065a07ec05c800f006e00141b98003002a039c0128e7f03c201ba00ac16d002a166a001c04d001616fc0c986b90022) (ReplayFast.packedGroup 1 0x480010242019a000c0070006058c00181e3127a0004001800f17ea0012000c0030032000400786a10326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38836 : (runProg 6 (evenMask 217) (s38836,get4 s38836 0) p38836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2963,Z6944,(R u1 Z3 1)⟩,⟨(R u78 Z715 78),Z4082,Z7607,(R u78 Z715 78)⟩,⟨(R u90 Z1443 90),Z5459,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2196,Z6220,Z2196,Z2196⟩⟩,⟨⟨(R Z165 u20 20),(R Z3209 u94 94),Z7075,(R Z165 u20 20)⟩,⟨(R Z957 u20 20),Z4592,(R Z7779 u94 94),(R Z957 u20 20)⟩,⟨Z1590,(R Z5574 u87 87),Z1590,Z1590⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3460,(R Z7303 u16 16),Z331⟩,⟨Z1109,Z4868,Z1109,Z1109⟩,⟨Z1850,Z5772,Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z6624,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3684,Z7446,(R (R Z485 u14 14) u26 26)⟩,⟨Z1254,(R Z5056 u127 127),Z1254,Z1254⟩,⟨Z2018,Z6014,Z2018,Z2018⟩,⟨(R u56 Z2749 56),(R Z6820 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2993,Z6971,(R u65 Z27 65)⟩,⟨Z764,Z4330,Z7645,Z764⟩,⟨Z1466,Z5485,Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R Z6280 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u1 Z200 1),(R u64 Z3276 64),Z7111,(R u1 Z200 1)⟩,⟨(R u84 Z1023 84),(R Z4692 u127 127),Z7813,(R u84 Z1023 84)⟩,⟨(R u64 Z1629 64),Z5670,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6470,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z363,Z3505,(R Z7335 u16 16),Z363⟩,⟨Z1137,Z4901,Z1137,Z1137⟩,⟨Z1888,Z5809,Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z6692,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3764,Z7475,(R u43 Z530 43)⟩,⟨(R u90 Z1336 90),(R (R Z5234 u87 87) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2050,Z6056,Z2050,Z2050⟩,⟨(R Z2786 u120 120),Z6856,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3076,Z6997,(R u1 Z45 1)⟩,⟨(R u78 Z814 78),(R Z4404 u87 87),Z7673,(R u78 Z814 78)⟩,⟨(R Z1513 u94 94),(R Z5522 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2245 43),Z6332,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z268 u14 14),Z3325,Z7148,(R Z268 u14 14)⟩,⟨(R u84 Z1039 84),Z4749,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5711,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2472,Z6526,Z2472,Z2472⟩⟩,⟨⟨Z385,Z3559,(R (R Z7366 u16 16) u94 94),Z385⟩,⟨Z1158,(R Z4976 u87 87),Z1158,Z1158⟩,⟨Z1959,(R Z5842 u127 127),Z1959,Z1959⟩,⟨(R u113 Z2617 113),(R Z6739 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3826,Z7542,(R Z588 u16 16)⟩,⟨Z1362,Z5275,Z1362,Z1362⟩,⟨(R u56 Z2066 56),Z6096,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6885 u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3139 109),Z7018,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4532,Z7742,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1574,(R Z5549 u87 87),Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z6388,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z292,Z3392,Z7219,Z292⟩,⟨Z1093,(R Z4821 u87 87),Z1093,Z1093⟩,⟨Z1779,Z5750,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z6586 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z402,Z3635,Z7412,Z402⟩,⟨Z1203,Z5018,Z1203,Z1203⟩,⟨Z1983,(R Z5966 u16 16),Z1983,Z1983⟩,⟨(R u49 Z2688 49),Z6780,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3883,Z7584,(R u45 Z634 45)⟩,⟨Z1409,(R Z5420 u87 87),Z1409,Z1409⟩,⟨(R Z2099 u120 120),Z6145,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6917 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2973,Z6953,(R u1 Z11 1)⟩,⟨(R (R u78 Z721 78) u94 94),Z4114,Z7613,(R (R u78 Z721 78) u94 94)⟩,⟨(R u84 Z1448 84),Z5465,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2202,(R Z6242 u16 16),Z2202,Z2202⟩⟩,⟨⟨Z176,Z3237,(R Z7086 u94 94),Z176⟩,⟨Z962,Z4624,(R Z7787 u94 94),Z962⟩,⟨Z1601,(R Z5579 u87 87),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6442,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3465,(R Z7320 u16 16),(R Z347 u87 87)⟩,⟨Z1113,Z4876,Z1113,Z1113⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨(R u49 Z2527 49),Z6640,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3712,(R Z7454 u94 94),(R u78 Z492 78)⟩,⟨(R Z1278 u26 26),Z5212,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2026,Z6030,Z2026,Z2026⟩,⟨Z2768,Z6824,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3028 107),Z6975,(R u65 Z32 65)⟩,⟨Z774,Z4340,(R Z7654 u94 94),Z774⟩,⟨Z1473,Z5492,Z1473,Z1473⟩,⟨(R u107 Z2232 107),Z6300,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3280 64),Z7125,(R u65 Z226 65)⟩,⟨(R u84 Z1027 84),(R Z4706 u127 127),Z7825,(R u84 Z1027 84)⟩,⟨(R u64 Z1638 64),(R Z5679 u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 Z2363 109),Z6478,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z372,Z3521,(R Z7348 u16 16),Z372⟩,⟨Z1144,Z4927,Z1144,Z1144⟩,⟨(R u45 Z1898 45),(R Z5816 u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2575,Z6713,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z547 107),Z3773,(R Z7492 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1343 90),Z5253,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2054,(R Z6068 u94 94),Z2054,Z2054⟩,⟨(R u56 Z2795 56),Z6860,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3099 u128 128),(R Z7002 u94 94),(R u65 Z65 65)⟩,⟨(R u78 Z818 78),(R (R Z4417 u87 87) u127 127),Z7678,(R u78 Z818 78)⟩,⟨(R Z1517 u94 94),(R (R Z5531 u87 87) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),Z6340,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z273 u14 14),Z3351,Z7158,(R Z273 u14 14)⟩,⟨Z1044,Z4781,Z1044,Z1044⟩,⟨Z1731,Z5718,Z1731,Z1731⟩,⟨Z2483,Z6542,Z2483,Z2483⟩⟩,⟨⟨Z389,Z3582,(R Z7378 u16 16),Z389⟩,⟨Z1162,Z4992,Z1162,Z1162⟩,⟨Z1964,Z5854,Z1964,Z1964⟩,⟨(R u56 Z2640 56),Z6744,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z602,Z3843,Z7567,Z602⟩,⟨Z1387,Z5293,Z1387,Z1387⟩,⟨Z2076,Z6112,Z2076,Z2076⟩,⟨(R u56 Z2846 56),Z6889,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3153 u127 127),Z7028,(R u65 Z125 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z4552 u127 127),Z7754,(R (R Z905 u20 20) u26 26)⟩,⟨Z1578,(R Z5554 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z6406,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z302,Z3399,Z7232,Z302⟩,⟨Z1097,Z4839,Z1097,Z1097⟩,⟨Z1784,Z5754,Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z6594 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z429,Z3652,Z7416,Z429⟩,⟨(R u56 Z1210 56),Z5031,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1987,Z5978,Z1987,Z1987⟩,⟨(R u113 Z2712 113),Z6788,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z3996 u87 87),Z7592,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(R Z5425 u87 87),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6158,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,(R Z6927 u16 16),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2983,Z6961,(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4216,Z7623,(R Z746 u16 16)⟩,⟨(R u90 Z1452 90),Z5470,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2206,(R Z6256 u16 16),Z2206,Z2206⟩⟩,⟨⟨(R u84 Z181 84),(R u64 Z3268 64),Z7095,(R u84 Z181 84)⟩,⟨(R Z988 u87 87),Z4640,(R Z7792 u94 94),(R Z988 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5586 u87 87) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z6456,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3491,(R Z7325 u16 16),(R Z351 u87 87)⟩,⟨Z1122,Z4886,Z1122,Z1122⟩,⟨Z1875,(R Z5782 u127 127),Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6662,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3735,(R Z7458 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1284 90),(R Z5221 u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2035,(R Z6040 u16 16),Z2035,Z2035⟩,⟨Z2778,Z6842,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3045 107),Z6979,(R u1 Z37 1)⟩,⟨(R u78 Z806 78),Z4360,(R Z7658 u94 94),(R u78 Z806 78)⟩,⟨Z1492,(R Z5498 u127 127),Z1492,Z1492⟩,⟨(R u107 Z2236 107),Z6310,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 (R u56 Z3284 56) 64),(R Z7137 u94 94),(R u65 Z233 65)⟩,⟨(R u84 Z1031 84),Z4724,Z7844,(R u84 Z1031 84)⟩,⟨Z1657,Z5699,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6486,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3540,(R Z7356 u16 16),(R Z377 u16 16)⟩,⟨Z1149,Z4956,Z1149,Z1149⟩,⟨(R u109 Z1930 109),Z5826,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R Z6722 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3797,Z7508,(R u107 Z556 107)⟩,⟨(R u90 Z1353 90),Z5258,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2058,Z6076,Z2058,Z2058⟩,⟨Z2807,Z6867,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3103 u128 128),(R Z7006 u94 94),(R u65 Z69 65)⟩,⟨Z823,Z4476,(R Z7701 u94 94),Z823⟩,⟨Z1534,(R Z5539 u87 87),Z1534,Z1534⟩,⟨(R u107 Z2269 107),Z6354,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u78 Z282 78),Z3359,Z7167,(R u78 Z282 78)⟩,⟨Z1067,Z4803,Z1067,Z1067⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6558,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z393,Z3598,(R Z7385 u16 16),Z393⟩,⟨Z1166,Z5003,Z1166,Z1166⟩,⟨Z1969,(R Z5861 u127 127),Z1969,Z1969⟩,⟨(R u84 Z2663 84),(R Z6767 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z612,Z3854,Z7571,Z612⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2082,Z6122,Z2082,Z2082⟩,⟨(R u56 Z2850 56),Z6897,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3173 64),(R Z7056 u16 16),Z139⟩,⟨(R u90 (R u84 Z920 84) 90),Z4564,Z7764,(R u90 (R u84 Z920 84) 90)⟩,⟨Z1582,(R Z5561 u87 87),Z1582,Z1582⟩,⟨(R u109 Z2314 109),(R Z6416 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z309,Z3415,(R Z7260 u94 94),Z309⟩,⟨Z1101,Z4847,Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z5759,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6606,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3660,Z7420,(R u65 Z449 65)⟩,⟨(R u56 Z1217 56),Z5044,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1991,Z5990,Z1991,Z1991⟩,⟨(R u113 Z2719 113),Z6806,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4016,(R Z7598 u94 94),(R u109 Z663 109)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5430 u87 87) u127 127),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6182,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z6936,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 Z2988 90),Z6966,(R u65 Z23 65)⟩,⟨Z750,Z4248,(R Z7634 u94 94),Z750⟩,⟨(R u84 Z1456 84),Z5478,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2222 43),(R Z6266 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (R u56 Z3272 56) 64),Z7103,(R u84 Z187 84)⟩,⟨(R u84 Z1019 84),Z4664,Z7804,(R u84 Z1019 84)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5661,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),Z6464,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z356,Z3498,(R Z7329 u16 16),Z356⟩,⟨Z1128,(R Z4893 u127 127),Z1128,Z1128⟩,⟨Z1884,Z5789,Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6676,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3759,Z7468,(R u90 Z505 90)⟩,⟨Z1292,(R Z5228 u87 87),Z1292,Z1292⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R Z6850 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3065 64),Z6993,(R u1 Z41 1)⟩,⟨Z810,(R Z4382 u87 87),Z7664,Z810⟩,⟨Z1506,Z5506,Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6320,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z247,Z3320,(R Z7141 u94 94),Z247⟩,⟨(R u84 Z1035 84),(R Z4728 u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5706 u127 127),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6506,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z381,Z3547,(R (R Z7362 u16 16) u94 94),Z381⟩,⟨Z1154,(R Z4965 u127 127),Z1154,Z1154⟩,⟨Z1949,(R Z5831 u127 127),Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z6728,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3813,(R Z7533 u94 94),Z565⟩,⟨(R u90 Z1357 90),Z5268,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2062,Z6086,Z2062,Z2062⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6872,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3121 45),Z7011,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4514,(R Z7736 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5544 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6372,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3378,(R Z7193 u94 94),(R u78 Z287 78)⟩,⟨Z1088,(R Z4814 u87 87),Z1088,Z1088⟩,⟨Z1772,(R Z5742 u127 127),Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z6574 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z397,Z3613,(R Z7390 u16 16),Z397⟩,⟨Z1171,(R Z5011 u127 127),Z1171,Z1171⟩,⟨Z1976,(R Z5868 u127 127),Z1976,Z1976⟩,⟨(R u84 Z2670 84),(R Z6773 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z617,Z3868,Z7575,Z617⟩,⟨Z1403,Z5310,Z1403,Z1403⟩,⟨Z2090,Z6132,Z2090,Z2090⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6907,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨Z156,(R Z3205 u128 128),(R Z7065 u16 16),Z156⟩,⟨(R u90 Z926 90),Z4580,(R Z7773 u94 94),(R u90 Z926 90)⟩,⟨Z1586,(R Z5569 u87 87),Z1586,Z1586⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z320,Z3433,(R Z7294 u16 16),Z320⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨(R u107 Z1830 107),Z5766,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z6614,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z474,Z3679,Z7429,Z474⟩,⟨(R u84 Z1239 84),Z5049,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨Z2731,Z6812,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z702 78),(R Z4046 u127 127),(R Z7602 u94 94),(R u78 Z702 78)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5451,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2176,(R Z6198 u94 94),Z2176,Z2176⟩,⟨Z2949,Z6940,Z2949,Z2949⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2968 u26 26),Z6947,(R u1 Z4 1)⟩,⟨(R (R u78 Z718 78) u94 94),Z4084,Z7608,(R (R u78 Z718 78) u94 94)⟩,⟨(R u84 Z1444 84),Z5461,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2197,(R Z6234 u16 16),Z2197,Z2197⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z3210 u94 94) u128 128),Z7076,(R u84 Z173 84)⟩,⟨(R Z958 u20 20),Z4596,(R Z7782 u94 94),(R Z958 u20 20)⟩,⟨Z1591,(R Z5575 u87 87),Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z333,Z3462,(R Z7307 u16 16),Z333⟩,⟨Z1110,Z4869,Z1110,Z1110⟩,⟨Z1853,(R Z5773 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6630,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3688,Z7447,(R u78 Z486 78)⟩,⟨Z1273,(R Z5208 u87 87),Z1273,Z1273⟩,⟨Z2020,Z6016,Z2020,Z2020⟩,⟨(R u56 Z2750 56),Z6821,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2999,Z6972,(R u65 Z28 65)⟩,⟨Z767,Z4331,Z7648,Z767⟩,⟨Z1467,(R Z5487 u127 127),Z1467,Z1467⟩,⟨(R u107 Z2228 107),(R Z6284 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u1 Z206 1),(R u64 Z3277 64),Z7112,(R u1 Z206 1)⟩,⟨(R u84 Z1024 84),Z4700,Z7818,(R u84 Z1024 84)⟩,⟨Z1630,(R Z5671 u127 127),Z1630,Z1630⟩,⟨(R u109 Z2360 109),Z6472,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z365,Z3506,(R Z7336 u16 16),Z365⟩,⟨Z1140,(R Z4902 u127 127),Z1140,Z1140⟩,⟨Z1889,(R Z5810 u127 127),Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z6694,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3765,Z7479,(R u43 Z531 43)⟩,⟨(R u90 Z1337 90),Z5247,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2051,Z6058,Z2051,Z2051⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3080,Z6998,(R u65 Z62 65)⟩,⟨(R u78 Z815 78),(R Z4410 u87 87),Z7674,(R u78 Z815 78)⟩,⟨(R Z1514 u94 94),(R Z5527 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),Z6334,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z269 u14 14),Z3326,Z7149,(R Z269 u14 14)⟩,⟨(R u84 Z1040 84),(R Z4750 u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5714,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R Z6534 u94 94),Z2476,Z2476⟩⟩,⟨⟨Z386,Z3561,(R (R Z7367 u16 16) u94 94),Z386⟩,⟨Z1159,(R Z4977 u87 87),Z1159,Z1159⟩,⟨Z1960,Z5845,Z1960,Z1960⟩,⟨Z2626,Z6740,Z2626,Z2626⟩⟩,⟨⟨(R Z590 u16 16),Z3829,Z7546,(R Z590 u16 16)⟩,⟨Z1365,(R Z5276 u127 127),Z1365,Z1365⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨(R u56 Z2843 56),Z6886,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3141 109),Z7022,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4536,Z7744,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,(R (R Z5550 u87 87) u127 127),Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z6392,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u78 Z293 78),Z3393,Z7221,(R u78 Z293 78)⟩,⟨(R Z1094 u87 87),(R Z4823 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,(R Z5751 u127 127),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6588 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z405,Z3637,Z7413,Z405⟩,⟨Z1204,Z5019,Z1204,Z1204⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u49 Z2694 49),(R Z6784 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3884,(R Z7588 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1410,(R Z5421 u87 87),Z1410,Z1410⟩,⟨(R Z2100 u120 120),Z6146,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u56 Z2859 56),(R Z6919 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u90 Z2976 90),Z6956,(R u1 Z12 1)⟩,⟨(R (R u78 Z722 78) u94 94),Z4115,Z7614,(R (R u78 Z722 78) u94 94)⟩,⟨Z1449,Z5466,Z1449,Z1449⟩,⟨Z2203,(R Z6244 u16 16),Z2203,Z2203⟩⟩,⟨⟨(R u84 Z177 84),(R u64 Z3265 64),Z7089,(R u84 Z177 84)⟩,⟨(R u84 Z970 84),Z4626,(R Z7788 u94 94),(R u84 Z970 84)⟩,⟨Z1604,(R (R Z5580 u87 87) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6450,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z348,Z3467,(R Z7321 u16 16),Z348⟩,⟨Z1114,Z4878,Z1114,Z1114⟩,⟨Z1862,(R Z5778 u127 127),Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z6646,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3719,(R Z7455 u94 94),(R u78 Z496 78)⟩,⟨(R Z1279 u26 26),Z5217,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2029,Z6032,Z2029,Z2029⟩,⟨Z2769,Z6825,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3033 107),Z6976,(R u65 Z34 65)⟩,⟨Z776,Z4350,(R Z7655 u94 94),Z776⟩,⟨Z1474,(R Z5493 u127 127),Z1474,Z1474⟩,⟨(R u107 Z2233 107),Z6302,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u56 Z3281 56) 64),Z7129,(R u65 Z227 65)⟩,⟨(R u84 Z1028 84),(R Z4708 u127 127),Z7827,(R u84 Z1028 84)⟩,⟨(R u64 Z1640 64),Z5685,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6480,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3524,(R (R Z7353 u16 16) u94 94),(R Z374 u16 16)⟩,⟨(R Z1145 u94 94),Z4930,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1918 109),Z5818,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),(R Z6715 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3774,Z7493,(R u107 Z548 107)⟩,⟨(R u90 Z1347 90),Z5255,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u56 Z2055 56),Z6070,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2796 56),Z6863,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3100 u128 128),(R Z7003 u94 94),(R u65 Z66 65)⟩,⟨(R u78 Z819 78),(R (R Z4418 u87 87) u127 127),Z7679,(R u78 Z819 78)⟩,⟨Z1521,(R Z5532 u87 87),Z1521,Z1521⟩,⟨(R u43 Z2250 43),Z6344,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u78 Z275 78),Z3352,Z7159,(R u78 Z275 78)⟩,⟨Z1063,Z4782,Z1063,Z1063⟩,⟨Z1742,Z5720,Z1742,Z1742⟩,⟨(R Z2484 u128 128),Z6546,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z390,Z3585,(R Z7379 u16 16),Z390⟩,⟨Z1163,Z4993,Z1163,Z1163⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R u56 Z2645 56),Z6745,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z603,Z3845,Z7568,Z603⟩,⟨Z1388,Z5295,Z1388,Z1388⟩,⟨Z2077,Z6116,Z2077,Z2077⟩,⟨(R u56 Z2847 56),(R Z6892 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3158,Z7029,(R u65 Z126 65)⟩,⟨(R Z906 u20 20),Z4556,Z7755,(R Z906 u20 20)⟩,⟨Z1579,(R Z5556 u87 87),Z1579,Z1579⟩,⟨(R u45 Z2310 45),Z6410,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z305,Z3403,Z7234,Z305⟩,⟨Z1098,Z4842,Z1098,Z1098⟩,⟨(R u43 Z1789 43),Z5755,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z6596 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3653,Z7417,(R u65 Z434 65)⟩,⟨(R u56 Z1211 56),Z5034,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1988,Z5982,Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z6789,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4008,Z7593,(R u109 Z657 109)⟩,⟨Z1420,(R Z5426 u87 87),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6160,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z6928 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2984,(R Z6962 u94 94),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4227,Z7624,(R Z747 u16 16)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5471,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2212 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u84 Z183 84),(R u64 (R u56 Z3269 56) 64),(R Z7098 u94 94),(R u84 Z183 84)⟩,⟨(R u84 Z1016 84),Z4644,Z7797,(R u84 Z1016 84)⟩,⟨(R Z1621 u127 127),Z5653,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2332 45),(R Z6458 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3493,(R Z7326 u16 16),(R Z352 u87 87)⟩,⟨Z1124,Z4887,Z1124,Z1124⟩,⟨Z1876,Z5786,Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3741,(R Z7459 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1286 90),(R Z5223 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,Z6042,Z2038,Z2038⟩,⟨Z2779,Z6846,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3047 u127 127),Z6980,(R u1 Z38 1)⟩,⟨(R u78 Z807 78),Z4364,Z7660,(R u78 Z807 78)⟩,⟨Z1503,Z5500,Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R Z6314 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3317,(R Z7138 u94 94),(R u65 Z237 65)⟩,⟨(R u84 Z1032 84),(R Z4725 u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1659,Z5700,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6488,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3543,(R Z7357 u16 16),(R Z378 u16 16)⟩,⟨Z1151,Z4960,Z1151,Z1151⟩,⟨(R u109 Z1931 109),(R Z5827 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),Z6723,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3799,Z7525,(R u107 Z557 107)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5263,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u56 Z2059 56),Z6078,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6869,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3104 u128 128),(R Z7007 u94 94),(R u65 Z70 65)⟩,⟨Z828,Z4496,Z7708,Z828⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5540 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2270 107),Z6356,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z283,Z3372,(R Z7175 u16 16),Z283⟩,⟨Z1068,Z4808,Z1068,Z1068⟩,⟨Z1768,Z5733,Z1768,Z1768⟩,⟨(R u49 Z2491 49),Z6560,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z394,Z3599,(R Z7386 u16 16),Z394⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1972,(R Z5862 u127 127),Z1972,Z1972⟩,⟨(R u84 Z2664 84),(R Z6769 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z614,Z3858,Z7572,Z614⟩,⟨Z1397,Z5304,Z1397,Z1397⟩,⟨Z2084,Z6124,Z2084,Z2084⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6898,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3176,(R Z7058 u16 16),Z141⟩,⟨(R u84 Z922 84),Z4565,(R Z7770 u94 94),(R u84 Z922 84)⟩,⟨Z1583,(R Z5563 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z310,Z3417,(R Z7261 u94 94),Z310⟩,⟨Z1102,(R Z4848 u127 127),Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R Z5760 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3671,(R Z7425 u94 94),Z455⟩,⟨(R u56 Z1221 56),Z5045,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1992,(R Z5994 u94 94),Z1992,Z1992⟩,⟨(R u113 Z2720 113),(R Z6809 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4032,(R Z7599 u94 94),(R u109 Z664 109)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5444,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2155,Z6186,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z6937 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2989,Z6967,(R u65 Z24 65)⟩,⟨Z752,(R Z4252 u127 127),Z7637,Z752⟩,⟨(R u84 Z1457 84),(R Z5480 u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2223 43),(R Z6270 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z189,(R u64 (R u56 Z3273 56) 64),Z7104,Z189⟩,⟨(R u84 Z1020 84),(R Z4672 u127 127),Z7808,(R u84 Z1020 84)⟩,⟨Z1625,(R Z5662 u127 127),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z6466,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z357,Z3500,(R Z7330 u16 16),Z357⟩,⟨Z1131,Z4895,Z1131,Z1131⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6680,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3760,Z7469,(R u43 Z519 43)⟩,⟨Z1293,(R Z5230 u87 87),Z1293,Z1293⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R Z6851 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3067,Z6994,(R u1 Z42 1)⟩,⟨Z811,(R Z4384 u87 87),Z7667,Z811⟩,⟨Z1507,(R Z5507 u127 127),Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z6325,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z251,Z3321,(R Z7142 u94 94),Z251⟩,⟨(R u84 Z1036 84),(R Z4732 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5707 u127 127),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6514,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z382,Z3553,(R (R Z7363 u16 16) u94 94),Z382⟩,⟨Z1155,(R Z4969 u87 87),Z1155,Z1155⟩,⟨Z1950,Z5835,Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R Z6732 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z579,Z3816,(R Z7534 u94 94),Z579⟩,⟨(R (R u90 Z1358 90) u94 94),Z5271,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u56 Z2063 56),Z6088,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6874,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3124 45),Z7012,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4516,(R Z7737 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5545 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2274 107),Z6374,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3380,Z7196,(R u78 Z288 78)⟩,⟨(R Z1089 u87 87),(R Z4815 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1774,Z5744,Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z6578 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z399,Z3620,(R Z7393 u16 16),Z399⟩,⟨Z1172,Z5012,Z1172,Z1172⟩,⟨Z1979,(R Z5872 u127 127),Z1979,Z1979⟩,⟨(R u84 Z2674 84),(R Z6774 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z618,Z3875,Z7576,Z618⟩,⟨Z1404,(R Z5311 u127 127),Z1404,Z1404⟩,⟨Z2093,(R Z6134 u94 94),Z2093,Z2093⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6908 u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3206 u94 94) u128 128),(R Z7066 u16 16),Z159⟩,⟨(R u90 Z927 90),Z4584,(R Z7776 u94 94),(R u90 Z927 90)⟩,⟨Z1587,(R Z5570 u87 87),Z1587,Z1587⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z323,Z3434,(R Z7295 u16 16),Z323⟩,⟨Z1106,Z4865,Z1106,Z1106⟩,⟨Z1837,(R Z5767 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z6616,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3680,Z7430,(R (R Z480 u14 14) u26 26)⟩,⟨Z1241,(R Z5050 u127 127),Z1241,Z1241⟩,⟨Z1996,Z6007,Z1996,Z1996⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z708 78),(R Z4048 u127 127),(R Z7603 u94 94),(R u78 Z708 78)⟩,⟨(R u90 Z1440 90),(R Z5453 u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2177,Z6204,Z2177,Z2177⟩,⟨Z2952,Z6941,Z2952,Z2952⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2971 u26 26),(R Z6950 u94 94),(R u1 Z8 1)⟩,⟨(R u78 Z719 78),Z4104,Z7609,(R u78 Z719 78)⟩,⟨Z1446,(R Z5463 u127 127),Z1446,Z1446⟩,⟨Z2198,(R Z6236 u16 16),Z2198,Z2198⟩⟩,⟨⟨Z174,(R u64 Z3215 64),Z7078,Z174⟩,⟨(R Z959 u20 20),Z4604,(R Z7783 u94 94),(R Z959 u20 20)⟩,⟨Z1592,(R (R Z5576 u87 87) u127 127),Z1592,Z1592⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z335,Z3463,(R (R Z7311 u16 16) u94 94),Z335⟩,⟨Z1111,Z4871,Z1111,Z1111⟩,⟨Z1856,Z5774,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z6634,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3707,Z7449,(R u90 Z488 90)⟩,⟨(R Z1275 u26 26),Z5210,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2021,Z6020,Z2021,Z2021⟩,⟨Z2754,Z6822,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u43 Z3009 43),(R Z6973 u94 94),(R u65 Z29 65)⟩,⟨Z772,Z4332,(R Z7652 u94 94),Z772⟩,⟨Z1468,Z5489,Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z6296,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 (R u56 Z3278 56) 64),Z7113,(R u65 Z221 65)⟩,⟨(R u84 Z1025 84),Z4702,Z7819,(R u84 Z1025 84)⟩,⟨(R u64 Z1632 64),Z5672,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 Z2361 109),Z6474,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z366,Z3517,(R Z7339 u16 16),Z366⟩,⟨(R Z1142 u94 94),(R Z4903 u127 127),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1890,Z5814,Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z6696,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3769,Z7483,(R u107 Z542 107)⟩,⟨(R u90 Z1341 90),Z5248,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2052 56),Z6062,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2790 56),Z6858,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3093,Z6999,(R u65 Z63 65)⟩,⟨(R u78 Z816 78),(R Z4412 u87 87),Z7675,(R u78 Z816 78)⟩,⟨(R Z1515 u94 94),(R Z5529 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),Z6336,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z270,Z3328,Z7152,Z270⟩,⟨(R u84 Z1041 84),(R Z4770 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5715,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R Z6536 u94 94),Z2479,Z2479⟩⟩,⟨⟨Z387,Z3574,(R (R Z7368 u16 16) u94 94),Z387⟩,⟨Z1160,(R (R Z4978 u87 87) u127 127),Z1160,Z1160⟩,⟨Z1961,(R Z5851 u127 127),Z1961,Z1961⟩,⟨Z2628,Z6741,Z2628,Z2628⟩⟩,⟨⟨(R Z591 u16 16),Z3830,Z7561,(R Z591 u16 16)⟩,⟨Z1371,(R Z5284 u127 127),Z1371,Z1371⟩,⟨(R u56 Z2068 56),(R Z6108 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2844 56),Z6887,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3150 109),Z7023,(R u65 Z117 65)⟩,⟨Z883,Z4544,Z7749,Z883⟩,⟨Z1576,(R Z5552 u87 87),Z1576,Z1576⟩,⟨Z2294,Z6402,Z2294,Z2294⟩⟩,⟨⟨Z296,Z3394,Z7223,Z296⟩,⟨Z1095,(R Z4824 u87 87),Z1095,Z1095⟩,⟨Z1781,(R Z5752 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z6590 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,Z3639,(R Z7414 u94 94),Z406⟩,⟨(R u56 Z1205 56),(R Z5020 u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1985,Z5972,Z1985,Z1985⟩,⟨(R u49 Z2700 49),Z6786,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3885,Z7589,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1411,(R Z5423 u87 87),Z1411,Z1411⟩,⟨(R Z2101 u120 120),Z6154,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6920 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2978,Z6959,(R u1 Z14 1)⟩,⟨(R (R u78 Z723 78) u94 94),(R Z4120 u127 127),Z7618,(R (R u78 Z723 78) u94 94)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5467,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2204,(R Z6246 u16 16),Z2204,Z2204⟩⟩,⟨⟨(R u84 Z179 84),(R u64 (R u56 Z3266 56) 64),Z7091,(R u84 Z179 84)⟩,⟨(R u84 Z971 84),Z4628,(R Z7789 u94 94),(R u84 Z971 84)⟩,⟨Z1610,(R Z5584 u87 87),Z1610,Z1610⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3488,(R Z7322 u16 16),(R Z349 u87 87)⟩,⟨Z1115,Z4880,Z1115,Z1115⟩,⟨Z1863,Z5780,Z1863,Z1863⟩,⟨(R u49 Z2529 49),Z6657,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3721,(R Z7456 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1281 90),Z5219,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2032,Z6036,Z2032,Z2032⟩,⟨Z2770,(R Z6830 u94 94),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3035 107),Z6977,Z35⟩,⟨(R u78 Z804 78),Z4352,(R Z7656 u94 94),(R u78 Z804 78)⟩,⟨Z1475,Z5494,Z1475,Z1475⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u64 (R u56 Z3282 56) 64),Z7131,(R u65 Z231 65)⟩,⟨(R u84 Z1029 84),Z4721,Z7833,(R u84 Z1029 84)⟩,⟨(R u64 Z1643 64),(R Z5686 u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6482,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3527,(R Z7354 u16 16),(R Z375 u16 16)⟩,⟨(R Z1146 u94 94),Z4935,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1924 109),Z5823,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6718,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3793,(R Z7503 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1348 90),Z5256,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2056,Z6072,Z2056,Z2056⟩,⟨(R u56 Z2797 56),Z6864,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3101 u128 128),(R Z7004 u94 94),(R u65 Z67 65)⟩,⟨Z821,(R (R Z4419 u87 87) u127 127),Z7682,Z821⟩,⟨Z1523,(R Z5535 u87 87),Z1523,Z1523⟩,⟨(R u43 Z2251 43),Z6350,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z276,Z3353,Z7163,Z276⟩,⟨Z1064,(R Z4783 u127 127),Z1064,Z1064⟩,⟨Z1754,Z5723,Z1754,Z1754⟩,⟨(R Z2485 u128 128),Z6550,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z391,Z3586,(R Z7380 u16 16),Z391⟩,⟨Z1164,Z5000,Z1164,Z1164⟩,⟨Z1966,(R Z5856 u127 127),Z1966,Z1966⟩,⟨(R Z2652 u20 20),Z6758,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z604,Z3847,(R Z7569 u94 94),Z604⟩,⟨Z1391,Z5296,Z1391,Z1391⟩,⟨Z2079,Z6118,Z2079,Z2079⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6893,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3169 64),Z7031,(R u65 Z127 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4558,Z7759,(R (R Z907 u20 20) u26 26)⟩,⟨Z1580,(R (R Z5558 u87 87) u127 127),Z1580,Z1580⟩,⟨(R u45 Z2312 45),Z6412,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z306,Z3412,Z7253,Z306⟩,⟨Z1099,Z4844,Z1099,Z1099⟩,⟨(R u43 Z1802 43),Z5756,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3654,Z7418,(R u65 Z437 65)⟩,⟨Z1215,Z5040,Z1215,Z1215⟩,⟨Z1989,Z5984,Z1989,Z1989⟩,⟨(R u113 Z2714 113),(R Z6797 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4010,Z7595,(R u109 Z659 109)⟩,⟨Z1423,(R Z5428 u87 87),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6162,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z6933,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z2985 90),Z6963,(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4236,Z7625,(R Z748 u16 16)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5472 u127 127),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2214 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z185,(R u64 Z3270 64),Z7099,Z185⟩,⟨(R u84 Z1017 84),(R Z4648 u127 127),Z7798,(R u84 Z1017 84)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5658,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6460 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z353,Z3495,(R Z7327 u16 16),Z353⟩,⟨Z1125,Z4889,Z1125,Z1125⟩,⟨Z1879,(R Z5787 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2549 113),Z6666,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3756,Z7462,(R u78 Z503 78)⟩,⟨(R u90 Z1287 90),(R Z5224 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨Z2780,(R Z6848 u94 94),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3052,Z6984,(R u1 Z39 1)⟩,⟨Z808,(R Z4366 u127 127),Z7661,Z808⟩,⟨Z1504,Z5501,Z1504,Z1504⟩,⟨(R u107 Z2238 107),(R Z6316 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3318,(R Z7139 u94 94),(R u65 Z239 65)⟩,⟨(R u84 Z1033 84),(R Z4726 u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1668,(R Z5701 u127 127),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6498 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3545,(R Z7358 u16 16),(R Z379 u16 16)⟩,⟨Z1152,Z4961,Z1152,Z1152⟩,⟨Z1939,Z5829,Z1939,Z1939⟩,⟨(R u113 Z2604 113),Z6724,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3800,(R Z7531 u94 94),(R u107 Z558 107)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5265,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2060,Z6082,Z2060,Z2060⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6870,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3105,Z7009,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4510 u127 127),(R Z7733 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1541 u26 26),(R (R Z5541 u87 87) u127 127),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2271 107),(R Z6366 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u78 Z284 78),Z3373,(R Z7182 u16 16),(R u78 Z284 78)⟩,⟨Z1076,Z4810,Z1076,Z1076⟩,⟨Z1770,(R Z5737 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z6570 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z395,Z3601,(R Z7388 u16 16),Z395⟩,⟨Z1168,Z5009,Z1168,Z1168⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨Z2668,(R (R Z6770 u16 16) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z615,Z3861,Z7573,Z615⟩,⟨Z1398,Z5305,Z1398,Z1398⟩,⟨Z2086,Z6128,Z2086,Z2086⟩,⟨(R u56 Z2852 56),Z6904,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z150,Z3189,(R (R Z7059 u16 16) u94 94),Z150⟩,⟨(R u90 (R u84 Z923 84) 90),Z4568,(R Z7771 u94 94),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1584,(R (R Z5565 u87 87) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z315,Z3418,Z7266,Z315⟩,⟨Z1103,Z4854,Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z5762,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6610,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3672,Z7426,Z459⟩,⟨(R Z1222 u20 20),(R Z5046 u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1993,(R Z5996 u94 94),Z1993,Z1993⟩,⟨(R u113 Z2725 113),Z6810,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z698 78),Z4040,(R Z7600 u94 94),(R u78 Z698 78)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5446,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2174,Z6188,Z2174,Z2174⟩,⟨Z2942,Z6938,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z2990 90),Z6968,(R u65 Z25 65)⟩,⟨Z755,(R Z4315 u87 87),Z7639,Z755⟩,⟨Z1458,Z5481,Z1458,Z1458⟩,⟨(R u43 Z2225 43),(R Z6276 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z194,(R u64 Z3274 64),(R Z7109 u94 94),Z194⟩,⟨(R u84 Z1021 84),Z4676,Z7809,(R u84 Z1021 84)⟩,⟨Z1626,Z5663,Z1626,Z1626⟩,⟨(R u109 Z2357 109),Z6468,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z359,Z3501,(R Z7333 u16 16),Z359⟩,⟨Z1133,Z4896,Z1133,Z1133⟩,⟨Z1886,Z5797,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z6682,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3761,Z7470,(R u43 Z522 43)⟩,⟨Z1306,(R Z5232 u87 87),Z1306,Z1306⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R Z6852 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3069 64),Z6995,(R u1 Z43 1)⟩,⟨Z812,(R Z4388 u87 87),Z7668,Z812⟩,⟨Z1509,(R Z5508 u127 127),Z1509,Z1509⟩,⟨(R u43 Z2243 43),Z6326,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z260,Z3322,Z7146,Z260⟩,⟨(R u84 Z1037 84),Z4743,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5708,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩⟩,⟨⟨Z383,Z3555,(R (R Z7364 u16 16) u94 94),Z383⟩,⟨Z1156,(R Z4972 u87 87),Z1156,Z1156⟩,⟨Z1955,(R Z5836 u127 127),Z1955,Z1955⟩,⟨(R u113 Z2614 113),Z6733,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3817,(R Z7535 u94 94),(R Z586 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5272,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2064,Z6092,Z2064,Z2064⟩,⟨(R (R Z2839 u87 87) u127 127),Z6876,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3125 45),Z7013,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4520,(R Z7738 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,(R Z5546 u87 87),Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z6382,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3382,Z7215,(R u78 Z290 78)⟩,⟨(R Z1090 u87 87),(R Z4816 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1775,Z5745,Z1775,Z1775⟩,⟨(R u49 Z2502 49),(R Z6580 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z400,Z3632,(R Z7402 u94 94),Z400⟩,⟨Z1173,Z5014,Z1173,Z1173⟩,⟨Z1981,Z5956,Z1981,Z1981⟩,⟨(R Z2675 u120 120),(R Z6775 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u45 Z631 45),Z3880,Z7580,(R u45 Z631 45)⟩,⟨Z1407,(R Z5312 u127 127),Z1407,Z1407⟩,⟨(R Z2096 u120 120),(R Z6136 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2856 56),Z6913,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3207 u94 94) u128 128),Z7069,(R Z162 u20 20)⟩,⟨Z936,(R Z4586 u127 127),(R Z7777 u94 94),Z936⟩,⟨Z1588,(R (R Z5571 u87 87) u127 127),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z326,Z3436,(R (R Z7298 u16 16) u94 94),Z326⟩,⟨Z1107,Z4866,Z1107,Z1107⟩,⟨Z1841,Z5769,Z1841,Z1841⟩,⟨(R u113 Z2521 113),Z6618,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3682,Z7432,(R Z483 u26 26)⟩,⟨(R u84 Z1244 84),Z5054,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2006,Z6008,Z2006,Z2006⟩,⟨(R u56 Z2737 56),Z6814,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4068 u87 87),Z7605,(R u78 Z710 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5454,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2178,Z6210,Z2178,Z2178⟩,⟨Z2958,Z6942,Z2958,Z2958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2972 u26 26),Z6951,(R u1 Z9 1)⟩,⟨(R (R u78 Z720 78) u94 94),Z4112,Z7612,(R (R u78 Z720 78) u94 94)⟩,⟨(R u84 Z1447 84),Z5464,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2201,(R Z6240 u16 16),Z2201,Z2201⟩⟩,⟨⟨(R u84 Z175 84),(R u64 Z3220 64),Z7079,(R u84 Z175 84)⟩,⟨(R Z960 u20 20),Z4612,(R Z7784 u94 94),(R Z960 u20 20)⟩,⟨Z1599,(R Z5578 u87 87),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z344,Z3464,(R Z7317 u16 16),Z344⟩,⟨Z1112,Z4873,Z1112,Z1112⟩,⟨Z1858,Z5776,Z1858,Z1858⟩,⟨(R u49 Z2526 49),Z6638,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3708,(R Z7453 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1276 u26 26),Z5211,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2025,Z6022,Z2025,Z2025⟩,⟨Z2759,Z6823,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3018 43),Z6974,(R u65 Z30 65)⟩,⟨Z773,Z4338,(R Z7653 u94 94),Z773⟩,⟨Z1471,Z5491,Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z6298,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u64 (R u56 Z3279 56) 64),Z7114,(R u65 Z225 65)⟩,⟨(R u84 Z1026 84),Z4704,Z7823,(R u84 Z1026 84)⟩,⟨Z1636,Z5678,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6476,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z369,Z3519,(R (R Z7344 u16 16) u94 94),Z369⟩,⟨(R Z1143 u94 94),(R Z4923 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5815 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),Z6702,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3771,Z7489,(R u107 Z545 107)⟩,⟨(R u90 Z1342 90),Z5251,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2053,(R Z6066 u94 94),Z2053,Z2053⟩,⟨(R u56 Z2793 56),Z6859,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3094,(R Z7001 u94 94),(R u65 Z64 65)⟩,⟨(R u78 Z817 78),(R Z4416 u87 87),Z7676,(R u78 Z817 78)⟩,⟨(R Z1516 u94 94),(R Z5530 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2248 43),Z6338,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R Z272 u14 14),Z3339,Z7155,(R Z272 u14 14)⟩,⟨Z1042,Z4772,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5716 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z6540,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z388,Z3581,(R Z7377 u16 16),Z388⟩,⟨Z1161,Z4991,Z1161,Z1161⟩,⟨Z1962,(R Z5852 u127 127),Z1962,Z1962⟩,⟨(R u56 Z2634 56),Z6742,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z592,Z3842,Z7562,Z592⟩,⟨Z1383,(R Z5291 u127 127),Z1383,Z1383⟩,⟨(R u56 Z2069 56),Z6110,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6888,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3151 109),Z7027,(R u65 Z118 65)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z4550 u127 127),Z7750,(R (R Z904 u20 20) u26 26)⟩,⟨Z1577,(R Z5553 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2299 45),Z6404,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z300,Z3395,(R Z7229 u94 94),Z300⟩,⟨Z1096,(R (R Z4825 u87 87) u127 127),Z1096,Z1096⟩,⟨Z1782,Z5753,Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z6592 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3641,Z7415,(R u1 Z414 1)⟩,⟨Z1209,Z5026,Z1209,Z1209⟩,⟨Z1986,Z5974,Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z6787,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3886,Z7591,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R Z5424 u87 87),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6156,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2863 56),(R (R Z6923 u16 16) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u90 Z2979 90),Z6960,(R u1 Z18 1)⟩,⟨Z724,Z4212,Z7619,Z724⟩,⟨(R u90 Z1451 90),Z5468,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2205,(R Z6248 u16 16),Z2205,Z2205⟩⟩,⟨⟨Z180,(R u64 Z3267 64),Z7092,Z180⟩,⟨Z982,Z4632,(R Z7791 u94 94),Z982⟩,⟨(R Z1619 u87 87),(R (R Z5585 u87 87) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2330 45),Z6454,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3489,(R (R Z7323 u16 16) u94 94),(R Z350 u87 87)⟩,⟨Z1118,Z4884,Z1118,Z1118⟩,⟨Z1874,Z5781,Z1874,Z1874⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3733,(R Z7457 u94 94),(R u78 Z498 78)⟩,⟨(R u90 Z1283 90),Z5220,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2034,(R Z6038 u16 16),Z2034,Z2034⟩,⟨Z2777,Z6833,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3041 107),Z6978,(R u1 Z36 1)⟩,⟨(R u78 Z805 78),Z4358,(R Z7657 u94 94),(R u78 Z805 78)⟩,⟨Z1477,Z5496,Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6308,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3283 64),Z7134,(R u65 Z232 65)⟩,⟨(R u84 Z1030 84),Z4723,Z7843,(R u84 Z1030 84)⟩,⟨Z1656,(R Z5692 u127 127),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6484,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z376,Z3536,(R Z7355 u16 16),Z376⟩,⟨(R Z1147 u94 94),(R Z4952 u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1925 109),Z5825,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),Z6719,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3794,Z7506,(R u107 Z554 107)⟩,⟨(R u90 Z1349 90),(R Z5257 u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u56 Z2057 56),Z6074,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2802,Z6865,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3102,(R Z7005 u94 94),(R u65 Z68 65)⟩,⟨Z822,(R (R Z4420 u87 87) u127 127),Z7683,Z822⟩,⟨Z1528,(R Z5537 u87 87),Z1528,Z1528⟩,⟨(R u43 Z2252 43),Z6352,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u78 Z281 78),Z3357,Z7164,(R u78 Z281 78)⟩,⟨Z1065,(R Z4799 u87 87),Z1065,Z1065⟩,⟨Z1755,(R Z5724 u127 127),Z1755,Z1755⟩,⟨(R Z2486 u128 128),Z6554,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z392,Z3591,(R Z7384 u16 16),Z392⟩,⟨Z1165,Z5002,Z1165,Z1165⟩,⟨Z1967,Z5860,Z1967,Z1967⟩,⟨Z2662,(R Z6766 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z609,Z3848,Z7570,Z609⟩,⟨Z1392,(R Z5297 u127 127),Z1392,Z1392⟩,⟨Z2080,Z6120,Z2080,Z2080⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6895,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3171 64),Z7032,(R u65 Z130 65)⟩,⟨(R Z908 u26 26),Z4560,Z7763,(R Z908 u26 26)⟩,⟨Z1581,(R Z5559 u87 87),Z1581,Z1581⟩,⟨(R u109 Z2313 109),(R Z6414 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z308,Z3413,(R Z7258 u94 94),Z308⟩,⟨Z1100,Z4846,Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5758,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6605,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3656,Z7419,(R u65 Z440 65)⟩,⟨(R u56 Z1216 56),Z5042,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z6800,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4012,(R Z7597 u94 94),(R u109 Z660 109)⟩,⟨Z1432,(R Z5429 u87 87),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6174,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z6934,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z2987 90),Z6965,(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4244,Z7628,(R Z749 u16 16)⟩,⟨(R u90 Z1455 90),Z5476,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2216 43),(R Z6264 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u84 Z186 84),(R u64 Z3271 64),Z7101,(R u84 Z186 84)⟩,⟨(R u84 Z1018 84),Z4656,Z7803,(R u84 Z1018 84)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5660,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2335 45),Z6462,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z354,Z3496,(R Z7328 u16 16),Z354⟩,⟨Z1127,Z4891,Z1127,Z1127⟩,⟨Z1882,(R Z5788 u127 127),Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z6674,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3758,Z7464,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1290 90),(R Z5225 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2044,Z6046,Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R Z6849 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3063 64),(R Z6992 u94 94),(R u1 Z40 1)⟩,⟨Z809,(R Z4368 u127 127),Z7663,Z809⟩,⟨Z1505,(R Z5502 u127 127),Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z6318,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z244,Z3319,(R Z7140 u94 94),Z244⟩,⟨(R u84 Z1034 84),(R Z4727 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1672 u94 94),Z5705,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6500 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z380,Z3546,(R Z7360 u16 16),Z380⟩,⟨Z1153,Z4963,Z1153,Z1153⟩,⟨Z1943,Z5830,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z559,Z3811,(R Z7532 u94 94),Z559⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5267 u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u56 Z2061 56),Z6084,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6871,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3115 45),Z7010,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4512 u127 127),(R Z7735 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5542 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2272 107),(R Z6368 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z286,Z3375,(R Z7184 u16 16),Z286⟩,⟨Z1077,(R Z4812 u127 127),Z1077,Z1077⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z6572 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z396,Z3602,(R Z7389 u16 16),Z396⟩,⟨Z1169,Z5010,Z1169,Z1169⟩,⟨Z1975,(R Z5867 u127 127),Z1975,Z1975⟩,⟨(R u84 Z2669 84),(R Z6772 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z616,Z3866,Z7574,Z616⟩,⟨Z1399,(R Z5306 u127 127),Z1399,Z1399⟩,⟨Z2088,Z6130,Z2088,Z2088⟩,⟨(R u56 Z2853 56),Z6905,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z152,Z3201,(R Z7063 u16 16),Z152⟩,⟨(R u90 (R u84 Z924 84) 90),Z4572,(R Z7772 u94 94),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1585,(R Z5567 u87 87),Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z318,Z3432,Z7272,Z318⟩,⟨Z1104,Z4862,Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z5765,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6612,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z463,Z3675,Z7428,Z463⟩,⟨(R u84 Z1238 84),Z5048,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1994,Z6005,Z1994,Z1994⟩,⟨(R u113 Z2726 113),Z6811,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z699 78),Z4044,(R Z7601 u94 94),(R u78 Z699 78)⟩,⟨(R Z1438 u20 20),Z5449,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨Z2175,Z6194,Z2175,Z2175⟩,⟨Z2946,Z6939,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u90 Z2991 90),Z6969,(R u65 Z26 65)⟩,⟨Z758,Z4329,(R Z7643 u94 94),Z758⟩,⟨(R u84 Z1459 84),Z5483,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2226 107),(R Z6278 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u56 Z3275 56) 64),Z7110,(R u1 Z195 1)⟩,⟨(R u84 Z1022 84),Z4684,Z7812,(R u84 Z1022 84)⟩,⟨Z1627,Z5669,Z1627,Z1627⟩,⟨(R u109 Z2358 109),Z6469,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z360,Z3503,(R (R Z7334 u16 16) u94 94),Z360⟩,⟨Z1134,(R Z4897 u127 127),Z1134,Z1134⟩,⟨Z1887,(R Z5806 u127 127),Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z6690,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3763,Z7474,(R u43 Z525 43)⟩,⟨(R u90 Z1335 90),(R Z5233 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2049,Z6054,Z2049,Z2049⟩,⟨Z2785,(R Z6853 u94 94),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3070 64),Z6996,(R u1 Z44 1)⟩,⟨Z813,(R Z4402 u87 87),Z7669,Z813⟩,⟨Z1510,(R Z5521 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2244 43),Z6328,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z263,Z3324,Z7147,Z263⟩,⟨(R u84 Z1038 84),Z4746,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5709,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2457 u16 16),Z6524,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z384,Z3557,(R (R Z7365 u16 16) u94 94),Z384⟩,⟨Z1157,(R Z4974 u87 87),Z1157,Z1157⟩,⟨Z1956,(R Z5837 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3823,(R Z7536 u94 94),(R Z587 u16 16)⟩,⟨Z1360,Z5274,Z1360,Z1360⟩,⟨(R u56 Z2065 56),Z6094,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2841 56),Z6878,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u109 Z3137 109),Z7016,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4524,(R Z7739 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1573,(R Z5548 u87 87),Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z6386,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u78 Z291 78),Z3388,(R Z7218 u94 94),(R u78 Z291 78)⟩,⟨(R Z1091 u87 87),(R Z4818 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,(R Z5746 u127 127),Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R Z6582 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z401,Z3633,Z7411,Z401⟩,⟨Z1201,Z5015,Z1201,Z1201⟩,⟨Z1982,Z5960,Z1982,Z1982⟩,⟨Z2681,(R Z6776 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u45 Z633 45),Z3881,Z7582,(R u45 Z633 45)⟩,⟨Z1408,(R Z5419 u87 87),Z1408,Z1408⟩,⟨(R Z2098 u120 120),Z6140,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6914,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3208 u94 94) u128 128),(R Z7073 u94 94),(R Z164 u20 20)⟩,⟨Z954,(R Z4588 u127 127),(R Z7778 u94 94),Z954⟩,⟨Z1589,(R Z5572 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z330,Z3439,(R Z7301 u16 16),Z330⟩,⟨Z1108,(R Z4867 u127 127),Z1108,Z1108⟩,⟨Z1849,Z5771,Z1849,Z1849⟩,⟨Z2522,Z6620,Z2522,Z2522⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3683,(R Z7444 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5055 u127 127),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2017,Z6010,Z2017,Z2017⟩,⟨(R u56 Z2748 56),Z6815,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z712 78),Z4080,Z7606,(R u78 Z712 78)⟩,⟨(R u90 Z1442 90),Z5458,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2195,Z6218,Z2195,Z2195⟩,⟨Z2960,Z6943,Z2960,Z2960⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38836 ok38836)
