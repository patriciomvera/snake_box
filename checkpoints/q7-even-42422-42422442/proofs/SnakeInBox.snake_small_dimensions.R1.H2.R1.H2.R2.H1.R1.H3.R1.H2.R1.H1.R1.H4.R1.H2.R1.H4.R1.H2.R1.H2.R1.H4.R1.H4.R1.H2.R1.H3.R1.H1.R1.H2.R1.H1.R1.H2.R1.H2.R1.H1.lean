import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79167924453392) (lf 57349) (lf 57349)) (node (lf 26941189365801) (lf 1008922871206674478) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023641) (lf 1153014974235623462) (lf 2023641) (lf 2023641)) (lf 17248821441)) (node (node (lf 9887797105876965343236) (lf 1008889885857398808) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279021593) (lf 1080976068271767610) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 1153049061109858372) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 14564139161) (lf 864783491727163422) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 11811553292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 900827137522073616)) (node (node (lf 128104984289447) (lf 8265042157312772997160) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412365) (lf 97868346441776) (lf 53331750412365) (lf 53331750412365)) (lf 16712114405) (lf 136352529055790))) (node (node (node (lf 1122437) (lf 7527046280379342618640) (lf 1122437) (lf 1122437)) (node (lf 62125695639569) (lf 13825065018) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901657) (lf 7231952432688632627242) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 13825605775) (lf 819738698689396760) (lf 13825605775) (lf 13825605775)) (node (lf 34638710399027) (lf 7822338331533634011208) (lf 34638710399027) (lf 34638710399027)) (lf 16443580645) (lf 3490135)) (node (node (lf 10773348923201055662114) (lf 12214255646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120437257) (lf 96761050169356) (lf 44535120437257) (lf 44535120437257)) (lf 16175194347) (lf 864780748853870616)) (node (node (lf 32438747504683) (lf 131952938975276) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843385361) (lf 127555697705016) (lf 62127843385361) (lf 62127843385361)) (lf 66528440295481) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 112159850332176) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564830864) (lf 131954818023496) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1007691) (lf 1062946276330930224) (lf 1007691) (lf 1007691)) (lf 3178789)) (node (node (lf 114910844559503) (lf 116558433779736) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638576148511) (lf 792708304429219848) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 3342703)) (node (node (lf 819747502366670982) (lf 136347495383070) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 130851414065166) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129454063665) (lf 107214597963806)) (node (node (lf 59926403964941) (lf 475182) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 130855843250256) (lf 123709085556881) (lf 123709085556881)) (lf 9445854497302812360888) (lf 123158389325882))) (node (node (node (lf 84122371432581) (lf 7527172381168909221904) (lf 84122371432581) (lf 84122371432581)) (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181712600) (lf 855785088431390776) (lf 17181712600) (lf 17181712600)) (lf 3359035)) (node (node (lf 2080563219) (lf 8265042148516679974936) (lf 2080563219) (lf 2080563219)) (node (lf 140750441922744) (lf 6789149491433807593480) (lf 140750441922744) (lf 140750441922744)) (lf 136905372803273) (lf 3506553)) (node (node (lf 31339370061861) (lf 100066832859176) (lf 31339370061861) (lf 31339370061861)) (node (lf 129756332400836) (lf 114360215797796) (lf 129756332400836) (lf 129756332400836)) (lf 132507057660081) (lf 954870334661230632)) (node (node (lf 129754184655018) (lf 113254932627502) (lf 129754184655018) (lf 129754184655018)) (node (lf 12544200349672429731908) (lf 1153014974101405732) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 17181819070) (lf 1008919579315667022)))) (node (node (node (node (lf 1106053) (lf 864770297587548176) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 12214288438) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023575) (lf 8560081975002093977638) (lf 2023575) (lf 2023575)) (lf 3252619)) (node (node (lf 9887797121270329483268) (lf 7084306412609045069848) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107875993) (lf 1117005965339246650) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990819) (lf 8781713142954398154832) (lf 1990819) (lf 1990819)) (lf 3359055)) (node (node (lf 1288081174635470870) (lf 918828887084204062) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 5302198343) (lf 15838576652) (lf 5302198343) (lf 5302198343)) (lf 16175177957) (lf 1008913528579162128)) (node (node (lf 101716705222821) (lf 9150593959243499175976) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535523123217) (lf 114361021104176) (lf 44535523123217) (lf 44535523123217)) (lf 2023543) (lf 1597498))) (node (node (node (lf 1613957) (lf 9664053264) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 16643981370) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564368537) (lf 1062942977796046890) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 26939175854093) (lf 918817891967942680) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751533025091626) (lf 9150539933640156676168) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 15906676933) (lf 3375457)) (node (node (lf 95119098552453) (lf 13690830878) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 1044936275599491084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911055) (lf 954870333587488792)) (node (node (lf 128654404575394) (lf 900814488306401324) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178595533) (lf 13959299132) (lf 132505178595533) (lf 132505178595533)) (lf 13872496543863466033208) (lf 16107724912))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 8781587024572645507120) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 936845489248256136) (lf 7084369463003828371480) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12886466742) (lf 1152999579059339272) (lf 12886466742) (lf 12886466742)) (lf 9076870068535266164902) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 918844280247222302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 7674638246268285353998) (lf 1679437) (lf 1679437)) (lf 13577312605488242360368) (lf 112161125400606)) (node (node (lf 33538393350157) (lf 13825065006) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178546321) (lf 17181769832) (lf 132505178546321) (lf 132505178546321)) (lf 9445854496202495295672) (lf 927851487487967304))) (node (node (node (lf 110511187435657) (lf 8265060158517142978576) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651826838) (lf 1116992771199549494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 8781505964177399201848) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 12282175639) (lf 8855355973274968883224) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 8560081958509419560968) (lf 1614019) (lf 1614019)) (lf 9150666052579048063176) (lf 3416479)) (node (node (lf 57728185999397) (lf 112161460944936) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 104464745218086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1990771) (lf 11544059948)) (node (node (lf 26941189316623) (lf 136347495383086) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 8560081973902582349860) (lf 16443416773) (lf 16443416773)) (lf 2105585) (lf 1080987068958376032)))) (node (node (node (node (lf 106663500628100) (lf 1080943082922557456) (lf 106663500628100) (lf 106663500628100)) (node (lf 62126769446959) (lf 113261912113206) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973385289) (lf 7674674288259443916838) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 43433863553039) (lf 6715389545532692463640) (lf 43433863553039) (lf 43433863553039)) (node (lf 136902151184553) (lf 7600959383852160712768) (lf 136902151184553) (lf 136902151184553)) (lf 7047258181) (lf 3490127)) (node (node (lf 319523) (lf 376862) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 90163980304396) (lf 13490512007) (lf 13490512007)) (lf 15906676909) (lf 774708756306296856)) (node (node (lf 128104447385737) (lf 1008900880973807660) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 17181311024) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791) (lf 13423370312))) (node (node (node (lf 2617368583) (lf 900799095143514128) (lf 2617368583) (lf 2617368583)) (node (lf 106114751733905) (lf 116561118134336) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711885001) (lf 1153035865225297962) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 44533509398543) (lf 1080947480969199640) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564735) (lf 11811938352) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 3490145)) (node (node (lf 1026913085091496068) (lf 16107044894) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946257) (lf 1116999920173121560)) (node (node (lf 33538393350187) (lf 9150485875051465343020) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858284177) (lf 114361960628286) (lf 114912858284177) (lf 114912858284177)) (lf 136905775554745) (lf 107214597996598))) (node (node (node (lf 79790579942186610048679940) (lf 900799095143612432) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93696104730989123407855638) (lf 123159127523406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 8781713125362212110384) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 1253509) (lf 1008889885857628184) (lf 1253509) (lf 1253509)) (node (lf 1441187619047702584) (lf 114358336749576) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129453998121) (lf 3195253)) (node (node (lf 22542605918217) (lf 1117004865827602462) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 7674701296663068655630) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107185) (lf 131954482479134)) (node (node (lf 59927477723173) (lf 16643981358) (lf 59927477723173) (lf 59927477723173)) (node (lf 8855378520966094717072) (lf 6494001601647080685604) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2097388) (lf 1080973874818842696))) (node (node (node (lf 7379382255801213173892) (lf 8855446040869469945872) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558553) (lf 927847081589604410) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 8707908139066776682552) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 1261038683667218440) (lf 9150512885654113337368) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 46734143692805) (lf 1153029265873731592) (lf 46734143692805) (lf 46734143692805)) (lf 9150666052579047833768) (lf 107212047630352)) (node (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967695) (lf 96768432144426) (lf 131405666967695) (lf 131405666967695)) (lf 16577880243) (lf 10939220014)) (node (node (lf 25841409253391) (lf 1008911876090232878) (lf 25841409253391) (lf 25841409253391)) (node (lf 729111) (lf 8560118002699601379364) (lf 729111) (lf 729111)) (lf 17249018049) (lf 684626311284719632)))) (node (node (node (node (lf 4630585349) (lf 774698303832293392) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605713) (lf 136351656640566) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967257) (lf 792726996932493354) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 113809185431687) (lf 7600833261072361553944) (lf 113809185431687) (lf 113809185431687)) (node (lf 1116998273120780440) (lf 8265069192104676802624) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7852564549) (lf 3424597)) (node (node (lf 1400995) (lf 109955994992670) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 792726996127137804) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929839) (lf 10939990040)) (node (node (lf 128105521160329) (lf 109962706092076) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750395921) (lf 17181327410) (lf 53331750395921) (lf 53331750395921)) (lf 2023655) (lf 13691805772))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (node (lf 864788446778294416) (lf 112163608428616) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 761939) (lf 7674674293757002055728) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 44533509398537) (lf 105563317338136) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738356211759) (lf 2097247) (lf 35738356211759) (lf 35738356211759)) (lf 7047274535) (lf 3211625)) (node (node (lf 88859811084653856798556166) (lf 105557411708958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 101164599672846) (lf 128106595131529) (lf 128106595131529)) (lf 62129856716849) (lf 13086605342)) (node (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 114362363281476) (lf 123709085556937) (lf 123709085556937)) (lf 136905641238713) (lf 1116999922186387510))) (node (node (node (lf 110510650499207) (lf 1116971880478621712) (lf 110510650499207) (lf 110510650499207)) (node (lf 135802102669491) (lf 136353669906516) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348688) (lf 7674674294856513683506) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327)) (node (node (lf 14228324484) (lf 7822284261949826400280) (lf 14228324484) (lf 14228324484)) (node (lf 106115691389105) (lf 6789140484234552836104) (lf 106115691389105) (lf 106115691389105)) (lf 132506789404841) (lf 3375481)) (node (node (lf 57727649128487) (lf 11274666024) (lf 57727649128487) (lf 57727649128487)) (node (lf 129756332400836) (lf 93469494558756) (lf 129756332400836) (lf 129756332400836)) (lf 132507191877809) (lf 13087604776)) (node (node (lf 130304007577771) (lf 1080963973643681838) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 1153012775078117412) (lf 696403) (lf 696403)) (lf 17248936127) (lf 954875284275494988))) (node (node (node (lf 2885787659) (lf 83566776270872) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 954873077803057210) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 140751447654460) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 10330573028832560988168) (lf 9150593950447406153752) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 125907840344261) (lf 78069352218636) (lf 125907840344261) (lf 125907840344261)) (lf 7449960491) (lf 13087408144)) (node (node (lf 92919941079177) (lf 954855485616898088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071971074416623758) (lf 107763548586026) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1675403390463279188) (lf 112163272884270)) (node (node (lf 61026049777679) (lf 927853678659469358) (lf 61026049777679) (lf 61026049777679)) (node (lf 581655) (lf 1153049058962374692) (lf 581655) (lf 581655)) (lf 17249018081) (lf 8264825971336519286800))))) (node (node (node (node (node (lf 90117) (lf 9663922192) (lf 90117) (lf 90117)) (node (lf 35737416622125) (lf 1080980466318344238) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777815) (lf 6567833615037838524454) (lf 1777815) (lf 1777815)) (lf 141303956250849)) (node (node (lf 81000834017446539126980612) (lf 1080947480969068568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115288719529) (lf 1117004865827602490) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 8707908152260916215888) (lf 1925315) (lf 1925315)) (lf 3490121)) (node (node (lf 119309428007049) (lf 11543085086) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670170696942895236) (lf 491532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429720636300764741676) (lf 918823943845543952)) (node (node (lf 101716168335497) (lf 8855337967672552390696) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434573) (lf 101166881374256) (lf 62127843434573) (lf 62127843434573)) (lf 16712114389) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 7600833256674315042832) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446929) (lf 14227767354) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272277) (lf 7674674290458467172394) (lf 15101272277) (lf 15101272277)) (lf 3457297)) (node (node (lf 13825597574) (lf 83566776401944) (lf 13825597574) (lf 13825597574)) (node (lf 34638710399019) (lf 8855355999663247949896) (lf 34638710399019) (lf 34638710399019)) (lf 15638241477) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 475166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 936845484885409804) (lf 57729259970569) (lf 57729259970569)) (lf 16175194343) (lf 878307490654584856)) (node (node (lf 90068884532267570048622626) (lf 136350985551916) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192721) (lf 130854232637496) (lf 62128917192721) (lf 62128917192721)) (lf 66528306077753) (lf 15033172035))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (node (lf 12215279778) (lf 136352864600136) (lf 12215279778) (lf 12215279778)) (node (lf 12765696389844770111562) (lf 140749300006960) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3227941)) (node (node (lf 114910844559497) (lf 123155503644696) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576082975) (lf 140746615259144) (lf 34638576082975) (lf 34638576082975)) (lf 16040911015) (lf 3375473)) (node (node (lf 1035927981128999074) (lf 927847081589604382) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 17181032462) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13577312605488510992464) (lf 13086703646)) (node (node (lf 33538393350181) (lf 12885426222) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579089) (lf 134154378182736) (lf 132505178579089) (lf 132505178579089)) (lf 9445854497302812229816) (lf 1008913531800387648))) (node (node (node (lf 92918464454789) (lf 8265042144118633463824) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802102669479) (lf 900819985864540214) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181712592) (lf 936849882932019256) (lf 17181712592) (lf 17181712592)) (lf 3244349)) (node (node (lf 2080563207) (lf 8855337958876459368472) (lf 2080563207) (lf 2080563207)) (node (lf 140750441922736) (lf 8560036922513145774088) (lf 140750441922736) (lf 140750441922736)) (lf 136905372803241) (lf 3539321)) (node (node (lf 26940786647049) (lf 11274764328) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 17181212708) (lf 1695823) (lf 1695823)) (lf 141303419314353) (lf 1008913530189774888)) (node (node (lf 129753983303844) (lf 116553870164014) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308438262711230546) (lf 6789194542823244169252) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140753999085758) (lf 1008922877850550356)))) (node (node (node (node (lf 1597573) (lf 900799095143383056) (lf 1597573) (lf 1597573)) (node (lf 26941189333009) (lf 105565330604086) (lf 26941189333009) (lf 26941189333009)) (node (lf 135254427353238) (lf 1153018272770555942) (lf 135254427353238) (lf 135254427353238)) (lf 3293443)) (node (node (lf 1171471) (lf 7822176175558769311768) (lf 1171471) (lf 1171471)) (node (lf 136901614297257) (lf 1080980466318344250) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 8781713156148537688168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207)) (node (node (lf 1288081174635470862) (lf 927836086473162782) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217785703672605851654) (lf 2097164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177933) (lf 1080971122617221136)) (node (node (lf 97318121808009) (lf 11543101484) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192783) (lf 127555160834096) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447) (lf 12886237248))) (node (node (node (lf 13221798021) (lf 819734300642885648) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766673) (lf 109964048269376) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 140748897353770) (lf 15101272265) (lf 15101272265)) (lf 3408153)) (node (node (lf 44531361898509) (lf 927825091356901400) (lf 44531361898509) (lf 44531361898509)) (node (lf 35738222026797) (lf 9150593979034708475980) (lf 35738222026797) (lf 35738222026797)) (lf 15906676901) (lf 3408225)) (node (node (lf 774711505958748292) (lf 13825064990) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485861384) (lf 129749620326412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080995317913796814) (lf 1008913529116033048)) (node (node (lf 15704875170) (lf 1080958476085575724) (lf 15704875170) (lf 15704875170)) (node (lf 114912858316945) (lf 15570108476) (lf 114912858316945) (lf 114912858316945)) (lf 113643491687329514818043960) (lf 16644333688))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 131955086458956) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 8707908134668730171440) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 114361021636750) (lf 7527091320773662916632) (lf 114361021636750) (lf 114361021636750)) (node (lf 1581121) (lf 96766150443016) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3482023)) (node (node (lf 1384489) (lf 1117002666804314142) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 1153018271159943182) (lf 59928820162629) (lf 59928820162629)) (lf 13577312604388730732592) (lf 112163272884254)) (node (node (lf 59927477755949) (lf 14227767342) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353681) (lf 17181802604) (lf 132506252353681) (lf 132506252353681)) (lf 17248985325) (lf 954873083104755784))) (node (node (node (lf 110512261177481) (lf 8855355968876922372112) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 8560172056890246201400) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 12282159239) (lf 9150503878454858579992) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 7674674271766769500168) (lf 1630403) (lf 1630403)) (lf 9150666052579048063144) (lf 3383707)) (node (node (lf 57727112224777) (lf 113260972589096) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 114360350015526) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679219) (lf 13087637548)) (node (node (lf 61026184060967) (lf 900825483422728238) (lf 61026184060967) (lf 61026184060967)) (node (lf 134154915848388) (lf 8707655926492527198244) (lf 134154915848388) (lf 134154915848388)) (lf 2105569) (lf 1117015865977405536)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 116560447045686) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901717) (lf 8560118003799113007142) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 25840603750411) (lf 774702702684110872) (lf 25840603750411) (lf 25840603750411)) (node (lf 136902151184537) (lf 7822338327135587500096) (lf 136902151184537) (lf 136902151184537)) (lf 7047258149) (lf 3539279)) (node (node (lf 352291) (lf 100059182383134) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 1062939679260966924) (lf 13893165191) (lf 13893165191)) (lf 15906480301) (lf 878296495538143256)) (node (node (lf 101716705222793) (lf 100067101294636) (lf 101716705222793) (lf 101716705222793)) (node (lf 62127843418185) (lf 11945869362) (lf 62127843418185) (lf 62127843418185)) (lf 16712130743) (lf 13690830883))) (node (node (node (lf 4764852231) (lf 918813493921431568) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607913) (lf 123158187999296) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564270233) (lf 1153049059365027882) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 26939175837705) (lf 1116976278525034520) (lf 26939175837705) (lf 26939175837705)) (node (lf 35738356244535) (lf 12751364158) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 16643981342) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 93468018163726) (lf 119311039013061) (lf 119311039013061)) (lf 62129856946225) (lf 107213658325022)) (node (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 127556100358206) (lf 132506252353743) (lf 132506252353743)) (lf 141303956299961) (lf 878307492667850806))) (node (node (node (lf 79791760605864921497911300) (lf 918813493921529872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407757334) (lf 131955220676686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517712) (lf 1153052358302613552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 1745049) (lf 1080947480969297944) (lf 1745049) (lf 1745049)) (node (lf 1441187619047702576) (lf 17180983304) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66527500509225) (lf 3277173)) (node (node (lf 57727112241189) (lf 1117005965339246622) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 8560226076996030562318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419363561) (lf 136352529055774)) (node (node (lf 59926403915789) (lf 100059450884142) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609906966672) (lf 6789149506826970382372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1999084) (lf 1117002671837872200))) (node (node (node (lf 7379454317793767399558) (lf 774702701744472088) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 66524816023607) (lf 954868679756480570) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 8781695115361749106744) (lf 1990885) (lf 1990885)) (lf 3522881)) (node (node (lf 1261056275853262856) (lf 8855392002071987912728) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926681079912863791333380) (lf 1153049057083326472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052578913616040) (lf 878296495001272336)) (node (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 97867943788586) (lf 131405532684431) (lf 131405532684431)) (lf 135256306770098) (lf 13086703662)) (node (node (lf 61026049810471) (lf 1080969471201902638) (lf 61026049810471) (lf 61026049810471)) (node (lf 680007) (lf 1153022670682914852) (lf 680007) (lf 680007)) (lf 17248952545) (lf 83572547584016)))) (node (node (node (node (lf 2483134469) (lf 94567664025616) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 12885426234) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 1153018273038991402) (lf 6510288921) (lf 6510288921)) (lf 3244301)) (node (node (lf 9664848006) (lf 8855211858086892765208) (lf 9664848006) (lf 9664848006)) (node (lf 1116994424628641944) (lf 9150512907644345892928) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7852564517) (lf 3359063)) (node (node (lf 1466531) (lf 112155286683678) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 93462515236876) (lf 57729796874311) (lf 57729796874311)) (lf 62129856897071) (lf 10201096216)) (node (node (lf 8560081976655523119240) (lf 113261241024556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843418129) (lf 12348522552) (lf 62127843418129) (lf 62127843418129)) (lf 2023607) (lf 13826023502))) (node (node (node (lf 13355786375) (lf 9664151568) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564863656) (lf 113263120072776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 761931) (lf 8560118009296671146032) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 10035389090457605750796) (lf 109961363914776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35738356211743) (lf 140750642372676) (lf 35738356211743) (lf 35738356211743)) (lf 7449927719) (lf 3342697)) (node (node (lf 88859811120682653817520134) (lf 109955995090974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 9529950222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722695761) (lf 1335326)) (node (node (lf 59926403964965) (lf 9150593961442522431532) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178579145) (lf 17181474884) (lf 132505178579145) (lf 132505178579145)) (lf 136905641107641) (lf 105564055535674))) (node (node (node (lf 92919001325703) (lf 7527136352371890192400) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457315920) (lf 1153022671622438962) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 8560027915313891016712) (lf 141300197744825) (lf 141300197744825)) (lf 136904835915945) (lf 3408249)) (node (node (lf 31338833174537) (lf 819747494782418984) (lf 31338833174537) (lf 31338833174537)) (node (lf 13960323268) (lf 97867541135396) (lf 13960323268) (lf 13960323268)) (lf 132507057856721) (lf 878301994170105896)) (node (node (lf 130303739125925) (lf 105557411708974) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 6494019616045590200356) (lf 1744981) (lf 1744981)) (lf 16577847487) (lf 1008918479804039244))) (node (node (node (lf 2885804043) (lf 864774695634059288) (lf 2885804043) (lf 2885804043)) (node (lf 35737953443865) (lf 1080973869248479290) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 140753058463804) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 1261056277933662216) (lf 92362064068638) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 125908377215173) (lf 936826793187459084) (lf 125908377215173) (lf 125908377215173)) (lf 16040960235) (lf 878301992559493136)) (node (node (lf 128104447402149) (lf 1008898681950650408) (lf 128104447402149) (lf 128104447402149)) (node (lf 130855776862350) (lf 114360618450986) (lf 130855776862350) (lf 130855776862350)) (lf 16712114419) (lf 116561319460910)) (node (node (lf 91276186993368266130636814) (lf 1008918473160097838) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 974871) (lf 1153051257985663012) (lf 974871) (lf 974871)) (lf 17249018049) (lf 8855121781696298680336))))) (node (node (node (node (node (lf 90119) (lf 819734300642754576) (lf 90119) (lf 90119)) (node (lf 26941189365777) (lf 1080987063388209198) (lf 26941189365777) (lf 26941189365777)) (node (lf 2023623) (lf 792724797909237798) (lf 2023623) (lf 2023623)) (lf 141303956119745)) (node (node (lf 9887797121270329483274) (lf 756688303369289752) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 106115288719513) (lf 954876376337989690) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925283) (lf 8781695128555888640080) (lf 1925283) (lf 1925283)) (lf 3375437)) (node (node (lf 972878684850667656) (lf 819749693805658142) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412670172895966150788) (lf 12751192076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177963) (lf 918841536031588368)) (node (node (lf 128105521160359) (lf 8855355982071061905448) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 11811651632) (lf 53331750412361) (lf 53331750412361)) (lf 16443547861) (lf 13087719478))) (node (node (node (lf 13221568645) (lf 8855211853688846254096) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 15033172026) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564368585) (lf 8560118005998136262698) (lf 14564368585) (lf 14564368585)) (lf 3490065)) (node (node (lf 1187857) (lf 864774695634190360) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 9150503904843137646664) (lf 33539064487979) (lf 33539064487979)) (lf 15638241445) (lf 3391835)) (node (node (lf 10773348921001831055364) (lf 12885426206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 1062946276330831884) (lf 57729796874249) (lf 57729796874249)) (lf 16175194319) (lf 900827138058944536)) (node (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858317001) (lf 17181376568) (lf 114912858317001) (lf 114912858317001)) (lf 13872496543863466164312) (lf 15033983072))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 133053122240674) (lf 113263388508236) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510321749) (lf 8560226095687728234544) (lf 6510321749) (lf 6510321749)) (lf 3260709)) (node (node (lf 96766755192968) (lf 131951596797976) (lf 96766755192968) (lf 96766755192968)) (node (lf 34638307647519) (lf 78074452492296) (lf 34638307647519) (lf 34638307647519)) (lf 16577781927) (lf 3408241)) (node (node (lf 1035920284480454790) (lf 1008911876090232862) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 1153011674090078222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 111225344864161882050265136) (lf 107215269134366)) (node (node (lf 26941055082509) (lf 13422362670) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 17181573200) (lf 132506252353737) (lf 132506252353737)) (lf 9187586568371679461560) (lf 1080971125838446656))) (node (node (node (lf 110511187370117) (lf 8855337954478412857360) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925142) (lf 954863182198292534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589619408) (lf 140749836877880) (lf 140752589619408) (lf 140752589619408)) (lf 3277117)) (node (node (lf 3691241495) (lf 9150485864056349065240) (lf 3691241495) (lf 3691241495)) (node (lf 140750441873584) (lf 1153012773199069192) (lf 140750441873584) (lf 140750441873584)) (lf 132506789159081) (lf 3187075)) (node (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 96768163708966) (lf 61028331806735) (lf 61028331806735)) (lf 141303419117745) (lf 1080971124227833896)) (node (node (lf 129754184655012) (lf 123151745237038) (lf 129754184655012) (lf 129754184655012)) (node (lf 14564368581) (lf 792723698397610020) (lf 14564368581) (lf 14564368581)) (lf 16510730430) (lf 1080980471888609364)))) (node (node (node (node (lf 1335431) (lf 918813493921300496) (lf 1335431) (lf 1335431)) (node (lf 62125695688745) (lf 109963377180726) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 828753594928267302) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 25840603766799) (lf 8855193843688383250456) (lf 25840603766799) (lf 25840603766799)) (node (lf 136901614297241) (lf 1117009263874179130) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315726437) (lf 1153052362329145452) (lf 7315726437) (lf 7315726437)) (lf 3440975)) (node (node (lf 10551960982613777367054) (lf 1080958476085461022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 765702099425329164) (lf 13893181639) (lf 13893181639)) (lf 16175177901) (lf 1116999919636250640)) (node (node (lf 128104984289445) (lf 94561892679724) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412305) (lf 129754184122416) (lf 53331750412305) (lf 53331750412305)) (lf 16712130803) (lf 13087801408))) (node (node (node (lf 1105927) (lf 79168729890832) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 1153025969620500522) (lf 16711950553) (lf 16711950553)) (lf 3424537)) (node (node (lf 26939175854089) (lf 954846689523777560) (lf 26939175854089) (lf 26939175854089)) (node (lf 173726931304492) (lf 9150593980134220103758) (lf 173726931304492) (lf 173726931304492)) (lf 16443547845) (lf 3440993)) (node (node (lf 1026915284316102818) (lf 14227767326) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455614661) (lf 17180360716) (lf 114912455614661) (lf 114912455614661)) (lf 1974385) (lf 1080971123154092056)) (node (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 15838576700) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543862660726840) (lf 16644595832))) (node (node (node (lf 40133852274697) (lf 819734300911386640) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638441930791) (lf 136353133035596) (lf 34638441930791) (lf 34638441930791)) (node (lf 778319) (lf 8781695110963702595632) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 936845489248256136) (lf 900803493190123544) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35738356260913) (lf 9127297032) (lf 35738356260913) (lf 35738356260913)) (lf 66528037642313) (lf 3506545)) (node (node (lf 26940786663461) (lf 927853678659469342) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 8560117990604973473806) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107241) (lf 116561319460894)) (node (node (lf 59926672416781) (lf 15033172014) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855446076609906966728) (lf 17181818990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17181868268) (lf 954873085252239432))) (node (node (node (lf 110512261243017) (lf 8265069165716397735952) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 9150485880549023481910) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 8560226100085774745656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961)) (node (node (lf 100065759912070) (lf 8265069170114444247064) (lf 100065759912070) (lf 100065759912070)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (lf 8855486620552901755048) (lf 878285499884830736)) (node (node (lf 31339370061833) (lf 116559507521576) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 130853024677926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577896691) (lf 1335342)) (node (node (lf 61026184060943) (lf 927847081589604398) (lf 61026184060943) (lf 61026184060943)) (node (lf 729159) (lf 1153018272636338212) (lf 729159) (lf 729159)) (lf 2105537) (lf 1117024662070427760)))) (node (node (node (node (lf 872488965) (lf 7527028265980833103888) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385241) (lf 1153049059096592422) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 43433863667727) (lf 7379472332187444281368) (lf 43433863667727) (lf 43433863667727)) (node (lf 864792845495894168) (lf 8265060184905422045248) (lf 864792845495894168) (lf 864792845495894168)) (lf 7315693637) (lf 3375445)) (node (node (lf 1351843) (lf 3892690974) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 140748494503948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855504637150434525356) (lf 107212584632344)) (node (node (lf 128105521225897) (lf 11543199788) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535388905489) (lf 104465550524466) (lf 44535388905489) (lf 44535388905489)) (lf 2023667) (lf 13691543628))) (node (node (node (lf 9597689991) (lf 1008885487811018768) (lf 9597689991) (lf 9597689991)) (node (lf 132503030800529) (lf 131954281152576) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711884953) (lf 1153051258388316202) (lf 16711884953) (lf 16711884953)) (lf 3359007)) (node (node (lf 44531361882121) (lf 100065759117336) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356244527) (lf 12751462462) (lf 35738356244527) (lf 35738356244527)) (lf 7449944167) (lf 3539297)) (node (node (lf 30239724216359) (lf 100059450884126) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 96766553096206) (lf 128107132035269) (lf 128107132035269)) (lf 62129856913489) (lf 94568939094046)) (node (node (lf 59926672416811) (lf 9150503889449974857772) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573265) (lf 130854635290686) (lf 123709085573265) (lf 123709085573265)) (lf 141303956283625) (lf 954870335600754742))) (node (node (node (lf 84122371432583) (lf 1008885487811117072) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (node (lf 12986944728738600517712) (lf 828760191998033970) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179)) (node (node (lf 14295441541) (lf 1116976278525132824) (lf 14295441541) (lf 14295441541)) (node (lf 1441187619047669808) (lf 6125057697579801018376) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 108807456308923179341512744) (lf 3342709)) (node (node (lf 31339370061863) (lf 94569274638376) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947084) (lf 1153035863346249742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192074449) (lf 11274616867)) (node (node (lf 59927477723149) (lf 864791188308672558) (lf 59927477723149) (lf 59927477723149)) (node (lf 8855446076609906933904) (lf 7674593222366639472676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17181868268) (lf 927853686511222860))) (node (node (node (lf 7379454317793767399556) (lf 83565970964504) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339772715033) (lf 1008911876090232890) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 1153049060304551992) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 1261056277933662230) (lf 9150539907251877609496) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 97926681115941660810297348) (lf 9529573388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925227) (lf 107212047761424)) (node (node (lf 97318121824421) (lf 7084369471799921393704) (lf 97318121824421) (lf 97318121824421)) (node (lf 130855844044998) (lf 11408998442) (lf 130855844044998) (lf 130855844044998)) (lf 2007157) (lf 107215269134382)) (node (node (lf 34637770743823) (lf 1080973869248479278) (lf 34637770743823) (lf 34637770743823)) (node (lf 778311) (lf 1062939679261163556) (lf 778311) (lf 778311)) (lf 17248952513) (lf 7379382255796850196496)))) (node (node (node (node (lf 4630618117) (lf 6715389541134645952528) (lf 4630618117) (lf 4630618117)) (node (lf 35737416572945) (lf 13422362682) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901705) (lf 1153019372550635562) (lf 8120901705) (lf 8120901705)) (lf 3293453)) (node (node (lf 113259362508934) (lf 9150359763266782461976) (lf 113259362508934) (lf 113259362508934)) (node (lf 9150449853405433495704) (lf 8265096213702441074752) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6778560549) (lf 3424599)) (node (node (lf 1351717) (lf 123151745138718) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1062942977795899404) (lf 57729259986953) (lf 57729259986953)) (lf 62129856700463) (lf 13087473688)) (node (node (lf 8560118005452542083208) (lf 116559775957036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192777) (lf 104465953177656) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (node (lf 1080961228892078224) (lf 116561655005256) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1007709) (lf 8707691961886615994416) (lf 1007709) (lf 1007709)) (lf 3490079)) (node (node (lf 10035389090457605750792) (lf 112160387203096) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35738356146207) (lf 639585914816921608) (lf 35738356146207) (lf 35738356146207)) (lf 16040927463) (lf 3309933)) (node (node (lf 100616656707719) (lf 112155286781982) (lf 100616656707719) (lf 100616656707719)) (node (lf 7969930299079227113608) (lf 104463134605326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722695729) (lf 1597470)) (node (node (lf 33538124898317) (lf 9150666019036560490540) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724066449) (lf 127557308317776) (lf 114912724066449) (lf 114912724066449)) (lf 141303956185273) (lf 107215269134394))) (node (node (node (lf 110511187370119) (lf 8855301925681393827856) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589619408) (lf 1153025970157371442) (lf 140752589619408) (lf 140752589619408)) (lf 3424567)) (node (node (lf 2080579607) (lf 7600959361861928157208) (lf 2080579607) (lf 2080579607)) (node (lf 141300197744817) (lf 1153011673687425032) (lf 141300197744817) (lf 141300197744817)) (lf 128108608430249) (lf 3424633)) (node (node (lf 57728185999399) (lf 1008898681950552104) (lf 57728185999399) (lf 57728185999399)) (node (lf 15839396045) (lf 11006345252) (lf 15839396045) (lf 15839396045)) (lf 132507057856689) (lf 92369915953192)) (node (node (lf 130304007577765) (lf 109955995090990) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327403610181) (lf 765702100633337892) (lf 64327403610181) (lf 64327403610181)) (lf 17181884654) (lf 1080976073842098252))) (node (node (node (lf 42334217707533) (lf 900803493189894168) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023593) (lf 1117002666804314170) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 140753326932028) (lf 1892547) (lf 1892547)) (lf 3408201)) (node (node (lf 12416393367) (lf 11274616862) (lf 12416393367) (lf 12416393367)) (node (lf 8412670172896167502018) (lf 11006148620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726059) (lf 107212047859728)) (node (node (lf 101716705222823) (lf 8855301938875533361192) (lf 101716705222823) (lf 101716705222823)) (node (lf 1712209) (lf 129753781469226) (lf 1712209) (lf 1712209)) (lf 136905641320661) (lf 123156241842222)) (node (node (lf 91277957943850287122169870) (lf 1117004865827602478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038938879508502) (lf 6494019617145101828134) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248952545) (lf 756683904920043536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79168729759760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688749) (lf 1117015860944044078) (lf 62125695688749) (lf 62125695688749)) (node (lf 1630359) (lf 7674638259462424887334) (lf 1630359) (lf 1630359)) (lf 3195139)) (node (node (lf 9887797121270128132100) (lf 92369177608216) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136902151184567) (lf 1080977167783411770) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 1153049061915164752) (lf 1990851) (lf 1990851)) (lf 3391821)) (node (node (lf 1288081172555022350) (lf 900814488306286622) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630279) (lf 13959299084) (lf 1630279) (lf 1630279)) (lf 15906726061) (lf 1008895936393117712)) (node (node (lf 128104447402121) (lf 8855446054063609479208) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 104465416306736) (lf 62127843434569) (lf 62127843434569)) (lf 1117027414004498644) (lf 1335354))) (node (node (node (lf 1351813) (lf 9150359758868735950864) (lf 1351813) (lf 1351813)) (node (lf 97318390276241) (lf 16107044922) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711885013) (lf 1153022671085568042) (lf 16711885013) (lf 16711885013)) (lf 3522833)) (node (node (lf 9346855575561) (lf 900803493190025240) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576115755) (lf 8265096218100487585864) (lf 34638576115755) (lf 34638576115755)) (lf 16443613413) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 13422362654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 140749299908620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943823) (lf 918841536568459288)) (node (node (lf 11544125602) (lf 7527091331768779194412) (lf 11544125602) (lf 11544125602)) (node (lf 123709085573325) (lf 12751192124) (lf 123709085573325) (lf 123709085573325)) (lf 13872496543863466164280) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16241811618) (lf 116561923440716) (lf 16241811618) (lf 16241811618)) (node (lf 6510321741) (lf 8707800048277673082928) (lf 6510321741) (lf 6510321741)) (lf 3309861)) (node (node (lf 114358941237384) (lf 136349643374616) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953575607) (lf 6493893499862860808200) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 3441009)) (node (node (lf 8486322021408760414342) (lf 1116998268757737502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 7674611224670521081870) (lf 5302231115) (lf 5302231115)) (lf 13577312605488510795824) (lf 109964249595934)) (node (node (lf 59926672416805) (lf 13690830894) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085524113) (lf 130857453863016) (lf 123709085524113) (lf 123709085524113)) (lf 9445854497302006923448) (lf 918844288233209928))) (node (node (node (lf 92919001391241) (lf 9150485859658302554128) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076626847213796245654) (lf 1008906378532044854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 7674701319752812838968) (lf 843877) (lf 843877)) (lf 3326269)) (node (node (lf 10268893319) (lf 8265060162915189489688) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 6789194527430081380360) (lf 565315) (lf 565315)) (lf 136904835670185) (lf 3219847)) (node (node (lf 31338833158153) (lf 109962437656616) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 11140562982) (lf 61028197556295) (lf 61028197556295)) (lf 9445818463007429755056) (lf 107213926809644)) (node (node (lf 26941189349415) (lf 131948912001070) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443449557) (lf 7674638258362913259556) (lf 16443449557) (lf 16443449557)) (lf 2105593) (lf 1117009268907638868)))) (node (node (node (node (lf 1597575) (lf 1008885487810887696) (lf 1597575) (lf 1597575)) (node (lf 35737416622097) (lf 112162400469046) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510288981) (lf 7010591501604692099110) (lf 6510288981) (lf 6510288981)) (lf 3514795)) (node (node (lf 43432789811215) (lf 94568200896536) (lf 43432789811215) (lf 43432789811215)) (node (lf 106115288604825) (lf 1080987063388209210) (lf 106115288604825) (lf 106115288604825)) (lf 7852597349) (lf 3457359)) (node (node (lf 303139) (lf 1116987273641295902) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 792723697592205324) (lf 15503794375) (lf 15503794375)) (lf 132507057627309) (lf 107212584501272)) (node (node (lf 128105521160357) (lf 927836086473179180) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 130853695766576) (lf 62127843434513) (lf 62127843434513)) (lf 2040055) (lf 13423108168))) (node (node (node (lf 2617319431) (lf 864770297587679248) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833297) (lf 113262583201856) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272217) (lf 1153029268155433002) (lf 15101272217) (lf 15101272217)) (lf 3473689)) (node (node (lf 44531361898505) (lf 1008889885857529880) (lf 44531361898505) (lf 44531361898505)) (node (lf 173727132655660) (lf 11811840048) (lf 173727132655660) (lf 173727132655660)) (lf 16443547813) (lf 3473761)) (node (node (lf 8412490009117514285188) (lf 15033171998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 140753058463756) (lf 128106595147973) (lf 128106595147973)) (lf 62129856946281) (lf 1116982327987077144)) (node (node (lf 26941055131685) (lf 8855337969871575646252) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 2097212) (lf 132505178595529) (lf 132505178595529)) (lf 13872496542763149099064) (lf 100066497347638))) (node (node (node (lf 40134926082057) (lf 8855256889685120040976) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680295) (lf 116562057658446) (lf 34638307680295) (lf 34638307680295)) (node (lf 778271) (lf 1153049059767681072) (lf 778271) (lf 778271)) (lf 3227943)) (node (node (lf 114361021636744) (lf 918817891968040984) (lf 114361021636744) (lf 114361021636744)) (node (lf 35738222010417) (lf 104462731952136) (lf 35738222010417) (lf 35738222010417)) (lf 66528037642281) (lf 3539313)) (node (node (lf 31338833174565) (lf 1008918473160097822) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 1153022669206519822) (lf 59928820162573) (lf 59928820162573)) (lf 132507192107217) (lf 123158389325854)) (node (node (lf 33538124849165) (lf 16107044910) (lf 33538124849165) (lf 33538124849165)) (node (lf 8265082710607389065360) (lf 17181868148) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2097396) (lf 1008916280780783688))) (node (node (node (lf 6198790635083801870468) (lf 8855391997673941401616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737953558569) (lf 8265060179407863906358) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 9002947957855609290808) (lf 1892581) (lf 1892581)) (lf 3473729)) (node (node (lf 1253401) (lf 8855364980474223640600) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1153022668803866632) (lf 46734412161093) (lf 46734412161093)) (lf 9150634525732254580904) (lf 89619861585936)) (node (node (lf 57728186064937) (lf 123156577386536) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 17181229094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515) (lf 1597486)) (node (node (lf 34637770743847) (lf 954868679756480558) (lf 34637770743847) (lf 34637770743847)) (node (lf 974937) (lf 7674674287159932289060) (lf 974937) (lf 974937)) (lf 17249018097) (lf 6346364587667236257808)))) (node (node (node (node (lf 2483101701) (lf 8855193839290336739344) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288969) (lf 1153052357631524902) (lf 6510288969) (lf 6510288969)) (lf 3227913)) (node (node (lf 81605370723237347941498886) (lf 7527046284777389129752) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1116998273120780456) (lf 8855355995265201438784) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7315693605) (lf 3391829)) (node (node (lf 1368227) (lf 105557411610654) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 828753594659684364) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 10200834072)) (node (node (lf 128104984289417) (lf 105564659515436) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 114361155321906) (lf 62128917192781) (lf 62128917192781)) (lf 16577880247) (lf 13690830915))) (node (node (node (lf 10134560903) (lf 1080943082922688528) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607889) (lf 136352327729216) (lf 132504104607889) (lf 132504104607889)) (node (lf 9150593986187708924056) (lf 7010591507102250238000) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3408159)) (node (node (lf 44533509398541) (lf 10201022488) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738356244511) (lf 2097235) (lf 35738356244511) (lf 35738356244511)) (lf 7047274567) (lf 3309923)) (node (node (lf 88858040197222780681601030) (lf 864791188308672542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 97866064740366) (lf 114912455598217) (lf 114912455598217)) (lf 62129856913457) (lf 107213926793246)) (node (node (lf 33538124898341) (lf 8855392013067104190508) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178595473) (lf 17181425726) (lf 132505178595473) (lf 132505178595473)) (lf 141303956283577) (lf 1008913531129298998))) (node (node (node (lf 92918464454791) (lf 1080943082922786832) (lf 92918464454791) (lf 92918464454791)) (node (lf 101717107957911) (lf 131955623329876) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348696) (lf 7010591508201761865778) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309867)) (node (node (lf 1745029) (lf 7600923333064909127704) (lf 1745029) (lf 1745029)) (node (lf 1441187618913452080) (lf 6493992579054663139336) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 136905372803303) (lf 3252619)) (node (node (lf 26940786663433) (lf 9150359772062875484200) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 1153049057485979662) (lf 130306155323589) (lf 130306155323589)) (lf 132507192074417) (lf 11275624488)) (node (node (lf 97318390292645) (lf 900819985864507438) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609772716176) (lf 8560036937906308562980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17249001663) (lf 954875282128011340))) (node (node (node (lf 1006739467) (lf 10200793112) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136297) (lf 927851479636181050) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 8781713129760258621496) (lf 1876131) (lf 1876131)) (lf 3227973)) (node (node (lf 10330573028832560988168) (lf 8855446045267516456984) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 792711602964119564) (lf 117111747322053) (lf 117111747322053)) (lf 7315742763) (lf 10939924496)) (node (node (lf 101716168335525) (lf 8264961092519480180776) (lf 101716168335525) (lf 101716168335525)) (node (lf 114363102445710) (lf 104465013653546) (lf 114363102445710) (lf 114363102445710)) (lf 66528306159701) (lf 109964249595950)) (node (node (lf 61026049810447) (lf 1117002666804314158) (lf 61026049810447) (lf 61026049810447)) (node (lf 974919) (lf 140748494700580) (lf 974919) (lf 974919)) (lf 17248821441) (lf 7526956208386795044880)))) (node (node (node (node (lf 4630814725) (lf 7379472327789397770256) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 13690830906) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973286937) (lf 7010591503803715354666) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 113259362508934) (lf 10200924184) (lf 113259362508934) (lf 113259362508934)) (node (lf 1116998273120665752) (lf 9150593972437638709312) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 15906709733) (lf 3473751)) (node (node (lf 10773096719422698307588) (lf 136347495284766) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 140748897206284) (lf 57729796874309) (lf 57729796874309)) (lf 13503521126143666995246) (lf 878301993096364056)) (node (node (lf 8560118009301034123400) (lf 123156845821996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750363153) (lf 114361557975096) (lf 53331750363153) (lf 53331750363153)) (lf 2039929) (lf 14228676692))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564863632) (lf 123158724870216) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 680011) (lf 8781478938181588418608) (lf 680011) (lf 680011)) (lf 3522847)) (node (node (lf 97316511015049) (lf 113259898847256) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576148527) (lf 9126903816) (lf 34638576148527) (lf 34638576148527)) (lf 15638257831) (lf 3285391)) (node (node (lf 127005875314855) (lf 123151745237022) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560226109437932765320) (lf 114358739402766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722499121) (lf 100066497314846)) (node (node (lf 59927477723179) (lf 12214255662) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353741) (lf 129756331606096) (lf 132506252353741) (lf 132506252353741)) (lf 9445854497302812360920) (lf 123156241842234))) (node (node (node (lf 110512261111943) (lf 9150449830861283524624) (lf 110512261111943) (lf 110512261111943)) (node (lf 135802505339063) (lf 136355548954736) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101264080) (lf 1153035865762168882) (lf 15101264080) (lf 15101264080)) (lf 3506487)) (node (node (lf 3691192343) (lf 7822320290746845429784) (lf 3691192343) (lf 3691192343)) (node (lf 141300197695665) (lf 6494001586253917896712) (lf 141300197695665) (lf 141300197695665)) (lf 136904835899561) (lf 3449251)) (node (node (lf 57727112241161) (lf 1080956277062221864) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839371460) (lf 104464611000356) (lf 15839371460) (lf 15839371460)) (lf 141303419347153) (lf 900827139132686376)) (node (node (lf 96768634470564) (lf 112155286781998) (lf 96768634470564) (lf 96768634470564)) (node (lf 102762974726248130400632900) (lf 8707628904894762926116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17181884606) (lf 1117004870861127756))) (node (node (node (lf 9887652990688889487364) (lf 918817891967811608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023577) (lf 1008918473160097850) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515)) (lf 3424585)) (node (node (lf 12416393353) (lf 92362869375006) (lf 12416393353) (lf 12416393353)) (node (lf 7822338331541218279556) (lf 11408850956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943787) (lf 878307490117713936)) (node (node (lf 97318121824393) (lf 7527172394363048755240) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523156041) (lf 17181261866) (lf 44535523156041) (lf 44535523156041)) (lf 16443662549) (lf 131954482479150)) (node (node (lf 1450033) (lf 1008919572671741998) (lf 1450033) (lf 1450033)) (node (lf 1777863) (lf 6789167522324991524902) (lf 1777863) (lf 1777863)) (lf 17248952513) (lf 774698303697960976))))))
set_option maxRecDepth 524288 in
private def p19754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2a326c1130c99331e08c8cc69963046465842fd85d20bf2181c2e9060504be08a812e828f045c0a34149822e05220d3c119034d051608b81448287045c0a14141822e050217fc2e905fd0c061748300862b0bac18a41ab823206aa0d4c1190351090e08d8242995703a46554da78856369a6b1c2c71ac516562ca857288d3045c2344cb3885632ca6d9c2b11b4136c618683b10685324e06f841b089603e469b8c929a27037468945bf89c216fa6d7c47b09d50bee2c282fa9a0b16646824dad8b0a15fc68c4dab8a0a354a6d4c2ed0679369e1dc845e8cfb19f419344578896115a6d2c4210502013c26980f919e616b26d1c3a706b1368622780dd02111b26336866f0dbe1b2c36e86c90b5a15246cfc5890a2e17726cec39d0a91366e1f88d868cff1b7c33f4d999a6e03c26cbc5fd08c1365667d85ac9b27164c14685c69b2314942ee85e10b360b226c7c58b0b59363628085d09b17082c09a8b6487c30f641f04d89885e118266dc095133518d666d86349abf113c6af4d87889e0b54335866d0dd61b7c31a86dd021236161fd85ac9b07133c26989ae9b03152c6bfc6dd0dbe1b1a6bec6350dd61b642d64d7b8b0626726bcc5e70c17163c2e14007800e1a9c3054cd38232334a64cc0dd01e91a060b98adc8ceb113c1628c988c5f1a0431746278cea189a344c6eb0d11336e37586c281f7046466d40f181f60fc40784d778bfa352a6bac62d0cd90b5e35a867305ad35ce36586c89ae3142c2e64d6f899e16b217dc2fb07d535b62f38d6b8b1e177a32cc6cb0cb135a615b80dd05a21b9434b4d65884235926b3c4cd0651359607a8cf30b51358e2cd8d618bda177a6afc1091abb1b9416a4d5b86e202826acc0691971355e2ff823705c935561ec82ef07bd196e375865a8d371bac34d83fc9aa716542cc848a9aa3345416a4d4f8b9e35362ba85a89a970f1422ec42b08b919ce33a86729a930a5c5d2468f8d961a3a6a3c50b07860d726a2c04d01f10f2e1e584629a8718042304d418bd6118269fc41d1a7b13342d64453882e0e742294d1f809a03ca358c66b0ce21bac35986350d62347c084463f8cea18fa69dc3c108bd197636f865c9a7303d469bc6ad0c5b1b7c3164d358b221634245462b8cd61bac3154d338a4a0dd2698c0df0582344a697c44b08aa1aa437580dd058618aa68bcd170c69344e20d844b1a46042231ec63d1a260b4a696c2f707d534ae1d5835a9a53039434b4d2784762e0a692c6b30d61348e65680f49a43037434b40758622102a039c073001201d268fc3f108ad347610882d49a3717bc2c7857b0b02177468cc5210a46122a68bc6eb0d5118ae31a8108882b10541ec862a9a2b1ac4689c6b30ce1344621884e10b8d181621686049a1f142c2e84d0d81a2004234bc44f056e0422302c60508c119f634b86e90cf91a6636f86989a170f6420783e31a1332dc64e462b87c603d434b86e90c55341e34b86e90c6d33f62168cfc9a0b12f42ee4d03811e02f2680c57b0b02122a67fc6b30c7933f62fc846099f71ac435986e08dcb18d4375866a8247007c091464b84fe108407c461380a6192c3728612898f131c262840a99eb166c2ef46d5822e1b54131840b098e33d236ac11702860a5c2c886d499f3121423c8039028933ce37086318d6618c2674c49f09d51b4625084ea8c871b4432146558862102a123c11b048d193627c81f700f60692234c4bf030233a2233c03103e2043c234813908ce11ac0908cf319ed11a6087864b0c9a1b9437386410caa04842348cf68d7f00f420546658d7e199267bc07b03e2069267ac045028933ce32986408cf31a9c33c4cf199c61902093c10f024d32f61888010810f01e4043424582360912648c42508151b56263840a8c1b00a465e45c98c1a1b522e0c5c108021722303c607000d1b4636b86628d731b4437386b88c67045464846118c2218ca098c115094a04c2677c4ab19db0454098430585d20c12675c4bd09d51b4e35f86d299d300fc0a24ce7828611e40d54ce5895e04b608a812c99c71b943254ce1822a00ac25881308c9f12f42da84ea8c131824327437385d601041b984c10629068e27b81a299bf03ac1344cdd8c9a1b9c32a4cdb89fa06a2099c11502653366174802b09620c0235ec115094a04b2329c6e50ca5140e28180870d7a1876353861c99af186c33bc6d70ced091e2b78246825704540954cd58dae190a669c4ff03513346089803103e204e2667c621199b1bac31a4ccb8952173213bc27705022322664c11b048d255e4ab84d11361331e27e81aa998b0b5436e86df0cd926360d882a513191a063658680998710ac1e3845e89e7249c49984cd126113c6279846f09e13306111820f116132fe0ac814d15b50d16216860308c10cfe1a283ff067d32f617483e9095a0c1265dc115096204ca65cc433020932de35586918dd21a5a307c60f0d2132d621583ad196a176422e4cb5875a0de6186837899670ee422e4cb189fe06aa657c44f0842037413f810d01f232b631a86eb0c5132ae1468435020932a625084e8994f141c288848a994b01b41a04ca38f5a1eac2454ca1884209e42d44c9f8576326264ec44b081e111422b4c9b918e28dc1388a18993303940844c9788960e8c20d845a992b111c22583991927106c2294c91804e04ca647c10f0245) (ReplayFast.packedGroup 6 0xcae21084cd009a03e4317832a8f47023c184869d087e0daa33dce130617108c6a141e9884203d20c1c58b1ac900ce01989cc824b329c2e8403380660a3c4618283142a0a4452e842104da211c06f892f1a46387a019c283142a00cc162892e80672ac45578231051e230c1418a1501be0a4452e858b08421e8c136814b170e2acc55a892f03d2094c5b4865f02ee06140c18cff0cf62d7c5d98acf021a00cc00b8493024a12dc18e8095061619220f4c1eb03d22ed459e810d06e218ec528868f1d260d1c7484ab1851e230c1418a15052229742c5842104da0b6c4978a251bc218e43438d4e955f0a0c50a892f058a2abc14788c30506285406f829114ba162c210826d01ea18a4666865b021a07a41294aaf84620a3c461829114ba0a0c50a80cf17122abc55880df0b161084024819900d637145c58a3f0c520c6c34d4b6d83d22db2749c37d14920f0c1de8a5b147e1474266830906de39b43464e9186fa0db41b5851d0612296c1e48a3e8dbb36ac36e43fd86d61a3c1fe4e8f80d63a361de80ce9d17084c5c84e898a5e0db2743c41b08ad3a165c08b851c470a945b84db59c4636d2741c929070224aa740c23105c539fe240858697b701ac5ed4e7d8792033a73dc5130ba139e61b883d29cef0d1c1b64e758a1a1742739c0df01ba2482738c3b508c5382670485ac9cdf10ac1e384649cdb1a1c2d64e6b8782118a734c5d10b9e129c2c38e6789021452715ce2b021939963008e3a9cc703946918db49cc313344624e5f834e2c6272eccd50c35396e0ef8cc703c930661a3868906d92f6e27283c9067d2c665ed8e5d1cb630640e78b189cbb06bc0e281c31635396e0db81b916412f6e72d8be5161e06f45ed4e5b9cb62c340e48bdc9cb706cc0d88b109cb3002406c4e57804e395625781329c9b273c51381a11341384e72682911caa0b7c6b0ce151ac217442b68e129cab39342f682e29ca703746918da09ca300a41824e2d894238b2726c2d905b60a441418e4d0012008401480270b9e1744253858708f612042b68149035617740cd81df0a9a14542958ca9074a0d6a321c1b70386306a090c121055f190c1574e4f8426151a726c28f01b1105622484149c97037c07a4e49974e0b6c5d74e4785de0f82722c5a91c8733ec22a4e4188421a1c31685ad07f603d271fc3b308c5359606f8d649c7b0efc2314e3b8856118257ac32317752b1657a8ac501662cd271cc30d075e0d0a71bc3a308b138d615d80e50c560b4265cc06d051203a465c4e339a2e389a718c50b06b138be3568c9c89c310c4270833a9c5b127c2ea40bd842602f2715cdd106dd38a670d84569c4f111422a4e25999a37844ca4e239a2e3272710c213011a02f270fc2c51c3b02340864e1b858238663548ccd1b69385e161810a9c2b17b42e74e13894e161a305c5f10c151b0602586c09c2314a4293848a9c1f12a41804e0b8bba177c28b82b11c160dba706c51d0a8d380e343867f0d3a16b419480db04da380a705c6930c7e042a704c67b0dc137966f286a49c0f18fc3714e058a1614241804e0380920412700c0e9020937fe18683749b5714246d545678a160f0c2b34dfd86121b5a6fdc445081e0e441778db69bf334ac6fbc30309520d726fac5010a9537ce68b84549be3179c6f7c58f0bb9137e26f848a9bdb12c41824deb977a2dac0a98b609bd310240824de78d1e1aba6f2c3f906d5378e1c086d69bc30b046da4ddf81ce00426eec4fb0a2937263168dc89bb70c240478dc90cfe0ca26ecc57507bd375e04781069bab02445a54dd38bbe17741588517021a0db46e8c68f0c7501d601e80749b9f0fec2d44dcd884611926e5cdc519e6363a6e4c639020d371e6e28cf31941363e13c8d8e9b8b037c13c80f89b8703ac0084dc1885a180c2324dbf999a1aa422b4dbd846a033c6ddc05700c600426dcc6a9199a1a926dbc3e10d221aac22a467d88920bbc33e83e09b530da42a1860f8c1e1b32697c41b08b5342e28e836e99ef10b422f4ce7868e0daa65bc493191d11b622a8cb707c5001e003846c99bf17ac67a43078c6e18e4348869d07c20c1c6d44cbf827a337a65dc5751941324e0158cba8dd733ec22d46e9999a1b9e354845a8dbf14942ee46dd9b5a177236bc34706d11b2e20285c48c2b164c2e246078c0e1852360c27519251aee01d840a8d0b0d4c1b486890d09041e22681068c57112c31546b188961ac235bc41b1a5d1ace2228d0a8247127409146a78232339a088c11119ed09de13e82768347055c65f41138226068a085c44f021504de088813688b7112c22d4139822204e20d2c11303490bce17382f285eb0b9c17a4121821e04821b5c44d06d50f8e1ec83e287bf0f641ef445988961162352c44f020d0436227810c86df11341b74369889a0da21b6c44d06d904960878124823f043c08f467b8d6619ea312c6b30c491a0e35986828c2f1b5c30b46078dce181a311c6cb0c451a7636f869c8d0f1b7c36e44438dd2110a334c6e90d0d19863758660861719a418546a38cd21b0234fc6690d75187e353861e88db1adc23644438d4a110a1fec69f07f91a8635183fc8d3b1a741fe467b8d420ff2185c67b061504ee088813a88a7112c2294db581ca0426227810888ab112c22a4d2d884a34b2650c58b1941327e2278c9e9b2710d46c943cb8bfa)) (q (ReplayFast.packedGroup 6 0x1c925ebc4471a992b8e69687e88c630f2475941a38c6230240d18bd702c62b8a75ac2e905d610cc1a045b185d616ec2d8840a9d5b08cc271819e994b08ac172411d823a2aec0e88b1c8fab10cc17482eb09ca32923e4c59b1d590ea61d48e3089c30df42708e310faa0e041c887c88fab1f541c287c69c630ba47184eb385d20bac0348433067934ce1758d32981318c45748be902a23022270c2e905d61382758cd2b05ca08ac28a4eaf886a0bac2c98ead81d2102a665cccb02113aae0ec85149d5309fc0f44ea78bde37ba752c3e90605137e26d84de931f10bc6a048199032263c04688229033025404788189d4718ac16a4ea1823206a4241801085af0b5c64e4e9f86ca23ba74ec4bf02853a6e25f825b02853a662528191004604ba01cc18700713a5e00d80771cc6049a01cc4bf0072051a74ac4c302853a4e01f81409d2300e40a04e8980723a0e25f81449ce70c5c1e64e638c8e187403f4e45805e3652721c17f007238e6261814483eb07d403d81a49c6700bc09d4e29814a0282713c4b509a936f601c80109b63182409c4d95897604e26c7c40f1c4d360e01f80a299af0b0c6204ae7886a171a0b2c16502d62b9a040c01d05e6335c0404d6589fa07640d44d618036323a6a7c42f1a753106047838d0dd2042a3ebc7d90fae0042614c4270b060faa609c41708b52f961f683f908aa345c0844bdf96422f940e98c408673009425183390601260626784cd13012ed65da8bf117ae056c56d4bb5976a053c0b38ae2976b2bb40a88c12956b106455a845a965b35cc3574ab5956a1aba171c5ed046e0b8a593c31709d12c7e25484ad0ba92b7e4b884cd12cd18c6318816502b205c456a46318c6205ac0a98ade937b26f458f8c428c6318c456b4b1f97da073c59349bd937a2fdc0e28b2c937b070c0e48b1492af25546c1895713792c6e58d8be1163e073c6154b1b963606f40db8b1496372ed45fb4abb97be2aec58d81bb16212aee0e08aba97bf2cac5fa81b918512c7658e81bd039e2f7a58ecb1d036e2c4a6a6c419072e39123d7c7af0f62354a63dcc7b1a7330cc0db8bf89a6315346744d2d8fd613343e74c2d854a30b2691c7e11a461f441cb87c69a470e741c887dc8fc31fa43e783870fc111b6207846c9997103c7194bdd8bda35b46b08d6301a61fdc1704bd1874e11925dacb2d037230aa5c3ce2d09d52bf657f81b715f92aee0e98bdc955f384c14d47f780660a6a1fec2c107f91e8e2c28ccb07d519ee0d08b7e8c67390c2d6463182be2f42279c419099e365422b444b937e09e444f443f895618ca1f2c4ab02590ede211846086a70d4c1cc83a311d10d4e3fd83970fed00ce14780330f4621da141c5090b0a17320c1c36d01ef10ec22a40338f460a0c490863105d219ec019841b0f46384c148828304da037c499873b0306200c1f286ad0d0e363c07b82f709e60f0c6de40f78f460a44499867b0066106c31880df04da0a0c709818310060f9435686871b1e132c35586690d521a2411882ed1252111c07b8927176a01ac6d8892b1d060d1c1a980cf018a0f240458e89126103de33d80330f4624a41488933083618c406f826d0506384c0c1880307ca1ab43438d8f0c5a1aa43448231170e112c18b839109e603dc024831d0d3610fc06780c5076e022c1b5892a87fb0afc48843e584620a0c14887a3170e1cec174867b0066384c06b83e5155e0bdc493801100ae0ff2557c929088e11541c883971d06249c55789308c6319ec01987a31c260a44141826d0c62060e4998183124118c63d1863110051b8622384548c630a0c70987a31242037c1188abb07d615d406b867b0066106c148826d1266162c65086e11a4a18c407b80490e7a1cec00883fd124e3a345ed8929126232ee223839708a92aee3d1829112660a0c3d189211006162c06f8e13084a19ec019841b0f46112c148826d04622ed439e873b01ae004402b83fd0d5a1a1c6c784f30bea2aea1fec44b018a033c045809906fa24ac22a8309087210ec1fe4abb8b16037c343862d1b1e03dc191831d15761a725dac425124d2e2e0568b4283072e2c0c189269717106c1cf804d08b634dc6e2418381be060c5af89290d5a32525c3c9330b1624825b4c47d090614aa557c4e500d638e23d1c7a30bda19ec0198aaf08322da42238b8b08ae2e1c3564b8b8cf600cc22387a3155e10641478e29116d2da670987a30bda2abc33d8033051e09b45b488bd1a1e22dc462858b08323784375863911761a1c6a68d2c96d31e8c557858b0bda19ec0198e1304da2da43758b8b170e18e433a89c7030628725c5cde10c722e1e3438cbb0b9d2da633d80330f4609b45b48d31144d2da62f68d0f0cf600cc3d1826d1a62287a36ec5d10dba173a3d1c5ed155e19ec0198e13051e0a0c13688b51ce62da45068b870f46283a5c3c4470f061e1450485cf0ba226fc36e86b7072e285a5b4c67b00660a3c14188b51ce617b4557841916d218e4356845b073e042441c82b11d012da61478283116a09b45af47a38f061e1420c81e90c5a1ab43d1837d08b52d7e31681e88dd710641ce86eb1a79060e696857503052ad66b98546956734e422d4ab185ee0cf2557c67b00660a4414788c705062864136841b1cc60b144e847a381ae109417b801100be0c4419e462f8c761a3c31c844f0f45) (ReplayFast.packedGroup 6 0x17ac6e6837d01ba20f46798a2a9cdb28d46d48a2e9cd3150c734883c8a8717ac2108cc3079639c4230846308020df42ee8517146a363451783470a861334515432b85de0caa734c0dd011e1a945afcb5f0c71264613f80dd0576264433682d49ccf20ec54589c09c7f0af44164ded857a279a667cccf017536a62f98e3e9aff166c2ee4cf3865633cc17685751d7d33ce210804d099a03e467985a6990f33346408da0835f06bc5fb4c8194360b0c4e14c718b1609cc2d44c2f893e13a258fc21f099e366a4c8c62d1d5121be15b886e930f084410d899092bb261c502821f12b9261e1048211130d26de4db80108dbb17a436e4a8b841e3572431c8631449299e26683930a91218e43180731466230c13f80dd1ad2357c4cf8a0314b608444e64a038bd239d24fac383012a3b9a4dbcdc3027a015c04c8313008d260e30685d293030e0c04a810d1ba23b9a469c5d10b9e15fc65346c780d60d0a2a1c5431b521b1c1fb8e6c911b169c6bf854290df0aec533486380e619ee33d82bd056e279233dca75058627c21e8cdc31e3501ce039842f07a1051e26381468adb11d423e84e887a301cc06880d30bda0b2c1a4859f0cf6213c70a85d1094e161c23d84890902121c2b68e670bba0f44091852b1e0a34341898f1501ce102c219898107ae218c643467b80e603440698d630bda167c70a85d1094e1434099858708f615b42ee85510a9a0b9414780ff02863bfa293c035013501ce78f807318e10f46709822505c901ce039859f0cf63c842968d4308560d24300846307a210042cf8f270a4e13c47848bc88a4f0d2429682251c2a17442ee84a70a4e1452432c02b1bd919ee039852d0692167c791822b0c0239a2119c02905fd01ce1a4859f1e4601cc6a1860108562c7c11988f311c60bbc4468225113622c40d38c2f11a508ce30089b680e73c8c1a48d430c0210ac58f82330cf601cc4db88651e56260c569486590de21947948816936f118c2b085d08cf718041a4859f046e08ac734423386922c7c1198225034e26dc53d89af0cf627d24dbcbbb16fe0bbc5458a03034226da617c1a1185d223644684f119013cae0258ad29e530bbc0278af09e473c8c7934b1f963e0bf2793c60105c92e1e6828b869e4b0b645ee4f238b3e3c866b18aae8b3b009c67645978b3a165c6534f1f861631c278ec1410286010c263462981ba03d43148db3999a36ca613c2a5184d31c66b18c711186108406e80f50c5233346d98bdc9e370c446484e6788e6399a78ccca11c0e378278bc52d1e113c561158ec71e27331c0ef4f11804e03625c5cad317162e42787c08f06d53c3601a806e9e13133c56f4cf5858e33d263bc847044225ba638cf09118530f661e8c710a6e31da431c39310c53c2e06e8dd690c70e6c4314f0984f22852553c413083a2a9a370c3810dc13c1e2558132827f04fc0cf4f05895e33b2781cc2b1836070c5f04f0186260dea77fc1a312dd3bf61ca83091dc53bee22384569df30b0c6d04ef783622dfa77ac5250bba36ac2e84e1d81ba3872705c08f1c15213e4278a34994b12a47284983902e01344c149d984f23262427cd631262296c223841908ae1aa43568ccd0d0e17b470a8bdd0aea0ac442789d90b520fec08449d98ba209b41728ca51aca39345bf484f909e03946f0810d13ce023442b484f93b2213c779c08d02150aa60d082a89d0f111c7434ef1918a09e450b4d379a6e3a1a777c5010aea174a776c27f11753bae16a866b199a042a774c51d1dce183c2a34ee78a3a39da772c0090135357604682bd1aba04326cfc66d0cde1a1c6b985a91b3e151a6cdc2b71b363b82771c347011e1a946e3cdd106d536066c085ac8dc70aec06e827f1b8e328436c86e3199a19cc08680ad05a935a61558d689dc30adc6af4cad81ae0042325c2b701ba3684656864a9dbf0adc155863c9dbb17ac2ef4edb85d6102a76cc31307993b5e073804699030bbc2698c809d87046c08b82669d6b01a47618eb498f30d0c19e8c5f89460c12618cc3118be0a9463c4d979b2e0f4422f45af9cee183c2a445a78b4e0fbc2d74ed581d2019c3a0c28902091cfe39f8741002139fe2388e7e9d5b10ac1d6845e9d5711247234e7d80d639f23d7c59b0f5d371e2108dc69a7b105c69e4dcb8842372a33ec4110cf916ae21085aa9d4b0a4475644fd89fa3aaa327c4a10c9d05960b4816488db11142364e1f81ca387a6e2c4211b8934c62568ea4824712f4698410f821e048a6dbc40f088a36da217c42f1a850bee21282fa8c7b18f40854ed388a60e743578d730a953b461c2830906d100ee01d833106291a161a386848b57162c13c85aa817b013405e4ecf85d63b3621a8ecb8b1e102a764ceb10016036418582e91d62355c24184750bda2f7465285d10f4a0ac428a835b06fa1c7439e86e99b42106c3744eb98bda1742758cd5705d2034c241848708ea38542c385fb0ba23ac475c4ec784560792762c79f0f321e946fd87909d8711f423a84ef0c6213aa760c2e907860d6a6d1c2e91b453afe21183ea9d7b0ba4175847d08ea10ac1e3833b067a01ac2754ebb8526163c2f88ae69d670ef47594eb98b1e17c46044eb7852610d43054d4d85d20d7a641cc83188a14cc6424ca388ea121c241847d194534b61de835a825f062c0974c0996d21772392c731099a))) (q (q (ReplayFast.packedGroup 6 0x1a5a066c8bb13c222dc20c837904fa227c44388e1118a08440668c9d08ae116c4608447071622f469588be819b01ac15b86a90d6a3334339810b05a6022c04a82ab117e223c1d8822701992e761e48d9686f30adc20c859f1bb2393c335866d0ce218ac66686871a4a0fec085845b0b5a022c1be8379053e01ac063437986fa022c5d28b9d0bb22e8c1bc85351d3d393e15b82d5118a38fe108889e9c7b2f1471ac5d917613826267821f0a91278645d827f083227846fec2b71ca537d60138f0493c309fc20c859f1bb2278415e8e5293c310646fa845b193a3a1c4f3838b13be278c4f08d2b85ee34aa6fac27f083237d26ecc5e9174a0a7c470c2351cf922ee45d88e11dda37f46ec86389bfb037434b8a1c9bef0af468e4df58d5a37663168c989b9f17a46b848e1883210844704cb58612025428e8cb48d4b1a4c31f86a49b9b27d44e14d9f80e62a5a543c42104f2162c70446c7880a100427286c694f70e0404a8e7694ef29dc1ce8385150d29de53b838b14f5365e11a80ce87230e445154d0b8612342a1adc3bd05ee0d6a643cc870d511afe02086be9a77369c69d83c10846033c0318df706b5360615d80e51abd1ae62bc86b909a9333e667810a90df21bc1648bb699e70eac1ae4ce784320b4a660c49d024d1fee1bf8dfc8c7b0af404a82110c791fc666087f104221fea551c2f7084a1ebc02c833c92ff25fc55184d3130925fe26784cd12fd31c64b3883f1dda10a476a465f8422083c42443d181ae0f4465642518b160394128865f19fe327a446c2d10cda223431546d998e21b64662cccd193d32d62a4860f06dd31e615e82111abd17ce2f98e3c969f0fc46e74af1857a270252acb9115a6058c5b1488d87e222324bbc2bd114523ce1398a12916309cc13f88b4915709f410e82d491430e0467346db84e638d21f1c2b7057628221cac27d12d90cae177839480e701cc4c7832a872b104c22483de80e70cac03983950db62734046820f057a289476f810b0c6e18ec3488d7301a629544cf841308920f8c50185750b46296c2e9839b1be91b6e1ca8073139a02341078cc5144919f613e827312ed01ce0398846863b087c267827d1b3501ce19580730b3e0c7436d8eb501a21e8433e829710c7377c6ac467d86560c7421980d10f4203a42cd867c8f4717a43d185dd0a9a173236dc32b063a01a42198395069232e450a82bb01ca034c068868314a21b6c52d898113991b6e27287a28cfb1ebc205431d872a0cac03980d3154e28fc52a82ef08920f8434886db063a25bc13e84d30b5a0fdc33e839306fe296c4168a50863b0cac0698a5508922a9c51f82ef07c21a4436d86950d120f641a48ec501a20bfc1ca844f00ce218c50a858b04e603942d68d3f0d36296c18e85e915e1218e51f87a1139a26dc528834706120dfc04a836a905b17a46c846c98bd21b223d1c3c90bd20cfc728860d0a121732364c2c90bbd1a2e13682731ab203a450a4683861a0ec463c439580e628ca195c07310c60cac345882d072a22dc3418273116a0adc47985eb0b36177428b87a3117610ac23283ad117e023c36447a391c622c4215808d08ca042c1be83ad0c7623bc3478e768d0723cc34188c504463314770808d01ca2282341c59b19823b74662808b011a023c4538cb5115513a6682848a872b0cac41684e9116e2d3c13988b5169e09cc1ca8cf319820adc2f5859b0bba145c4628a670d861b143668ccd0d221a0c34b810b07f202343d188ac99e717ac0528da9116a166c44f80a10bba083c0468b550ab22d2a5a7cb4f198a023444f4b4f841e227a479cd7711751e8e20e844905de0f7c2d183268d1b13346cd44e9905a0cac274868d117622fc6bb808f118a22dc364c2b7021618ec34789f5113d1a36274832b0bd637341d688ba89d30cac4168349014a0c5c2118d97072a107418b84230d1a17ac6e687a311e6088c26684e90d920b541588edd0ba216242808d8089d317ac2cf8273116a166c274889e91e72314346c5fd07663732274c5dd011a14a41b884e916ad1a2e039886306562d3c3f9832b19860f2c2f58d41076e118c200840d06fa177428b88bb0d16133445f834706120da4346867f1b3e0c9a345c8ef11e60d1c184844905de0da4342868b0a021a446ec85cc969f33cc5a74d9f85de2302679c5eb1ce1331615b8eea997b10ac1d6846496bf33142d44b4f86561fca53cc20f04e603946ae488d8d0e373a416c32b1171095e12b840a8f5f0bac65e46e3857a080c16a454384f2282a20ac39b04263ba2195c421065609fc2a18b4f082a330c21585eb08ca173c2e8837d0aea129c28086e30f5e367c71f82d48f5f084441646e38a0217ac13f842104461b8c6cf82d505623b742f084fb0f5d10565a7827f01ba17ac2e785d10aea140423083b708c610041be85dd0a2e2234266841514f12d3e5a7827f01ba399a5a7c3cb144d150e195827f01ba2d7c34b432b865609e406e8a0b0bd6166c2ee89c31902145c2a1883d1b4218ec6b98b4f146a36341cd8e4e969f35dc6d48a2b1dfa28ba2a1c3cb1ce228d44c08a2e865717ac06e859f0a8633cc734883d07360cac2158465075a28bc1a3808f1ba6166c14c80a1169d0cae1cd80dd14560cac5184e69946a35dc41e80dd1cda3bf45154cf38a8617ac6e68e691cda33cc1d68a2e99e7) (ReplayFast.packedGroup 6 0x34c077814b083a0c5c0528325099a0e7411a86a90d5a1ad43578ccd0cfe19cc6b9832700a228f45508093056e042c1448cdb1315024e4e08a2104220952028ca1f0f2e1e4c52382b70d2e271c2228db702162f9407180e105e2024c0288328864f107411a86ab0d221aa434480d101a6111c72388f30f3e1e744e589f5136e293a192c317144e295c15b8c9d1bf6273c3548a4b199a28f4085809514a50c7e0398a5b1a9e292a18cc2830206033418b898f0632296c26680731492289455089871b350c661418103019a107418c86eb046a0fec3548ccd0d2e034c3ae43198506001c081831901a6327452b43198d6a19cc3548ccd00ce289c15b810b05aa022c0ff80c4862b144c2e9835f05cf00a469842cf827a011a166ce8700e50a26155821b05a50a0e0818007019a1074052828304fe231445b84cd051201cc461825b11790a2615b87170e36052c1ce8c130d521ab4666867f0d2e042c1fc80e301c20ca4193889f0032024c028c60700a10a0e00380cd059a07fc11382cf00e60b9c4f082830d1a0a22173c95d0cf50b3e16783fb01ba1bac46242cf883a3b8416784cd15e2361a167c9e713560af431586e2859b033420e82cd00e60b3c1418289056e133471f8d86859f0b3400382cf172217ac33d89e0859f01cc1678211138e34ec4e642cf94b617ac7358a4a859b0334166841d059e39846cd89771b0d0b3e20e88c5099a0e741088c1311460adc5db42cd800e033420e859f059e0a645c18e53059a2e6a167c41d0b360b9c15882b7057a17944f38517099a0e746098ba3056e0af44f3839d0ee21dcc1668dbb175203141b882ce85cf107472942cf862e394c64c82b70c5a29dc3568c12851323dc12d88e885072344467825b8bd639aa12ac51d0a9108d61ce845a8207001c11a81030bd22e441678bae820709540038103079617a45d2828910dd0956081800700ce033418b844f0bd22adc5d28ad305121b24200858904aa2eec0148d311c0a173212ac41d06420c8c18c8c131c061ab20ccc6a30ca1040e2cf85e9174a0a6400382350bd22e445d283cb019a167c2cd8d910bba177c29182b104aa096c12e8b6f0206159c14181990f1d0a0e11a8317086e102c18a837300ae03120ccc5e917320a0c0cc8a0319a62dfc0f3898c83330b44446862b0aea03742ca87190e3a3462081c5e90bba08d40cc8555019d00ee2668d9c800f0f0451c832514720f0418f80cd00760c5c2cf84f1083a040c0698c130d521ab466686870cfe258c15b869702160fe41fd80e301c225c42668bc90b4a2ecc19383290bb20b9c24c8019072a1d544ac8bc70aee146c0498519000d0c7e01d83c11472033418f832592de353c0398968863f040c6098971063e0adc4b1431f883a13345db4103873a25c201dc3c10076040c1398960820700ec2cf87a2807728e407483cb078203342cf85e90b3636442ee85170a4613bc5e4803b04da168c7618bcf02062f141e1896b12d225bc1848c130d521a246f141038bd20c5c192831f15a62eec03082e9095a36b4181403b81d22e9401d8bc50a9e174201dc325063e2b4c5dd81030076102a277c31709dd2ede35486ad199a1a1c6c28108963f144c6794aa18a2603442e98d3106bd13be2f484ee878309f406684d3062e167c55083c1163e366c10489ce878309f406684d3062e167c550841d176e087c1e082b11b0d0f0606684d3062e167c13e8aa109e228e45db8ba1052e166c4c785e50a2e28941ce83c118252ede13e80cd09a610746f689e70412361a550c5e9179213be68284ef0a1212842e64a39943a167c14f80cd174a17a451c4a3d875637e251cc3170b3e13c450e829f174213342698970943b09f413f888686f33a1c15b8d171b41033606683791986353c22880731471284e5698b6302a22dba3d1c5e91a911e3e0398a488d17144c1ae4379819a1e3c1bc868b14260adc1bc80730b3e03343c780690f4628745248a151d1a07fc6c04a1d9972296c58f896e942728941bcc3790f1d1b1e10482d486f30334363826d04e6356406d80e901a623cc504837919391b1e2cf80cd00d21b1c15b87a301a6287465c82b71426111464e86b10d5233346f089bf1bee285a509ca1314ae272c1088d80943b287415b8445193a1ac435482d5199a07fc085808b01890de61bc86a8943b25b458f8a568f4710cc03485e9174a2edc06980d101fa0b2412f840b0f5e11dc24485871ae21e8a363c59f019a034c363875d9382288c5138c9d1a2a37da363c3c90bd22e943ae8cb90d8e1b223aec0fd01a201a42f48ad308660a5c36a859b16de102c3d781150eba05445b143c187821aba3c7c0cd014a2874139827d147e1e443c789c512ce283415e8c71147a32743548ccd0216025451d80d1136d287650e8a3f056e033420c8aa114822c7c4b38067195e19ac3388ccd1a4a042c22d808b06fa031a657cdf713892a8615b80cd0bd22edc5d282c904be09542ee8b9901a632c45bf82a5111a0b442ba86b11ae211142238aa097472cb42a443c19ae63822066c0cd078217ac66184511cd6236e03988da8783033466183c112bb0ac445d43c184fe11440398a39078227840ff80cb019e022c0248cae917735042008edc819b033446180cd0cf622ec13f8073149227846a3895c93c303746af495d83fe3a3c4ae4379999a)) (q (ReplayFast.packedGroup 6 0x164c132475d872e11623aacdab0aa2177236ac04502891606655828d01d210d42c785e71af237bc6c9857b0b02091c25e848b04ce061c67c41bb98fa2fdc0dd8c2a8b83127c2e045e38b1e178a0fac4f703e90d2e1a5832105e50a9e2ae8ba705420a9c5ba461f84c21b522aec2a1054a2dda0fcc55d19d107b60f68b8f16da2d020f6c61f03da07e45b2461f966a07ac598409795762c740ea81bf161901ee03d864d012e187c32b4005827200140d2471b84e2392a38bc41f1a891bae1de80d7154632b2319c095057a042c5f28dc68b4b10643194453883213342298cfb0b491b9e09a896e8aef30345ff81bd162d0fc678b8adf09a629020e1c1c30aed0ca61f883f906511b8e20c845a838f149475341c5804604c20e1c1c70dc6070c0e28b2a8dc7071c59281cf17bd071e0e881d3038e2c822bbc6e30aee2c3c0ea8bde8aef072c2bb46e397d62c4c0e48bf48db717ac2e746d9859622c464d46c7888e0e6422c43698d861b343448d2508b2116c21d83ed06d11ae616580e08d4b0ae468e4443873237cc70f43f38fee0a621b3c3f306ce110a328c59b0bc90a5e1c682970d521942351c29315cd192e15b84190c9636841e18ccd01721b9a34ec2b702151a2e07485930d151a361648d6c8d170a3476146839a36373a1b7c2b70cf50a5e3448ccd052d060e31d81830d1e0fb41b7465188b2116c21d86508cf7139435486068cc72abc14c465d87063b9a1c8c40f0721196e20c8aa68c9f104475545538aa6193a317c3890c5d181e047838d0c0e116c21d83ed02163744787465187e20db604786a506d918f61c588428c57177c158808f071a09541f883ed1c5518a6287835e873f0e7c6094607871a116427286a88b9b025412a410781ee041a2cac1e119de077a2bbc1cd1621150e2c885c68a37002c06c45199cae10fc2e9450b95f602cc5a4426f84de0b5221cc095087104361c580950a3a060c08640f9809603e2279ccff1b4103e613a80f889df003c175809b06ed1396666808f021512de2a188b889331114523444184fe22f221cc2bd021910de15e843684a30b0c53040318062094221bc27d0d8d101e2238dbf03f9101628981e287830aac1e043c381ba09fc77043c184060b4a1cac22305050c6e1d1845a84a711d42438586843f142c1dd8358806309cc20c80e5057618ac16a86db0b1637dc10f821b0062116c2a08d7d193d00c62c580e50d521ab4666865b0d0e378408682530b5a0ab401884b91b62198a128c4190db209cc15d82510ad6039431582d50b16113c1ca8457193a116c21c8c9f0c721a1c32e869d0b5a094c18d848f096e056435c4395998a1aa21c8c44507bd0dce1558ce686b7086410e8954864f109419d432589ca0cea18fc689199a11046f2431985860b044df43158832133411a83079c821ab217dc5130ba50bc62028046852f023c14b42cd850213ca14bcdd707f20dba05ec08d017903de31d8ccd0d1e1aa407b836a84ab17742ef85170562042c0c1c63b199a1a3c354818283fb023470b40e184aa0a5c11d831703fa03840038aa101a2265c51e82cd099a28d2166ca35145e270c1c3831485071334769423b81c207f46a780071466106411d81fd05060ef4070843300d2095400380c7011628c422283d9089e282c64080e50b160c1c086423b81c20a0c0fe829700d232e41de8e8d0d1608ea14bcd4703fb07f40708007131e28ca0fec25508a207f40038a2d1bf628c2141c007145507f60038283000e03840fe8069145507f600381fd145909de6ef810483fb07f400382551456001c13b8419088e0e5c22a86a90d120384219800701a21a0c17841fd800e07f45ce8a2a83fb17a420c80e1000e167c17d8249052e07f42ee85170a4a0b3421983c91ab2101c1a1833d024618342e642fb800e282c2f480070b361774416851705f6111c20c838108aa270c354809518310bee0038a2e859b111c4f58a91012a0e0473b8de708a9095606980e083fb10046f440e38bd2343a070c0e301c20b3412d80071172001c1668255132e037417d83bd00d63a3406381ff01160c6453a867b13e204340d0863b0cb207f428b851d1bfe2a6218cc0071902368466686a9193a0d6c51842fb8842001c17d4315840e32d217dca331456321c11a42cd800e0b3445c42f19b9a28ba166c007145a321c16640e181c6038417880071a8e28d2178c00704ee0a0c45c800705f6238417842fb945a111c50d86b713850bc61c88a2c853b12a41824277909e2a5a071c0e3000e040c2cf829f0a5a09dc2288cc300e617ac2cf84f11cd625fc63a4277800e040c2cf829f04ee001c12a89970a5a259410b8d2684ef001c14180070206167c14f88b9000e259420c852d000e167c2678ba104ee13c417d84eb0b3212f431485e484ef326431686ad059a3274549410391720a044b240e3800e038c081859f053a2e942f48a34820709dc444827912e9038e003810301c628d2141c0731529095618a83bd0d15040e51a85e9175d038e2cd85e90bba040c0718b90820708bc6698551132e2dfc0df8bca81c717a473a8cb11dee265a070c00708a20f2c2f58e6b1b3d03365b1814d16dd024e6828051985e32a42e640078506001c066831701a60344081831f131e1e3c5128a3d15422734528899f055618f2003c283000e0c6408180cd01a2) (q (ReplayFast.packedGroup 6 0xd241e783850bd22f12221c7990f4a17343cd8385082e1e34221862906e7116c35a867307821bd41b982b70e7118a63cd84170de61d9c66b87368b9b3b043cc42a9856a0aa2037c06f067916c62008c0888870ba4314432585d20bac21583c506490efe06e8ee2852f0da42a440db8b1e16c414b83bf01b61e6c6b68df10562145c22187c30e56358c3db874f13aa037c21887a30f9d110e6f885170bce163c2d880a5052e036c3cd800b08fa003c2e684470d4a358c5b4814913aa103421880711d4a1b2438f871508861c3a364c4470016003c315873f0d821cca352c38d1be2145c3918c950d521a2473b80910ee917363cd8df10a2e179c2c785cd0c561d122e6c79b071a179c6f8858f1ac62da44ea840d01c61d2c2e687788abb2e9c2ae8b948c5f11f400781488b631be43178297001e358c70a8ec901da16c2317c0db0f19183e1748d2c8c0f1aa437045b5975e13865bf82a517310a5e14b879b077e13843038eb7052616d417082b10f4a1be433d873c8c0f3aec14b45e38e161fa433d8750852f0a5c27083bf01b61e6c37f87450f860b0433d429781b60a5c75787b2852f138421a83bf05d60a5c3e482b10f36002c00787b70c0e1bea14bc79b077e13842f187b70df6002c00782968bc70a4c24380e90b26278214bc73f052e145c2f885e28c0f19ec39f44e181b6183c3c643bf81b618143c640db99fa1e9439e82b70f360efc21a82cb05d20bac2c78ecf0f92036c34b863b199a1a3c3548607193a138422c8c290d9218ba270c43b088e034c42287d91be23acc28b8ed10f990efe1df870f0f360ba42708c290e52103c2c785e70b9a1c52270c79b0716138439646a195ea2f22317c38b0fc9184615a8738877f0ba46148cfd0f4a1e7c64e86a9199a348439e41c5877e38c208ec1910389025e08e80968c1f0a4c75845fd81ba27aa054c0a9157d113e1f98ba4868b09c43524093933e0146307834519fa0c5c22783cb00a2279c67e85eb01262f22028c05104b633f41a28317136a17f44cb8601076e26e41778233177517f64c78cfd0bd60edc4844051879633f41a2845101c2180421783b708c639ac2fe80e50c22226c2668051179118462c582791b4a2e9470989548bfb01cc4d3444f931e183c22785fd10e622444bb85eb08a233f444e8073112e162c1a2841d08c60e9c44c88930c5e37822fec44f068a0c5c67e841f009a1c5c487890501be37146e5858b0c22279c2fe8da915722adc350890a8e2f17ac38b8da9014220645a147178bd611842008345062e118c1db8cfd0bba243444a444f99fa11443ff87ef0e2e207422788238bd6118a227c0dd089e33f44138345077e0e9c4128823099a0c2454385eb156d243604985dd13162f246ad89e712ae2d0c709808d174a209c3f782791039242633186d9174922564cb898b1ab608fc5a18b91011a0844412460f8bd6358c4cb8999131622541e58e6b1ce20d140038909121a183c48548958bd635fc6b189971332262c44a8da9135215442e849a9814226a43ff890b041e37524d4c8191696083c40d4895931e265c4c5823f112a226c412890d120f09fc4104895931e17ac4c58211135a225421584651ab60eb44db8b4a912b241c44a83c3135126b62cf8317099a024c627499999fa268a410c0dd1515207e13f89a28c1f0c241bf82110a3a299c30786d68e2f20840398826868b263c4cc8717068a26c238bc9990e2e26bc2f989ad08a2282a1a2c9990e2e0d144d747179332225448380dd0e2e265c51c881f044633f44d8827f1aba262a51cc9991472096c4d64a399332114467e89b1141701cc48349998856350238bce6513311a6e3178dd68d2b107c68f432b8d361a541954555811e03746e4871680a334142308e3b080217742aa805093d7107c0268dda93cf243448784cd120d135e2c9840a830f099c0c38e8882ab164426b85c6829b055461c8c11029a2fba0aac9e717ce05545ea49e7829e058460349e1999209924edc4470885275600780ed1db526de40c87ff0122242a4d5c135131b2ff460282a51805261e01080d881f3106c06f80f892ff160c2e740fd820203f4205459982863a542cc85dc92ef224407288728d830e64360497587ca33942ea46a186121a824b5c3b71c25070628081c0827700bc25c815f027507060e08b0315fe06fc584412f804604ba4afc0251c1d25764ae8b59039e2dd24aec1bd03722d720e0c1c116fa06f45d641c183aa07045ba4913922625740e481b316e9257658181b115fd244e5b88b01037a2e120dac913036a2df40d88bac836b072c0da8b7492272dc45c681bf170909be10e826e85530aac15442ff81a60bfa474c8e90c9d23ce2ff8e7489bf163c6bc8df10bce15ec2e385d109f6137a474c6950d121fea470c27f169e3aa2467cd7501e111ae15e8ef2800b12ec27c81f300090446671865319a211ac08843c1856a0f02461cd9908ad228e15a898a90b703947704215842a257a404c80900e6216a446cb01014e2b2a1f1c3e3111a24d415a8912911b0acc15c891490df1344521482d93b6245c16089d48fef180c6c4465589da13ac2c986548aaf155c75347a386120e240478e2a8f2f1a8c2508eb68f271554753477181fe1dc23b9c0171c6633c464747718042064c05f8f0c8c3f187c78e41d3892e074c6b04287850e) (ReplayFast.packedGroup 6 0x1d5203dc1f700f50e361f1882c86cf0fd41b34373884227621b7c4470d810cae1958682869712541a5435b8b1e1e5a1acc60f0dd50b6e16d896a830b061474d43558bd21b7a1a9cd33000d0d166d1800686570ea400343258bd23bd2169c3831dd10a5e1c185ae82b7024420a415589de001a0a6c41b1931040e50e8102823b163c75d85f1052610d419282c705a6263c4e68297139e138c0aa8d110f263a9c2ab8525028625644e289c9070a05346038c39023a056c56842978be2163c14b85dc864f15245968d8e852f3aec192858f058e26fc16989110eda1dbc15884350526182c26585f10f2e0a5c708857d1b6a272a14bc51713920e2c14b43258be235aa169c1ff0be20a4c17242d18b2212fc573426f8446360211dcbf102be2f4a10fc3530ff223dc1cd88e6843b11cc6d742098bd217820f6c095057a042a0e0c41307b21134184832a82df10042ee414988360d1468a8cba81b70e0422383ef07ee11546f386d6814705bc0b48ad680e3105c3fd86890c0d001e3c480710146036c00340f783422cca06dc5ff11e6120c24381a9199216d2051c0a30bda001a051c20903821cf4003879b0146036c07b872b1c2a358c2ba8f190f6d036e3968e151ac615d450b8de11c0e16aa051c0db0412070439e80070f36120c23e800f043a1cb46b18bdd142e14ac051877f029209e404a81ed05b22ce210ec0f70e5601cc10f8f0b0c7238546b186870aea32843db40f787161b8c3548ccd1bc22f741588da11ac61c7a06dc20903821cf400380db0f362b8c10e80f707161c945e286e307aa1aa46d98e8081ef10643e88309070a358c50b877f1bc2025407b421d843a13342698764843b1f44267875e8413001c241847d0c02350c200821c8383034c06d800700df121c23a85871c29001e0e0806f00e2001c3c682090e7a1e946d380730fba088c4c783c30e4d087629585dc841307040378071000e036c1048073043a087e384860f0fb5087675e8da70e0908263a78ebd0de1071611182d4838301bc038878d0f36002c00784190382082410e845b0d521ad4339821f038a1d4439f86f1046b088c13982d4843f333415b8de109ca1bea104c071000e0c5c11d873c838b002c00782b30e7d070600381c50f1a1e6c104821f00e210643c6879b00de087422d86a9199a09fc69081c0843b0e341c5870a838301bc3a8807108321e340e0879a841301c4003831704761c3c3cd878d000e01c413f831704761064037875103830e2c22d86b50ce61ce415a8d1c80df001c17581c103661e6c3c6800700e201bc104821d043f1bb41b7870e843b1e34038806f0f36001c104821d04fe192c6b48a030de50876037878d00e21e6c003820908321bc41c68a0306e61cda104c31705d23b043188bdb04761c3c3a584190dc2184435a86730d52333413f8d2105aa1ccc104873880df001c03781c1000e071617581b2838301c4003878d038201bc6bb87d50c621edc33e87630e12087442d874e80df1e94661806e838301c4003878d0f3607043c282e9038a08d41c68381043e1c1211ac41908b61aa43568ccd0c5a378438d870e838b09cc2c5841905d2002c175800f1d820f240e2866d0ce21a1c69285ad193a1b8426583270fad07161e48ec1083207143708798838b0acc13982d10556162c17486ad0d0e18b42d684cb067e01246e28a030e25070603880070f1a1e6c06987d50c6207040e286711a4a3274371838d1089071615981c50ec209bc42241c584e60acc16a809d0de2280c1ad41c181a6002c00787b50eb61bec222838d08b21ad433988ab056e1cfa037c2e900160bac007842b064a0f1403741b388661f2204ec2b31b6901c606d8ca2800f1e3406d879b00e206cc00381c1013a1fac3e9841701a61cc411a86a9199a34843a9409d800e034c3c680710366001c0e2809c85131d3c03987da838b1e6c06d81c108320e2c22d879b01b607043548ccd0e3a09fc69083150e8d07063e887ed0fd210741c280d30e5a116c3548ccd1a421d42003c0710f5206cc03880071a460f343c681c501b615b43cd81c10a3a1ddc17484cd18fe1de4177877a8383036c69183cd0ada07042668b691909070669187cf0f9a1f1c6c786a90d121e6c3bb89f50e8d001e3cd878d036601c40e2865b03821f8c3a682b71882001c42241c18f1a01c40d981c50f360a243e781c10e8d0a260d9878d00e2071404e84450f1a01c40d981c50f3602741c2865b08aa1ad433982e905a60f541ac85010a260d5415b8c410bc60a2437943558ea20e5437842d3800e1d442668d4d0a02144c769821b0e6d02760d980db00e215b43c68ae30e9e001c3f0879b001e1c2404e83d5011e2d4a0e2c0db0f361fac3f687e70716363c3548ccd0ea61a7404a8780836701c42f585b108c101c63c680db0f36002c00781b30f220f2c4c78071038a280c02883cf05a609fc1aa83bf0de2013403e8abe877f0dfc18483bf0df10f3e376870f0e4e0e2410c82b7011e01f466743558e0a15543a542d386121f7c386875306fe0efa0d9c1b30f21070620c82b71882001c38041b38f4a110c3cd8447068e0e143c680db079e06cc3a986330f0106ce20b86e10d521a243fd85170d6a19cc3558669068e0e142238483000e17a450185e103521cdc15881c116fe0aac16981b306a90f3e3d284430f36))))) (q (q (q (ReplayFast.packedGroup 6 0x15561ce84cd0b4912ee2f385ce896f084c2e143218bd212ea040c32101010dfe1bf8554869b1b6425b42cf891a0d32143c0eb059d09961438264870f111c1c343d982a20f622e1c221110908262f482088b8306b472f4281850235ba21ec13503423002193c38b0a3a0c9a154c43d0cc20aa2104c3f50411155617784490aa907062c581c08b43054c572455586121a12056c42101ba155405685a10d3516fe7618dbd011116c61c78d02883b10746b344b7896e326a131c263146d085e10b89648b5f202442f45ad9bee1b9421c425f842220ca12ec25f04b916ae07487408b1b02c405b8abc8b0302d457b4263924a01cc516426184c2098a1c6cd01071912ee6d585dc894b129c2e0447192ba2c0a204c5110949066674e84bf1d0601140cc42f188120bc2133c31707ad00de01b86ba8047008c7824139800204e2096c12d08e206a20ccc0430ca902266e18266810b12ec0cc4003810a000c0444053802a014a002c65300090c0618b83008afb029404d40878372021a2b6c0871cba3582043c01b010d07ce00b8e6303e5159e19a8cd88957151c5968cba84c7098c205434d8a5e389a097c4ab03ba04ba040c0b5069a02022aec1ad1e0d13ae27589328ab721f446d88e48aaf01cc4344551856a20022a6c8e7110201cc47c4525835a08fa291ce491735147e40082111021066609c81990a3d148678d8ed908151426139817688472f444e4434588460ba4003834507d6172c5e845058d1616021d4c1510ee5051e08a8146871303041d4416f8bd605ba0f9c01703e50d2e2c68524803300641a5435b8be20d6a0e3cdf10a42148c0e380071a0102f61d080bc815b0e242fe40a9958a223405680a889d709fc43b42998b3e0b2c14c88b117350e563d783428123246c048894c86a70e542b0835284df09c4137426b882e115a132c593084e0994135828b0c3d138e1c58a4489b30bbc5bc44c981ce015408244c78816131c36a4387868e0e0431941b1870e06c2252c5dd0a0e354a20ac47b0829093e62a8c0d049e3182240c6e7142911861c288e2882b120429544019c7a2f021ffc20d189d0dd629e8bbc85c712f42e3418781d20a1421a8cab0b2617ec35185c3048e061a170c5f119e905de20c8176846f386c18d42158a263ae20d8c0951a1506be101821482ef0c6c68a81c482b3054c570414782322c640ef87688207106c46140ed8206231c20a8a36807300e46ab828f094a14340a382370bfe0a140768158828f129428680391aae0a3c11b85ff07ca26f201cc8f3007103b67498e91018901467838e550ba900e6230823702ee2c642ff80390ace358c6ab85cf0c1a014461482910b76396406c895501da00840a381a280a30b8c1588d5704da118411b8177163201442ff80390ace06c40d78d13136601cc4dd41af9ac6355c2ff8663074a0a6c2e885050a12118411b8177163200e43888713035d06c66b18d570bfe198c1d2829b0ba214142848461046e05dc58c80390e6a1cdc0d7cdbb06ea066a0bbc5ff0ba206c425781330046002c0d78115007208dc2ff850505ca033c70981770a9e0e94170848b07fe100426443758c5e122c26284c30bb906c62ff843f0ba906be2ff8974807308dc27180391d32033a01ccd57046e11842ff80391e0606c40d78c428363190c0d88bec8073138c75c854d0a0a17fc6b1823706ea2554066803914a90dd61ba85ff1c5a384c26c83a50ed2122a1bac2eb06ea001a271c55b094b17fc2e844618bfe1744479850503511046224841088ab03ec2e843a58afe173a0acc95517222dbc06681590d7a2f22066c0cd1721047608e889e871b34d42e1437388321152170cc931cae0faa125c1ff017202b4285422d894a13aa0fdc2c305c105be0b7846082db05b416e8f25045608b411281ff056225c440989590eb21d5c4b188fd03fa023431c863b0c5a188c32c82c712c2039427181fb1dca02841258e21009215444b78ccb12da155c44380bd071a0dcc008896712d225cc1888431074a2ac22abc8fd12c20394158896f1996034c4b64551876e362406c424b87420e8c1cd89670ada25ba0fdcb3716722cec152824b03f5138e163824287330e6440b839710290e661d18399130905b60b6822b045a08942a842a78aba0a9c27182a316e515464b8881312b215442ab456d9b4e25a22abc8fd0bee17c44b7897307460b822a8c96312b20b0c47e42e1811a042c68b86e282db3c94170416382c6059c0b68be882c730ec0b18bf089f3346c27c43e38bce17421c6cc9501ba36e210ac21b042909461f1838d04a20afc162893884a3094449b44f98862163c2f785be81672e2456880b3160d07ce249816b191d069627c81f303490f3e03c815103720f3a292c57b0ae513be213840a84bb097420543fd87162f1218cc3fd06322482272c89f12b209d44df44e3854e2e4a269c65f1052088c4e744a192820ad448f449b8936049a243c18f02610a76012829c88fb124c0a984b909a911ce07f8986889b1544221c4fb0a55105613d89728827003c04d4411882235521facd7f05910fbe250858687b312ec3b94137802e047a089c13719ba044a1e7c4f903e6391466e81a4879b38446f843b3876637021dfc3bf0f8a1dd410986fe877f0efc3bf820f0e150efe10882230de90abe15781268753156473c43958bd2) (ReplayFast.packedGroup 6 0xe40d3809701be034c08080ff0b9e39fc5d7821d094e34e428a858707e20ef4244839481bf01bc011809301a20a3c09582df1cbd025e011809680df00ec068806f023a17b406f4133848e174a06fc2e50462174401180fb01bd0476003886281bf008c7838039012613c41f88c7a80df00ec2f680390f4e1eac08c811508fe008c04982e5037608c40fc87870eae1db40d084cf186500ee0038023012603bc2fd8293030e0b94118821508aa0b8c08e87870f0610f43ab400f800e1414346400b81be09e40f4400788ea002c00380230266003c75082810125001e3c6806f0076001c3d283450e7a01cc3cc406f859600ec005800f00de0384115406f8df21e2401d806f0c961cf2037c00701a61c7201dc1e10f59001e03780070016003c11581e101c21eb2003c2530bd20e34037823f000e0ba41444007800e0bac11a876f040a0554209837d06f6105c28b86a90d5e33346b98675085e00ec3de846b0df900ee0f082eb03fa3be4386870b077e00ec0d98700885f07843dc86fb03f61ec220bc1e10dc6363c3f342358e8a1d443a68743193a1ad435786731ae6003c00586f103c21d4c11a873f0446001c175876f08260ad41bd81c50a2e09fc01d870f03661d1a11fc06f04a617a411f8093001e002c750891284a7078412985ce87df35fc28b8d8d15690efe391846b0dd90e6615885df0b360942144c1e105121faa1c6c1e104a61b6a037c1e100dd0d6e28083e285d3144c6a641e183c20ba4614851a83c3002c241847503c2008c04981330bf606a458d41e19d5e1a320dac1b503c2024a184c0f908b108163b783bf0046024c10282070e15078e0f18097812e024a171c35b1d763adc2f883e31be215ec27d84e881270b8c40d8093071a034c4ce8c9d0d523334481876b132a37844c985051ac60c221b7c2ed07c108d6159823485c7240c171836f132a268c04984190ed6264c3b48237058236d44d086dd13390dbe4ca82e301260e641d1836f13450e660498d63132e0adc33d89a10b360d544cd436f83f6262a171c2e3111e240c049836f01a6267464e86a9199a264c70f898a871b0b8c447436f85c60dbc146888e86df179c6f883e3094a13ec447868b1d5e10d4112838c85c70b8c1b78d63132d0e162f3897e86df26541b780931206037434b8ccd0d52327440f8d7b09750dbe1b789031a26024a1b7c8a313290b8e4c9890301260b8c4cb82710576344a171c2e3134a17b422a82430b690b8e17182790b3e03bc2f6844e85c7240c4c9836f133a0b8c4d1436f8126327471286a8861303844d142e38bf625fa148c2bd0cf5041e1848385082e037408341d183fe0a4414d41bb837607445fd81bf17c107460db81d118690b6e579815118290b461688c45189614c462642d185a214ec29a8c5085a31184623429b990614e429f8c8a852314dc2a08c888503257457e847084571cec39e8010827f136c09f42258b220b8a10ac2d1028505b621082808067174c73f81aa804717b46b1802305ca08942cc816d1d720774019416d804605b4172420d982231b40af8aea8417136c2a141f797f231d40b38af280672dbc5b1814f1749008e0198023045607dc2e785d11bea3c4a0fbc02303ee172c6fa8ec683ef008c11585d30a221674789402391e6008a07cc44709310336039886a8047008c6b18bdd0bda085475c82d90a0e06ac06682910c0a090c2cc80f903ee082c490892f11fa08341b78d8b1235083643a8883096e26aa105c8ff07de21e20fbc805100e1ff440881f7100103e6066858f1ac6008c70a85bb13aa17b41488599048615ec2c186051d72141c0d5851117ba0b641588215041a082c07c8a170536087e10f8c428537171c109895a843f388c5c040f981f225bc293898d026a273207cc0e51bc218e4666862d0d5203e41cc8ccb1116325452340f981ca362c07c88ad043e332a105cdf10bda163c14d820b12f50a6e28b862b0b850836422883901ca10bc6658849072e21020fbc20d1355033675c8507035638542ba8bdd05b20ac410a85ed1ac6008c13682cb0536198c12182db074a07dc066442f8a2221c440787090e0e21a441a80e508122604708886c83ef138429140cd8a2207dc0668a8f0f7e215453f87c113ca10241cd82131c220f4c5c440cd819a250442c85a511a907de50b884d1d16274a066c58b019a10640fb85a919f60c6a011ca0300450ffe497878f14b90a162ab880e819b215c42c8bd710a5008e1428243085e0a3c1498bdd0bda085470a8599170e3ae416c85070356178c0118a5b139a120463b898c80470b64142828f0526008c50b8961137e0ffc50c402385b20a141478293019a008c4b988fd08321752011c2d9004503364248829019a204a2f1cbdd05b217b414782850b3220ec4b189c11b1628222eac959080e25a22d2c41b0b490fbe49f893506de24f2105c20b13c9033610680cc83ef213c5404157985a3172066c13503ed008e0a58b9116de03340ab802315a5082e468893f041621520fbcc0b0d4e3a547498c1b18a607dc5a5421d843a0fba293c5d5106a0884502420b8096082c0468acb0a4e2cd22eac20b041a21c22e6cd370299171e106822110550fc61f8897310de297a2e1c7871c2228822d2c9e91506276c53443ff899e0ffa230c52f18910e761ce838b08c10e76477839d11b9)) (q (ReplayFast.packedGroup 6 0x8dc1cf409b80fa008c4e180a504f9024e2288093138e026c10c89108137244403e82df0136025a16fcd89113e037404989c708a20e6c03989d105be27241a3808f0b1e374a16fc093138e01f40118451138601cc4e88d89113e32f44e2841f1382348431b8691026a272c22482ef07be15d4194409380fa008c4e18911014a17cc26989c105be024c1e185f913a10b7e03e80231386244405285f309a6025c6c48cb3113e271406e83c3009a27441aa842d0845024e4c7889e80fb024c4e3807d047e273203ec34500f908662fc82de80fb0b844e182191222024c4e3807d014a2c842928da9139202840478af8868b0b844e182ab13810b8648884510126271c30282df80e62742049c1a701260a0211fc23f122102c616f89cb05ee034c05842df80c238bc01d889f0836270c31686990e3626fc05882ed05ee272c22283e081630b7c1dd80b085bf227c4148097192e08dc488427d8136134a030c03b138600344888c9d0d5233344e08d29137e08dc41480e100c232ac4e8423f8076270c36386a9199a327c4df82378076270c11f827c8077244416589c10076274417089bf063236d41c289ca8077270404b84191ac626fc01d8237105100ee2cf803b1ac617b4225844e859717d4011800d0ba2069c1a98912847f164c0068df10bce0f8c28b85cf094e18ac2bd823f139109f635a86730d52333410480970746088c16582b70dd207f434b82d5113e27441fd827d12b2034c65c89cb138a11141418eef08a50b2e3548ccd08d62702104c00d0596026c2f485d104120b7c1a9834486c7111c3ae4361919e0b520dcc1b90ad9072e00681ca865317e42e742c7803e33020efcb1903bd018603080550021092e08d856f02a9079619480f28387070c0f240b1858e0d82057c0af15a2092c0588ac6817304a40f240af815e02e21acc0fb03b5092e1ac824b15a10d66125858c839f2ea458381cf16c10d562d88621199a375a168cc3b0a5e30fa0b0c16115d102c605880ab158102be05782d08173142c05c858082e3058c0b8816b17c50cae22285cc82e305c40b142a9856e0f0433582a90d61094e2c7800d1be20d5419582530a2e28bc516807114550b46125850b014e2c8a14dc54b165a116a0e8c2d103a214f414d4345975e3bdc5c843259a120e420d6c4350992041a09ac5f912fd01be0d6806e812706b409a4007800e024a190ce5b0125008e011809284ef09dc0494051835a0142185c1ad08a90bee58f809285d706b46ee42e98b2a024a172c1ad0a310b8e0d68e5481f706b407d4215842a024a16fc1ad19a5061e0c3809285b3141c04941dd83ba024a094c1290125076e0ed809283af075c04941d983b2024a11cc1ad047108f60d6823c834f06b40d3422f845e024a114c22901250b1e2878092835306b40d441e583ca024a149c5110125077e0ef8092844f089c049429185f6024a147c51301250496092809284eb101404941cb84ea1712096cb0103962c22002cce3000901be096806e800f001c4694125800e0492144c0070b7d09e600383208113001c0444277800e102213ac0071a69094e00384f8847f001c1e64235800e1b72119c00704ed08c600383d08457001c1924215800e165a102c0071bbd07de0038dc283d3001c65641e1800e38420ddc0071a0106ce0038d52830f001c6534155800e122a008c007002104d621f8c9306bd04ae348864e823b008c04986010b9e174472b80fb0501041e0038d0c820307dc080816902d62bba080c68117e503de18b84ec81bf130c226400f8a1a024a006c00d001e1e2a04dca030125003e04d8787001e280c04983c10ed9026e3c3873b056e026c3388d25193a1e7427980d30e31003e3c3800f012e1cec006809b01c21bdc1d181fb0ed9003e3d580070912121423f84771be214ac1b185c30eda37c428b85e702320e142e8850101aa024c73d809b001e1e743ca8211081e0e5c25540d583420aac615409b8f4217ac04d86da815b39ec049409b891211dc67e83b70b0d00365ee80230126046408a8b191ac61e0c3b6800d00761c6401180930232045c11882d90eae04d413a8576801b1db437b873b011a003404d80230126046407b8786812f003c52d80d5146a17dc011893101be212404b8a5f131e0c2c71d8463118a295c52080ad14a60e9c0d38e4d149608cc26c40d59262037c424800f14b6263c06a88c481bf24c404b8a5f01c22f740078a5b0bee39bc520830b14ae39ac52582ef0046025c52f82c71c9a263c11983f31de2069c61040d5800e273c0078a5b0f4e2084483826d04f6297c4b8842d09bd025e0078cfd14b5003e498800f118a047451a80df09a621244e78907012d003e003810714a6003c52b87a7020210a450b87c90626035400840df823a003c52b893101c2037a083c9310f4e047451a800f14ae04ac26980d3118a273c04a810714820d641c38a4a8257003c52b812b01a62312095c12b1262047451a80e1012f289c04b8a5e8257273c08e8a3510920a44498400f993a1aa466689cf1262289c0fe8849139e047449880e1144e297c77c800f1189047601185ed1c9a11545bf41019262289c1608db501a6295a06fc38514bd025e00380dd0f4e34847708ccd04da09ec354838512e2295c26f8c9d085a296a037c3e5036900ee011809300de0344147812b0076) (q (ReplayFast.packedGroup 6 0x8ea019c275006600c45218093046d00ce51f8cfd131e09d407280d5021a09c407085ad147600cc433807304fa2182019c0230065043651f825b0fe9038606a8a3f19fa008c4fb80e11061035613a80d5021a071451f898f19fa239453c88a6838b09d408682bb0cf628ec284809b148504360498a0c81ab09d404980d5147e325c3548ccd04de275c07ec2bd1c39035613a8223012633f406a8a6d04e2360206ac2750446024c1e1899114c5024e13a81c5147e035404980fd021a219c4a583a314fa081615b86e8821b026c2f3826281fb024c06a81c5147e09d413f80fd1016094449d40fd84ea024c06a81c5147e0a3407e864b106103f606a8093051a2772049c0d5038a095404940d584a603546b681c504ea28fc4a589f714fa0af407e40d5838a09d451f82b104a6035428b8df1129627dc53e82a90a3a28ec17d8aa5072e1ba414a40d5856203542f381c504ea28fc4a589f714fa03f615480fd11ca0374374841b021a0e5c51d82fb154903560e28275147e03541348205042224644fb82030dd2229a102c5d10a02071451f85470d9a0da46928a3b1a5e081414ac0fd11c909a613a8397071628ec102894b13ee29f455282a90159035601181c504ea28fc0708919127608441f78397129202b40d380d4838b008c66f85eb056235fc28b80330382140467e898f04ea09a4405887d1296088c13f81c50cde35cc2a3839b071e252413e8a3a84d333f4521827504d20a3441889dd04460f0a146c27504fe084441083c310a109a667e898f08a214b413a855b0fe6229c46687f104f2023476f4255924e2714046883e8127008c2cd8a3f0a5a024c134887d04aa21f451f87f507462d0c2f388e5114e07ec466426984d209d451f883f004614b411183a3166a2cfc1ea83d7042e041c120805b8626016c14342698046249c07080fd8406290a049c0230b3628fc29680fd012621f43fa825581c2239414683850bce28ec1ce88df081e0952049c09304a620fa049c275147e024c64e86a9199a080c4a5869d14f9024e069884515521f2c04940fd947e0e8c07e86930d6a327418d8e370dc60fb421d836b147609a4146c09b11c909a610180d3155103f631f82950b3603f2101c28d0bce080a128c25102ed03f6074800d020e010401f80fd04d20ac40858926852b09d443e869d1199096e12d855a84fb0e9c41142798bd602b213ac0231455098e2968a3f14760f541fe4253804603844934251856a2462126c023146d08fe07282711d4508f62f58464847708447064131804e04c211cc0231465026e2f382048067026c019423780461a32112c0230529085e08a8119027108166f885d10b9e129c2bd800d03c1080e00685cf1be210d4112820281c7034410240518592008e0718051004608060d38b1a83d700e411e405181c6008c013805082730a0413a409b8bd6026c0b741138546093408940ab897233543048139196d02160f5808480f7374421c40018c9a195c30e807706ca02ac03f800100f506be18b82e6813739ac2e783cb013607020b8c1af042e27cc100897c82bb06cc205415982ba05620b2c17102c905665da823702b22b6211bc16b047508d60138486824b17e41458124845f110452641cd838e18f442341c994e2250c46b86b713d904b62bf858502a9038e07180231226008c071812d06b21702096c12d175a2e340e48b08825b07340ea812c839b2e140e68b0283df106c559415d976a05a40ae416595da059456c4193832608e209dc02f0c2604ea00ec01d092a0d44281411383de044a115c03b041708440e3c039012d0496216820b065215ec092403380660c8401381c681030ac432882508067071c661898f0012004c06b8027004200a467e822f044e13c41f8822701da0a7c5948c6b010230940ec803281032fc424e8aed044e029403c807f0102186c30c8c6d19aa194c0608d61169a2ed43268e3918e50116022804309ae3c720e3c98f038e036210cce7f0ba5083e27d81b284130a2c30a42038ba213ec0dd41c78bd60eda0e0c5eb0ba106f65a180ab1615057e5fc8bd902be2b720aec15d02e62b520dbc1bd16fd06b601b8010801709fc15c800a834306542dc81f8823b080c103885c814705cc05140e385ba2f72058cb7b175206dc5b040a18042004204dc4a705d500e6165803880c300ec18c8923058a282201cc20900c200e41298a32807308242f98a2d00c2180c01c83b30fee24946a58a2f117228ac06e8efc80c308240308a330be6098a030c209146e2494104841900c200ec01c8209080e286a030c0e3145900e61048039124a026c00680e100c228da01cc0390137200c104883d004600342ff80e3007620ec42081a10136211c2e8822b061609e442180a10a9e0e0404a8b468137082441e8d63107203940068235108a038c4208cfd1aee36a436d884b107e210c2ba81c080170b54336862d0015024e14681ac80fb083c01d40618bde01f201dc03b139a018408e89c280c3018441489110d72274401d8cfd139900ee01d80611052024c2f3809a812700ec03088290126026e4e880e11221024e2e78575070a1acc4e5407d838e173a030c07d0046270c04989cd138202c44df82b300c2106c138871b0c5a19b404d82d480c3024c4e6889f00c2034c4e540b180fa024c4e680a5047e271c48880b1138a) (ReplayFast.packedGroup 6 0x33e05282408047033c01140c7818e008a065c0cb0045085610a8022840f081c01140d581aa008a035c06b004501a60348022851f0eac0114227876a008a060c0c10045030e061802280c7018c01141bf844e008a02bc0570045026604c802280ab015401140bf817e008a089c1bf022506de0db8bae847f0aec11f422f845e0da20a9c4a104d102ae0a980aa800f069c0034277834e09da033c1a700cd0a1613c835c830f069c0c3428184f2174213ec1a705b109e60d3828e84bf069c1494259862e0bf212bc317060508f618b84f080670d0c0194233867600ca118c33d006508861d7803284370cd40194219866e00ca10bc2f7006508561de8032840f0ec401941eb865a00ca035c06b0065079e199803280bb0174019406580ca00ca0f2c425006507861888032839b0c3c01941cb886200ca0bdc41f03c9057e0068232824b069c13b85d082432b0c74b8ac8822b057c16d816b0b4102be3678548810b139c019407580660f1c0114067801a049202fc1a704f101661e28032807b019c011402d834e0a42015c3b9006500964328385005600944328cd913060fcc08a81a7042a08c2015c05f022a159c02c802b001e02bc01e886500ea160c66c805f19c212c408a81a709ba001c015857f00b2061c0da815509fe159c27a817b02960cbc01284250816175c2cd834d002200b40308c3718d2319c6078539010901d602f856700b212c408a800f034e174c16c80af036600ac66c8865022a109403a801080bf183402f40c9987a0b44299853d18e5017e258805f0ba604540d382d90365017e007802b10ca336402f8425022a0e52057c0af0192008a02fc8650056045466c832d1922017c01ec03d0021017e02c800f015101660d381dd130500960698864801f003c01282ff00ba0034008400f801e260a01bc25904ad003e4af8331066e009414e81cd06721834007800d034e00dc10a81f7192100de006822500be0042007c03700b2008c0e381a70526109416c81cb069a0f6c090822303c2090c00741e187360e8c11e8a48801f069c007829318da318c6378c591872123c2b584fd0af2308c2e482a50cce0ab2090c1a7049a0da41cd8c6d17de318c637848f099e048202cc05903a300340f44037801a069c10a8425006e07a20e6c025034e219466c898303ba076c174805f0399072e2c181ca839b04540f441a7834e0b9414040cd819a2b3a04bc33f012d06c61d6803282cb071c1cb84e282c710cc01941618d422b4a051c1650146058c0b08ada8353109c35f81e8832b079c01d417d868200ca0aec3bb006505260e3822104460bba09dc1e106f503164b084e5038e0bbc4b48887029225ba037c06f004e37d467785d280df01bc19040a9818a02a4011406f80de170207dc1d1038d03561e48032819b2cf40538b04812f0c8c0194023812e008c3f980cd01aa212c41d80d3108a0acc4018847038e21046fd831d0066081c65c8812812f035401187f3012e02b610b810701a602b4147829106be0d7473f82e705f20cb4199815c815b002405681390aba0b8c2e940ad81f608640d4409780461fcc00680e28047035442580cd015a17a4159827f084220ec0d880971bfa203c0e682ab04362e6c16b8b85108a07ac011817d032a062418a814b04fa2b345b38bab16ba092400b813a839b0a3c148835f06ba15d41f4837d06cd06c606a884b019a02b42f482b310760a140d8881106f221aa0d8c83b01aa212c15981b1101a097c1e141b1819a03544258285056620ec1cb82050aa2033406a884b015a0a141b186b50ce617a4159883b072e081413f851f05a9033606a884b08a20334377821700e61c0a056c0d510960acc2e88501107600345d782ab108e071c05682771082145c1cb81b1156903561598cfd07c614046f885170136211c0e38843039a035401d40cd819a064a1c0cead00650d9e236884486b33544697430d81ba09ec7514299861a00ca13ec0d30531081e0188838823b10ac01940cd819a00e41ac836708a209f41038279071903361b380390a3e0d9c425845100720e0441b811d04f203321c0c4510422086c039827910650d9e15982b1038e263c3f9884b04fe108418fc1c10a021b6c2ba85eb16be0b542c4866d0cde17743438d730a2e169c2a384cd06fa117401942c9859236dc194420f8d120e0404a8a7b11420c7c1b3419383821b6c25385eb1dba083c2f040238046064a0b8c02302e1072601181c88103008c040411d80460472076c02301d90e3e0118398869b008c1a6438d804616ba1c5c02307e90906011824086d7008c3904369804628b21b2c02315290d66011885c86ab008c54d4353804628ba1a8c02312850d160118a988653008c539430b8046236217dc02315390bbe011896485d7008c48042e18046232216fc02311110b760118a1a8597008c53042c9804629d2162c0230f750a7e011829e8567008c41e42a9804628c214ac02313dd0a3601189f084fb008c417427580462292134c023128d098e011894484b7008c49c42558046245a129c02312490946011887a83db008c53541c580462a7a0dbc1b7161506ee08b8f1d03ee131a0d8c03909a501a6034803283070cfc019410d8376173a036c06d0065038604a838b0a3a060c0f640939bfe00ca03dc07b036100ce0e38927012600cc50640d586d2)))) (q (q (ReplayFast.packedGroup 6 0x3cc0588b7b15a2025c0a8811d02ce2dac59f8b9f097e16f40fc86d1177e2f0c24d86410ca607d40c28bb080c703cc5bd8ba9010e018c5c48401003a2d8400b8bb901e602c408786410ca600e45bd80050c9a2dac59f8469012e05fc06780be810f0a8c0224083803a03cc5b080171772127400f80b1055e2ea2031c01d01e607fc0ef4017803a03cc03181df0166071c079801d02120d2403184cb01622d845bd81ff0106052c0df819703022b445b5801708ce047c3208647000a187404380bb0c4e02ba041c0830cae18740848349003a2d840798b7b010e2c1a041c01d16c20424583801b01e62dec03c834900c6128c0588199019e2dac04181a50c362f0466a849b1786154c5e2410980c60ce456880f3003a02c45b08b7b17520424583810b167e0474234813716d619141e7866517820ab41518e3c821303cc00e81de80c700745de80f3038e04240f184a9022639440798ba9003a02c40f18b0716c22ef4249801b024e191433282ad00c6046c3698bc503ca0f6c00e8b61177a124c13e85cb04662f0c0e685790ad20552089c01d01e604e2084c01d16c2124c26880f3003a2d845bd81e3160e12a40848349037104260148300803b069c00e40b38ac62f1200ec0b30212062c0798b7b03ba2efc27b8b0700f200746708bb8821302cc0ee8bbf01e62dec5d48ad102122e7c0948bbd012e05cc5e28ce102ea071c5b5852f005e2f040898e34825302cc0c681308213042411a8096821302cc0c48ce0812f2ef45688097177102ce0598b8900de03cc5bd8179032a2daa079c1c701e6073c08481d9064104260e380f316c22c1c5df81c302122b440858b3f023a074c0e380f316c2070c0848ad1160e042c59f811d177e125c0e7864119c601146588bc10a5e2ef42348b6b005e0f646ca8249057e01445d8411d82a205ac5b584691779042e04580a7018d04260e380f303862efc5838b610036073c2968109019e02fc59f80771cc6071c0798b61092e2c1c00d81cf024d04260e380f303862efc0cb8bbd0a5e32c45e040f3834e075c0ed8b8901662efc037819101e503e601c80ce816702cc01140f38a7e0dd2042c0390a5501ee08e845e80c72dec1528b96809f052c037404d854e0112025c299040e08c2022c04d009633f4022404b810a03e413d82dc808b289402280f90096096c19583288097289449180f9010a09ec0a5806f03fe011418685cd057a11144f14045809a011409a8a24808b0134213804b00c602140a5806f001a07a4022807b01820bc41be81c701ae03e408581f71a5e13bc35681e10cfe18b402784d102f501ee025804d00c6003467b80c7144a06a42c9810a80c701340068427010a052c025807b004201bc06181ad19ee164c0848a2480af018c02b801081e30a2c09f4085810a0f8c026408592c603c40798a25010a013413c80251852287c6fd8a2281e3012c0d38963037e0b440e14085809602141498a24810b013404281cb025203c42ba8209042104a6025806b034e06fc026808502160a2c0cf813d03a2288a084c257059503c6025806b034e06fc006804d010a072c19282ed02fa04a40f0801080bf0e5c0e3404b81f2017c078804b12c503c602f896301f20b7413d80f3144a071c6cc8c9680bf08fc16280f9038e03c45128c970d5a18b43548ccd07460134108828b0b26096c06e86950212021402f82b1197e07a211fc0f9038e03c45128c970d52333449180fd0075084603d8a0881e733f402640f180f601340338a0880f7013416e8cfd047d017e02681cb0652114407c8d2f0d5a18b420d82c901e61acc17680490aea1b2c0be404d81f20b74491805f009a282202fc1c7055609bc07c404d9452071c07c82dd04fe1084026805f08a2337c158807b00e60c7c10889de80f7017c66f82b105ba03e413f8421122a084418f405f81f20b742108a25009a017c49e8efb0d5a18b4343839704fe245410883590102145c55a85010ba615d4470405f81f20b74512827f009a03e406e85cd18f2111c4ef404d809a017c512404d809a01ec14280f905ba09fc1be82151a5e071c266830680f7013416e80f9128203740e38285042a0a3c544807b13d1013617486ad0d0e18b402680f905ba00b413c82b30aea0d7c47082171519013607c82dd083601341cf86ad0c5a03c4079827f01ba2502174c0f908360ba2119c233001e00ca174c31b038d0a4e08e829285cf0ac418f81c681f322dc07c898f14490b960288e2900c22d4207cc8b705ca32743548ccd05ba03e4491846b00750b960698a2285c71594067410b88a2042c16e42db80d602a2094c0b902520b4666381de84af1144085c23f141103e6491800d01f2015408340f981a20034069801101f209e4142802d06be0854256825681f3034c4c78a2501f20b7411f82d114ca291c6558a8d0832115c35486ab0d6a333433989e3057a083c21b810b150a25e40458313050d0b464c78a25047e282450f8dfb02c607843e4423f847e289406982d112460aec0188db515190b660ff806e85af14240e342d1849208da159c6b30aea00b211fc23f116d00f61458435007a3802155c27112460aec11f8e53053b103420f829380ea117a11fca250017071c124803b0422002c11f823712650a460198c5f0461099e14c8376814b02941334241814a0f4a04fc0a5013d) (ReplayFast.packedGroup 6 0x145c04082d50b4603cc0fe808682bb15d406980978d6603da017c02f00f202940518205008900be67e8096805b00bc0e34029805a00a200fc01f038d00e601c81c680cb00b403281c680c7071c016806280c3071c016806082b700b412c4159805a0a42007c02d001d055e016816481c303840e341558476071a02ec05d038d0546016822e829f0d8c0e3414d8536071a02cc059038d013e02781c6829700b4184414582da071a0a1c41d038d050601683fe8087010c0e3413f805a153209ec555038d04ee19381c6807f071c016803e82730b340e34037806e071a09bc453038d02f605e81c6826b0a0c0e34131863a071a097cc79038d04a66fb81c6824f056c0e3411f9302071a08eca67038d045e4fa81c6819303240e3411385a6071a088c297038d043e32e81c6821734fc0e341099c6e071a080cd3d038d03fe26781c681fb00b447340f7805a291a079c02d12a103ae016894e81c700b447540d5805a22f2067c02d0e91033601688ca819700b453740c58706071a05dc393038d02de1cd81c6816b15140e340b38a8e071a058c4d1038d02be26681c6815b00b44b440ab805a21fa053c51d038d02960168928814700b452440a1805a22a204bc097013f00b45264097812e071c210827f044617ac1c7831e812f071c04b842104fe01e404f845b02ee1ab431680a1011e0ad402240a184fe053204fc02d129e241c4fd4097805a01e4555841b08b61aa46668951005a03f44fe409180f2005a047c02d1235021e01689fc810700b4507407f805a0da203dc02d148901e60e3802d06fa0e8c1d0839b00f6292200ec01d00dd01de03a8262807b00f40374075805a0d9403981c4805f14b4017401f8a5a007a032c52d0149018e2968e7280c314b4120405d8a5a05c202cc52d0885013e2968414808714b4116403f8a5a148201bc52d19d500d6161803a80130044004813d19d900be25e84428057058c034823080270c4c04c8376800b004c0e08025198e077c0028013005601640d8807503d608640678e29006e3292014c091011a023c4fc4013800a004c10b80351305004e01a85d3005e009401a84ad03c6004c014800503d613fc0168241060a0dec004857c805f009401a81ab03c5004e002822102ba14b401a802f0052086c10c8025060a070c00480130ab208a42b2809f00c600fc65b86490d3e11f4021849309aa12d46464043891a135416784b3028a305a01fcb4515ba029c58a4035809e0d5c01a800500860884014821b0432079c0128ca5007e034c032857d019e1afc0ce859b0b660fca027c005008608841ab802903d608640548ca5019e00de00681e9050e017201ac03506ae329201ac035008600140f584a9074a003409d4035808e001402182210052033c0ec8219175e0d5c10d81eb03ce00941c4803f033a0e2c2be80350d7e15c401b8244807f00fc08b81e8808f00941904043800a08640148357048215842af821b004a2e2c04f803f00c900be014800504360864012814b008600a4002821b03d608640f38025005e009400282190436028c0a581eb03ce013a021c1a305c60452017c14b019e1594027810080530014103821501aa07ac10c81e70052011c02181bf005d010e02780430b3606ea021c1410286010c262815f0a420362027c2611e39011e01280050432086c03281bf005208540f581e7008e05640278ca501a60034112829f006e07dc12e8264809f001410a8982808f001410a860d0ba6009400282190436019406081bf005208540f581d9194a034c0068011008e03ac121806112c203141128051009e093a032c19b00dd0016014806509520012032c1af0ba5001e00385290249018e5978b57014e2bca02ec05100c20332027c04f183d014e6138c5a809f011415282a318ad00960168024803f17ac67e801e806b011401a81568073084c01d403585460a8460e402d850a09e41af802d07d200a406c802d035e079c1408219001a038c08285b7015900be6c180a8803f3414593401b80ca017400840198bd6177200ac02901b100161ab830080072d745ad82a516b1000600b80011722000c05b8b0a800700040a38023019600d40504001803e00e40008ad300062c2c06380151aca2dfc0db8079037e077403f8b630c3618640f986171792127c2348b6f142600140178053179a12f407b4003802e007c0e38bcb0a762f240008ad3175e2c2c00a81d5069e0d740df80030c36335433b8019177600a430684a3179e33b424d8b628003007c00b85d1161602fc5a18077025e2d8c100801b03b201fc5bf861b0c32000466a8bcd0936390c5e78b6f03e202ac0888bc9029e12f40d08ba4803f005c58581bd016a2b4c01a857c803b01ac0114017978a03cc00e80b116f6018c0278097015e190432980bb173e005c6f58e43178219343b88b3e802f02ec5cf80af0c8e19e404b804900c6013c0ff814b0072071c00e8b61002e2ee424e801f01e62dec5d484cb0b7a08f4059807b05e60bd45e185d306920f74043850101060a6c07f83610a9902ee05786410ca6025c031804f01e600740588b6116f605a40a78bbd16d6390c2348bc10c9a2cfa059c01d16c2005c5dc801f015e191c33c849d0072018c0a5823d05ea0f6c10e40af803a2d8400b8bb901e602c4163409780c6013c0a58039003a2d8400b8bb9003e)) (q (ReplayFast.packedGroup 6 0x10d40698df10bce0f8c50085170142140401684c10126006c03f402380d201ac069800d020e0344073802300c6058c0f08ecb0281008e0d380e700aa008c06381bf011601040188ecd0066262455680b1014e017a035c04500d201e404681fd00c218ec172868f040601ac556404b800e04fc025809b11d9012e00388af006604fc1ad804a800f11444c780690bd61b6c67e81c10aea1cbc12f827d04ee06cc28b807d008a001c23183b7044e23d403d88f0800f145c397809d11e2001c45988f503fa341c042407d838217ac4c7845100d233f439782770a2e09f412f81b305260e0404e88f0802701f4009400b8016004a04cc3590025025e1028012812b0554009401980320e1c009409386fe0062047c4eb00250216208801880f723a400c407788d6004a03acd21002501ce34e801280e304a4009406f823a0062035c117003101a6039801880bf044400c405d9bf6006202cc4470031013e13f8012809b02ec00c404780be006201bc2b5002500ce1058012803b0b540094015808e00540008033012200740d381bf010a127c2ec8d6d006d00ce0238091010a00540488001003a069c2e981bf0aa500560238299009a00cc0c1816303ca0052026c01d012202fc133404780f6006200ec019012201ec00e403d8456004a010c0991e01004e0098cfd0032008405b80130136025a010c01319fa008401e81a7037e0bba01ec0190472017c0d38021002637c404d83e30bce037c0ee802d011e0452010c0190042011400981a719fa37c404d838507c6179c28b8059005a013c28084c1199200f402f804700c232c46184047803200840d3801319fa026c1c28df10a2e0f8c016850100b2130401e805f1ada023c0788050807b0064009828d068a0bec093837f00d600ae0e5807e80430064026801300d2052401e805d0056017c2238df101360f8c28b84fb039200b40478071008e0082034c013008a37c41f185e7097613ec0d58247043d016e0a78018809b01446b680128097006404a81128057004c67e82388043072c0254013808a008400981c100ed004e00c8021002602ec015824d04a61144223826b00b61aac356867f0ba6027c2ba81370b120fdc2c58143009201341b5830b05c20f9c0f480d703ee00fc049404d8ba61ba4158804d19621792010c0190a02004c0d3824d00d201bc0108447026a07fc0a3805b00ae02a404c8011004e0c8202dc01908a2016a010c0190a02093400980af017600ac129806900ee1b6c2f58247104622ec0b78d41076e089c1b885170bb6100c0288075016a07fc054802108e60a2203ac0190d8a1b340958625061602f414a406f8a02004c126806900ea01dc411806f01f2089a03ac019088e0b6409a40138032069c015824d04a601a414c807500be028c13a81fb040e0074009808506ee06fc05f80a51c720b7c14f80ed02460832052c019049a01d4129805f0056028c13a81fb034e01a4103801d037e174c0528df503c502960d580190146093403a84190056094c03484ff010a101c13a404d848e0132051c01904a601d402f84470d6e00ea03ac069070201da015c0d3055200641268253131e028c03a805f088e0dcc3558691083201a401584070075028e00c8253131e01d402f824d088e0dcc355809f01a60aa204fc12b003100ae14c820706de00aa04ec019068e02dc1b683f91c1501a603481c10db617ac0b7825f076e013c2c34069803201a4022831900ee017c223803b013a0dcc354868904a6006408b8352813b0064034826903da0d54072811e80d301a404e80750032111c0a786a90d56083c01d4069803201a404e807500be111c0e4409d86a2006403480c504c60944134844706e6069c35486ad0d121a1c04b809d00c6095408780a70116036c0a282eb037e0b6a04ec019018a005a034c06904a501ee05d801680d3006403a805f00f6006403a805f012e00be07480d102c601a4082802f001a034c008806f03c209840ac80c11dad020e00c82c11c32053a03fc033000a05f203dc063002d016e05d8065002d006600c807e8063058c0ac40198062016c075801919fa03ca00cc05b00620064075405b8062016c051898f003233f407140198382097c2f58019052602bc00f8bc880b700c402280a3056e0064077829d19fa05447294031814a00c402280dd01de08140ab809b007605440974031806203dc06980d4806302940228031010600ec64e86a9199a1a7404580e1001a02ac06a807b013e041c098805b015900c60228249014a00c404e80f701a608dc07140ab813601ea049c1e90d7e031a042c2070125012e025817d039a0212050c27d0219023e00b80878186051c02b806e80fb01f45c0402f82c600ba036c1e5025a0faa017c06d0b5500a62e881250a02145c05940198032021c014802f05ae027a017c2bb0572023a014c02f00f200a2043c02f014500a604d85e700c238a40148b54805f33f4043801900fa263c01780cf015603cc0c9842105cd021e00c8cfd131e00bc072807d1dc20112017c27104e6038a00cc02f010e032c06680fd015601f403c859b0382011400c85010142145c0fe8635016503364c780a28197032c4c780cc810f021c041409780c2005a043c02f01aa011403e80790406057406985d301ee052c04b8501081e1aa435a86af029a33343398d730166) (q (ReplayFast.packedGroup 5 0x14407c806700521b0c3678ccd0ce601d4047801c801300e4004811b02323a12004c0010012091c36d400980722e1400982a5000217ac0928cb11835000e45d80018002000c022809100c2026c00c8007007201e404b801b011e0262001c001012200b40304001834e0114004846f08f612cc00585e71be20e141f182371a0a130c26082491992331c01d8033043e00c4000800f02b600aa000c1a7177600040018bc916de124406180c107520482005c141001211e4005802f035606d2005c0450046002c00480070032069c280805b0d5e35cc356862d0836025c02c80f502060fec02480150022390409e81390996331c0e6807f03ca036401381df037e23f200ac00700b61ab43438097002a0404499401192a6025448f4009804a01140068035006e002412f827d030e06cc2b9834b0b96177c15880070046002c0a0803d0131002e00c8011000d00260d38045038602e400580088023013c047809714b9002e00c81a707c6070c2e981b5017200341f9818f0b3607dc65881ab002203ec73f8021007e018c0f24009800e0f8c2e984af004600340a08097001624842cd8009011100de00c8035004a011401b83e3038606d4076829f008632c406440378032003412f827d030e06cc2b9834b0b9603b414f8c6518b6331c6134035834e00640068025008a06fc017825f04fa061c0ec81b30ae60d2c2e580ed053e014c632402f8032069c0038031037e07fc1f181e3004603b46588081005d00c60d381bf03ba37d42e94025834e011401281bf0266001c0ff850104be09f412584bb004600c401a803702a6247447d842101fe0532018c019000e03b4011802f81320502012c247097605040038019008a091c25d8023026609f408d809700b6023c35681ef0d0e0fec499810b198e077c012806d1e21008e0238140803303bc003c00710ee001c00c4015840e005200cc98f125e0064022401b806e00ea00cc019131e011c00b806502c6016408486b50ce600e4068800d003600ec0af803704da007200cc04701a60034068810700aa00ec019892d00ba36dc0b181e102b20bb40be8207099604ec49540078076008c02d86a9199a01dc0228023000e016c3548ccd00e6022c35a86730106006400a8207005e01c402e800d116a230404d81e901da0c4c02b82868033001c011802f003222fa017c05b00321aa46668047006201dc022801701062844031802e8063010404d80308083005402d800d00661abc6b986a9199a01dc103806f020e145c0104031802a016c3548ccd006201dc103403181a6017452c4023800e012c011802d81360502011c1a700d2008c3be8a0713fe) (ReplayFast.packedGroup 1 0x2000c149804d002e021c0d38001009a005c00285eb0382058412f801e8007011400085eb0002001c00c800900060ac401c8079001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19754 : (runProg 6 (evenMask 217) (s19754,get4 s19754 0) p19754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s19754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4770 u79 79) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1202,(R Z5572 u87 87),Z1202,Z1202⟩,⟨(R u107 Z2229 107),(R Z7500 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z269 u14 14),(R Z4932 u79 79),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1433,(R Z5728 u93 93),Z1433,Z1433⟩,⟨(R u113 Z2515 113),(R Z7826 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨(R u74 Z607 74),(R Z5198 u79 79),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1780,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1780,Z1780⟩,Z2734,Z4016⟩,⟨⟨Z1022,Z5385,Z1022,Z1022⟩,⟨Z2051,(R (R Z7332 u16 16) u80 80),Z2051,Z2051⟩,(R u126 Z2983 126),(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4805,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1220,(R (R (R Z5601 u26 26) u90 90) u93 93),Z1220,Z1220⟩,⟨(R u43 Z2252 43),Z7590,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3392⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z4967 u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1467,Z5790,Z1467,Z1467⟩,(R u113 Z2550 113),Z3722⟩,⟨⟨(R Z905 u26 26),(R (R (R Z5235 u26 26) u79 79) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1850,(R (R Z6973 u70 70) u94 94),Z1850,Z1850⟩,(R u127 Z2815 127),Z4082⟩,⟨⟨Z1044,(R (R Z5439 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2068,(R (R Z7357 u16 16) u80 80),Z2068,Z2068⟩,Z3061,(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4830 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1252 u87 87),(R (R Z5621 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u45 Z2309 45),(R Z7656 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3488⟩,⟨⟨Z389,(R (R Z4985 u26 26) u90 90),Z389,Z389⟩,⟨Z1584,(R Z6719 u70 70),Z1584,Z1584⟩,(R u113 Z2613 113),Z3825⟩,⟨⟨(R Z983 u87 87),(R (R Z5265 u79 79) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,(R (R Z7065 u16 16) u80 80),Z1887,Z1887⟩,Z2859,(R Z4208 u79 79)⟩,⟨⟨Z1105,(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),Z1105,Z1105⟩,⟨Z2090,(R (R Z7385 u16 16) u80 80),Z2090,Z2090⟩,Z3100,(R Z4536 u93 93)⟩⟩,⟨⟨⟨Z178,Z4868,Z178,Z178⟩,⟨Z1394,(R Z5653 u93 93),Z1394,Z1394⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z7733 u94 94),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,Z3589⟩,⟨⟨(R u43 Z525 43),Z5024,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6796,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2671,Z3863⟩,⟨⟨Z1000,(R (R Z5340 u26 26) u90 90),Z1000,Z1000⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z7301 u16 16) u80 80),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z2882,Z4292⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R Z5535 u87 87) u93 93),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2177 u10 10),(R Z7422 u64 64),(R Z2177 u10 10),(R Z2177 u10 10)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4774 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1206,(R (R (R Z5587 u26 26) u90 90) u93 93),Z1206,Z1206⟩,⟨(R u107 Z2240 107),Z7507,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨(R Z273 u14 14),Z4942,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1447,(R Z5735 u93 93),Z1447,Z1447⟩,⟨(R u113 Z2519 113),Z7837,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5214 u79 79),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u43 Z1789 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2771 126),Z4032⟩,⟨⟨Z1026,Z5409,Z1026,Z1026⟩,⟨Z2056,(R (R Z7337 u16 16) u80 80),Z2056,Z2056⟩,Z2999,(R (R (R Z4428 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4813 u26 26) u87 87) u90 90),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1240,(R (R (R Z5605 u26 26) u90 90) u93 93),Z1240,Z1240⟩,⟨(R u107 Z2272 107),(R Z7601 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3432⟩,⟨⟨Z356,(R Z4971 u87 87),Z356,Z356⟩,⟨(R Z1490 u13 13),Z5804,(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨Z921,(R (R (R Z5239 u26 26) u79 79) u90 90),Z921,Z921⟩,⟨Z1862,(R Z6996 u70 70),Z1862,Z1862⟩,(R u127 Z2830 127),Z4100⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R Z5455 u93 93),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨Z2078,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2078,Z2078⟩,(R Z3075 u64 64),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4834 u26 26) u90 90),Z141,Z141⟩,⟨Z1360,(R (R Z5627 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u45 Z2334 45),Z7675,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨(R Z402 u70 70),Z4992,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z6747 u64 64),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,Z2626,Z3829⟩,⟨⟨(R Z988 u87 87),(R Z5277 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,Z7112,Z1943,Z1943⟩,(R Z2865 u64 64),(R Z4222 u79 79)⟩,⟨⟨Z1109,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1109,Z1109⟩,⟨Z2094,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2094,Z2094⟩,Z3104,Z4596⟩⟩,⟨⟨⟨Z185,Z4878,Z185,Z185⟩,⟨Z1411,(R Z5660 u93 93),Z1411,Z1411⟩,⟨(R u49 Z2491 49),Z7745,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3613⟩,⟨⟨(R u107 Z548 107),Z5032,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6824,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2675,Z3875⟩,⟨⟨Z1004,(R (R Z5344 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2017,(R (R Z7312 u16 16) u80 80),Z2017,Z2017⟩,Z2893,(R (R Z4318 u26 26) u90 90)⟩,⟨⟨Z1154,(R (R Z5539 u87 87) u93 93),Z1154,Z1154⟩,⟨(R u74 Z2201 74),Z7429,(R u74 Z2201 74),(R u74 Z2201 74)⟩,(R u127 (R u126 Z3292 126) 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R Z4780 u79 79),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1210,(R (R Z5591 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u43 Z2244 43),Z7525,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3339⟩,⟨⟨Z310,Z4954,Z310,Z310⟩,⟨Z1457,Z5754,Z1457,Z1457⟩,(R u49 Z2525 49),Z3686⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5222 u26 26) u79 79) u87 87) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z6937 u70 70) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 Z2778 126),Z4062⟩,⟨⟨Z1031,(R Z5426 u87 87),Z1031,Z1031⟩,⟨Z2060,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2060,Z2060⟩,(R u107 Z3033 107),(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4817 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1244,(R (R Z5611 u26 26) u90 90),Z1244,Z1244⟩,⟨(R u107 Z2276 107),(R Z7622 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3437⟩,⟨⟨Z363,(R Z4975 u87 87),Z363,Z363⟩,⟨Z1572,(R (R Z6247 u16 16) u80 80),Z1572,Z1572⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5243 u26 26) u79 79) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1867,(R (R Z7054 u16 16) u80 80),Z1867,Z1867⟩,Z2843,Z4112⟩,⟨⟨Z1097,Z5478,Z1097,Z1097⟩,⟨Z2082,(R (R Z7371 u16 16) u80 80),Z2082,Z2082⟩,Z3082,(R Z4472 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4850 u93 93),Z162,Z162⟩,⟨Z1383,(R (R Z5633 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2435,Z7682,Z2435,Z2435⟩,Z3506⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R Z5007 u93 93),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2647,Z3843⟩,⟨⟨Z992,(R Z5289 u79 79),Z992,Z992⟩,⟨Z1962,Z7146,Z1962,Z1962⟩,Z2870,(R Z4240 u79 79)⟩,⟨⟨Z1113,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1113,Z1113⟩,⟨Z2098,Z7399,Z2098,Z2098⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4608⟩⟩,⟨⟨⟨Z189,Z4894,Z189,Z189⟩,⟨Z1419,(R Z5710 u93 93),Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z7759,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5039,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1746,(R Z6868 u64 64),Z1746,Z1746⟩,Z2679,(R Z3984 u79 79)⟩,⟨⟨Z1008,(R (R Z5348 u26 26) u90 90),Z1008,Z1008⟩,⟨Z2032,(R (R Z7320 u16 16) u80 80),Z2032,Z2032⟩,(R u113 Z2934 113),(R (R Z4378 u87 87) u93 93)⟩,⟨⟨Z1160,(R Z5546 u87 87),Z1160,Z1160⟩,⟨(R u43 Z2214 43),Z7448,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 Z3297 127),(R Z4737 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4799 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1215,(R (R Z5595 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u43 Z2248 43),(R Z7569 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372⟩,⟨⟨Z333,Z4959,Z333,Z333⟩,⟨(R Z1462 u90 90),Z5769,(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u49 Z2530 49),Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5226 u79 79) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R Z6959 u70 70),Z1841,Z1841⟩,Z2791,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨Z1035,(R (R Z5434 u26 26) u90 90),Z1035,Z1035⟩,⟨Z2064,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2064,Z2064⟩,(R u127 (R u107 Z3042 107) 127),(R (R Z4440 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4826 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1248 u87 87),(R (R Z5617 u26 26) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 Z2298 45),Z7646,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨Z372,(R (R Z4981 u26 26) u90 90),Z372,Z372⟩,⟨Z1577,(R (R (R Z6291 u16 16) u64 64) u80 80),Z1577,Z1577⟩,(R u49 Z2579 49),Z3794⟩,⟨⟨Z959,(R (R Z5258 u79 79) u93 93),Z959,Z959⟩,⟨Z1879,(R (R Z7058 u16 16) u80 80),Z1879,Z1879⟩,Z2850,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z1101,Z5496,Z1101,Z1101⟩,⟨Z2086,(R (R Z7377 u16 16) u80 80),Z2086,Z2086⟩,Z3093,Z4504⟩⟩,⟨⟨⟨Z174,(R Z4856 u93 93),Z174,Z174⟩,⟨Z1390,(R (R Z5640 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R Z2459 u16 16) u64 64),Z7691,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3540⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),Z5015,(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨Z1656,Z6783,Z1656,Z1656⟩,Z2661,Z3858⟩,⟨⟨Z996,(R (R (R Z5327 u26 26) u87 87) u90 90),Z996,Z996⟩,⟨(R (R Z1990 u101 101) u110 110),(R (R Z7294 u16 16) u80 80),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,Z2876,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨Z1125,(R Z5528 u87 87),Z1125,Z1125⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u127 Z3246 127),Z4628⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4926 u79 79) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1423,(R Z5719 u93 93),Z1423,Z1423⟩,⟨(R u113 Z2511 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R Z590 u16 16),Z5048,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1769,(R (R Z6892 u70 70) u94 94),Z1769,Z1769⟩,(R u49 Z2694 49),(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1018,(R Z5367 u93 93),Z1018,Z1018⟩,⟨(R Z2047 u111 111),(R (R Z7325 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2971 u26 26) u62 62),(R Z4392 u87 87)⟩,⟨⟨Z1167,(R Z5559 u87 87),Z1167,Z1167⟩,⟨(R u43 Z2223 43),(R Z7482 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3302 126),Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4771 u26 26) u79 79) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1203,(R Z5573 u87 87),Z1203,Z1203⟩,⟨(R u107 Z2230 107),Z7501,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3307⟩,⟨⟨Z270,(R Z4933 u79 79),Z270,Z270⟩,⟨Z1444,(R Z5729 u93 93),Z1444,Z1444⟩,⟨(R u113 Z2516 113),Z7833,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3658⟩,⟨⟨Z611,(R (R (R Z5209 u26 26) u79 79) u90 90),Z611,Z611⟩,⟨Z1781,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z1781,Z1781⟩,(R Z2759 u62 62),Z4018⟩,⟨⟨Z1023,Z5386,Z1023,Z1023⟩,⟨Z2052,(R (R Z7333 u16 16) u80 80),Z2052,Z2052⟩,(R u126 Z2984 126),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1221,(R (R (R Z5602 u26 26) u90 90) u93 93),Z1221,Z1221⟩,⟨(R u107 Z2269 107),Z7591,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3395⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (R Z4968 u87 87) u93 93),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1468,Z5792,Z1468,Z1468⟩,(R u113 Z2551 113),Z3724⟩,⟨⟨Z906,(R (R (R (R Z5236 u26 26) u79 79) u90 90) u93 93),Z906,Z906⟩,⟨Z1853,(R Z6976 u70 70),Z1853,Z1853⟩,(R u127 Z2818 127),Z4084⟩,⟨⟨Z1064,(R (R Z5440 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2069,(R (R Z7359 u16 16) u80 80),Z2069,Z2069⟩,Z3067,(R (R Z4451 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4831 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R Z5622 u26 26) u90 90),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7659 u64 64) u94 94),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3491⟩,⟨⟨Z398,(R (R Z4986 u26 26) u90 90),Z398,Z398⟩,⟨Z1586,(R (R Z6730 u64 64) u70 70),Z1586,Z1586⟩,(R u113 Z2614 113),Z3826⟩,⟨⟨(R Z984 u87 87),(R Z5270 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1888,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1888,Z1888⟩,(R Z2861 u64 64),(R (R Z4212 u79 79) u93 93)⟩,⟨⟨Z1106,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1106,Z1106⟩,⟨Z2091,(R (R Z7386 u16 16) u80 80),Z2091,Z2091⟩,Z3101,Z4572⟩⟩,⟨⟨⟨Z179,Z4871,Z179,Z179⟩,⟨Z1395,(R Z5654 u93 93),Z1395,Z1395⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z7735 u94 94),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,Z3601⟩,⟨⟨(R u43 Z530 43),Z5025,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6801,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2672,Z3864⟩,⟨⟨Z1001,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1001,Z1001⟩,⟨Z1996,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1996,Z1996⟩,Z2884,Z4296⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z5536 u87 87) u93 93),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2178 u10 10),Z7424,(R Z2178 u10 10),(R Z2178 u10 10)⟩,(R u127 (R Z3262 u111 111) 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4775 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1207,(R (R Z5588 u26 26) u90 90),Z1207,Z1207⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7511 u64 64),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3325⟩,⟨⟨Z300,Z4946,Z300,Z300⟩,⟨Z1448,(R Z5739 u93 93),Z1448,Z1448⟩,⟨(R u113 Z2521 113),Z7843,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5215 u79 79),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1807,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1807,Z1807⟩,(R u126 Z2774 126),Z4036⟩,⟨⟨Z1027,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1027,Z1027⟩,⟨Z2057,(R (R Z7338 u16 16) u80 80),Z2057,Z2057⟩,(R u43 Z3009 43),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4814 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1241,(R (R Z5608 u26 26) u90 90),Z1241,Z1241⟩,⟨(R u107 Z2273 107),(R (R Z7604 u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3433⟩,⟨⟨Z357,(R Z4972 u87 87),Z357,Z357⟩,⟨Z1521,Z5829,Z1521,Z1521⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5240 u26 26) u79 79) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1863,(R (R Z7005 u70 70) u94 94),Z1863,Z1863⟩,(R Z2836 u87 87),Z4104⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R Z5460 u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z2079,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2079,Z2079⟩,Z3076,(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z4835 u26 26) u90 90),Z158,Z158⟩,⟨Z1362,(R (R Z5628 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7678,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4994,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1625,(R (R Z6767 u16 16) u80 80),Z1625,Z1625⟩,Z2628,Z3830⟩,⟨⟨Z989,(R Z5282 u79 79),Z989,Z989⟩,⟨Z1955,(R Z7117 u64 64),Z1955,Z1955⟩,(R Z2866 u64 64),(R Z4224 u79 79)⟩,⟨⟨Z1110,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1110,Z1110⟩,⟨Z2095,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2095,Z2095⟩,(R u126 Z3195 126),Z4598⟩⟩,⟨⟨⟨Z186,Z4879,Z186,Z186⟩,⟨Z1412,Z5669,Z1412,Z1412⟩,⟨(R u49 Z2495 49),Z7749,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩,⟨⟨(R u107 Z558 107),Z5033,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6842,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2676,Z3881⟩,⟨⟨Z1005,(R (R Z5345 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2018,(R (R Z7314 u16 16) u80 80),Z2018,Z2018⟩,(R u49 Z2902 49),(R (R Z4320 u26 26) u90 90)⟩,⟨⟨Z1155,(R Z5542 u87 87),Z1155,Z1155⟩,⟨(R (R Z2202 u105 105) u110 110),Z7430,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,(R u127 (R u126 Z3293 126) 127),Z4700⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4786 u26 26) u90 90),Z35,Z35⟩,⟨Z1211,(R (R Z5592 u26 26) u90 90),Z1211,Z1211⟩,⟨(R u43 Z2245 43),Z7526,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3351⟩,⟨⟨Z314,(R Z4955 u93 93),Z314,Z314⟩,⟨Z1458,Z5762,Z1458,Z1458⟩,(R u49 Z2526 49),Z3688⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5223 u79 79) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6942 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u126 Z2780 126),Z4064⟩,⟨⟨Z1032,(R (R Z5431 u26 26) u90 90),Z1032,Z1032⟩,⟨Z2061,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2061,Z2061⟩,(R u107 Z3035 107),(R (R Z4437 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4818 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1245,(R (R Z5612 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u107 Z2277 107),(R Z7626 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3439⟩,⟨⟨Z365,(R Z4976 u87 87),Z365,Z365⟩,⟨Z1573,(R (R Z6261 u16 16) u80 80),Z1573,Z1573⟩,Z2575,Z3763⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5244 u26 26) u79 79) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1874,(R (R Z7055 u16 16) u80 80),Z1874,Z1874⟩,Z2844,(R Z4192 u79 79)⟩,⟨⟨Z1098,Z5483,Z1098,Z1098⟩,⟨Z2083,(R (R Z7372 u16 16) u80 80),Z2083,Z2083⟩,Z3085,Z4476⟩⟩,⟨⟨⟨Z164,(R Z4851 u93 93),Z164,Z164⟩,⟨Z1385,(R (R Z5634 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2456 u64 64),(R Z7686 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3517⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z5008 u93 93),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2648,Z3847⟩,⟨⟨Z993,(R Z5295 u79 79),Z993,Z993⟩,⟨Z1964,Z7158,Z1964,Z1964⟩,Z2871,(R Z4244 u79 79)⟩,⟨⟨Z1114,(R (R Z5521 u87 87) u93 93),Z1114,Z1114⟩,⟨Z2099,Z7401,Z2099,Z2099⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4612⟩⟩,⟨⟨⟨Z192,(R Z4922 u79 79),Z192,Z192⟩,⟨Z1420,(R Z5711 u93 93),Z1420,Z1420⟩,⟨(R u113 Z2508 113),Z7760,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z5043,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1754,(R Z6877 u64 64),Z1754,Z1754⟩,Z2680,Z3992⟩,⟨⟨Z1009,(R (R Z5349 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2041,(R (R Z7321 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z2942 u105 105) u125 125),(R (R Z4380 u87 87) u93 93)⟩,⟨⟨Z1161,(R Z5547 u87 87),Z1161,Z1161⟩,⟨(R u43 Z2216 43),(R Z7452 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 Z3298 127),(R (R Z4738 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1216,(R (R (R Z5598 u26 26) u90 90) u93 93),Z1216,Z1216⟩,⟨(R u43 Z2249 43),(R Z7577 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3375⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),Z4962,(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨(R Z1463 u90 90),Z5771,(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R u49 Z2531 49),Z3716⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5227 u79 79) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1843,(R (R Z6962 u70 70) u94 94),Z1843,Z1843⟩,Z2794,(R (R Z4071 u26 26) u90 90)⟩,⟨⟨Z1038,(R (R Z5436 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2065,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2065,Z2065⟩,(R u127 (R u107 Z3044 107) 127),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4827 u26 26) u90 90) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1249 u87 87),(R (R Z5618 u26 26) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u45 Z2299 45),Z7647,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨(R Z377 u16 16),(R (R Z4982 u26 26) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1578,(R Z6649 u64 64),Z1578,Z1578⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨Z960,(R (R Z5259 u79 79) u93 93),Z960,Z960⟩,⟨Z1884,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1884,Z1884⟩,Z2852,(R (R (R Z4202 u26 26) u79 79) u90 90)⟩,⟨⟨Z1102,Z5500,Z1102,Z1102⟩,⟨Z2087,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2087,Z2087⟩,Z3094,(R Z4514 u93 93)⟩⟩,⟨⟨⟨Z175,Z4860,Z175,Z175⟩,⟨Z1391,(R (R Z5643 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7696 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3572⟩,⟨⟨Z512,Z5021,Z512,Z512⟩,⟨Z1658,Z6788,Z1658,Z1658⟩,Z2663,Z3859⟩,⟨⟨Z997,(R Z5328 u87 87),Z997,Z997⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R Z7296 u16 16) u80 80),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,Z2878,Z4268⟩,⟨⟨Z1128,(R (R Z5532 u87 87) u93 93),Z1128,Z1128⟩,⟨Z2155,Z7411,Z2155,Z2155⟩,(R u127 Z3255 127),Z4632⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4927 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1430,(R Z5721 u93 93),Z1430,Z1430⟩,⟨(R u113 Z2512 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z5194 u79 79) u87 87),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1771,(R Z6895 u70 70),Z1771,Z1771⟩,(R u113 Z2708 113),Z4004⟩,⟨⟨Z1019,(R Z5368 u93 93),Z1019,Z1019⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z7326 u16 16) u80 80),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R u126 Z2973 126),(R Z4400 u87 87)⟩,⟨⟨Z1169,(R Z5561 u87 87),Z1169,Z1169⟩,⟨(R u43 Z2224 43),(R Z7485 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3303 126),Z4747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4772 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1204,(R Z5577 u87 87),Z1204,Z1204⟩,⟨(R u107 Z2238 107),(R Z7503 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3309⟩,⟨⟨(R Z271 u14 14),(R Z4938 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1445,(R Z5732 u93 93),Z1445,Z1445⟩,⟨(R u113 Z2517 113),Z7834,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩,⟨⟨(R Z616 u80 80),(R Z5210 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1782,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1782,Z1782⟩,(R u126 Z2762 126),Z4020⟩,⟨⟨Z1024,Z5393,Z1024,Z1024⟩,⟨Z2054,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2054,Z2054⟩,(R u126 Z2989 126),(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4809,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R (R (R Z5603 u26 26) u90 90) u93 93),Z1238,Z1238⟩,⟨(R u107 Z2270 107),Z7592,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3397⟩,⟨⟨Z353,(R Z4969 u87 87),Z353,Z353⟩,⟨Z1471,Z5793,Z1471,Z1471⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5237 u26 26) u79 79) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1856,(R Z6978 u70 70),Z1856,Z1856⟩,(R u127 Z2821 127),Z4088⟩,⟨⟨Z1065,(R Z5443 u93 93),Z1065,Z1065⟩,⟨Z2076,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2076,Z2076⟩,(R Z3073 u64 64),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4832 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1304 u73 73) u90 90),(R (R Z5625 u26 26) u90 90),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u45 Z2330 45),Z7673,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3493⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4987 u26 26) u90 90),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1589,(R (R Z6732 u16 16) u80 80),Z1589,Z1589⟩,(R u113 Z2616 113),Z3827⟩,⟨⟨(R Z985 u87 87),(R Z5272 u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1889,(R Z7081 u64 64),Z1889,Z1889⟩,Z2863,(R Z4216 u79 79)⟩,⟨⟨Z1107,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1107,Z1107⟩,⟨Z2092,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2092,Z2092⟩,Z3102,Z4576⟩⟩,⟨⟨⟨Z182,Z4872,Z182,Z182⟩,⟨Z1409,(R Z5657 u93 93),Z1409,Z1409⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7740 u64 64) u94 94),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3602⟩,⟨⟨(R u43 Z531 43),Z5026,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6805 u64 64),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2673,Z3866⟩,⟨⟨Z1002,(R (R Z5342 u26 26) u90 90),Z1002,Z1002⟩,⟨Z2006,(R (R Z7308 u16 16) u80 80),Z2006,Z2006⟩,Z2886,Z4300⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z5537 u87 87) u93 93),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u74 Z2196 74),(R Z7425 u94 94),(R u74 Z2196 74),(R u74 Z2196 74)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4776 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1208,(R (R Z5589 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2242,(R Z7522 u94 94),Z2242,Z2242⟩,Z3328⟩,⟨⟨Z308,Z4948,Z308,Z308⟩,⟨Z1449,(R Z5740 u93 93),Z1449,Z1449⟩,⟨(R u49 Z2523 49),(R Z7850 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3683⟩,⟨⟨(R Z749 u16 16),(R Z5218 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6933 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2775 126),Z4040⟩,⟨⟨Z1028,(R (R Z5420 u87 87) u93 93),Z1028,Z1028⟩,⟨Z2058,(R (R Z7339 u16 16) u80 80),Z2058,Z2058⟩,(R u107 Z3028 107),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4815 u87 87) u93 93),Z88,Z88⟩,⟨Z1242,(R (R Z5609 u26 26) u90 90),Z1242,Z1242⟩,⟨(R u107 Z2274 107),(R Z7611 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3434⟩,⟨⟨Z359,(R Z4973 u87 87),Z359,Z359⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5844,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5241 u26 26) u79 79) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1864,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1864,Z1864⟩,Z2840,Z4108⟩,⟨⟨Z1095,Z5473,Z1095,Z1095⟩,⟨Z2080,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2080,Z2080⟩,(R Z3077 u64 64),(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z4838 u93 93),Z159,Z159⟩,⟨Z1365,(R (R Z5629 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7679,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨(R Z404 u80 80),(R Z5003 u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1627,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1627,Z1627⟩,Z2645,Z3831⟩,⟨⟨Z990,(R Z5285 u79 79),Z990,Z990⟩,⟨Z1956,Z7132,Z1956,Z1956⟩,Z2867,(R Z4232 u79 79)⟩,⟨⟨Z1111,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1111,Z1111⟩,⟨Z2096,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2096,Z2096⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4600⟩⟩,⟨⟨⟨Z187,Z4884,Z187,Z187⟩,⟨Z1413,Z5677,Z1413,Z1413⟩,⟨(R u49 Z2505 49),Z7754,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z5037,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,⟨Z1731,Z6843,Z1731,Z1731⟩,Z2677,Z3976⟩,⟨⟨Z1006,(R (R Z5346 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2020,(R (R Z7317 u16 16) u80 80),Z2020,Z2020⟩,(R u113 Z2921 113),(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z1158,(R Z5544 u87 87),Z1158,Z1158⟩,⟨(R u43 Z2212 43),(R Z7433 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 (R u126 Z3294 126) 127),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4791,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1212,(R (R Z5593 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u43 Z2246 43),(R Z7560 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3352⟩,⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R Z1460 u90 90),Z5763,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2528 49),Z3707⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5224 u79 79) u87 87) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z6945 u64 64) u70 70),Z1833,Z1833⟩,Z2783,(R Z4068 u87 87)⟩,⟨⟨Z1033,(R (R (R Z5432 u26 26) u90 90) u93 93),Z1033,Z1033⟩,⟨Z2062,(R (R Z7345 u16 16) u80 80),Z2062,Z2062⟩,(R u127 (R u107 Z3037 107) 127),(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4821 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1246,(R (R Z5613 u26 26) u90 90),Z1246,Z1246⟩,⟨(R u107 Z2278 107),(R Z7629 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3460⟩,⟨⟨Z366,(R (R Z4979 u26 26) u90 90),Z366,Z366⟩,⟨Z1574,(R (R Z6263 u16 16) u80 80),Z1574,Z1574⟩,(R u49 Z2576 49),Z3764⟩,⟨⟨Z941,(R (R Z5247 u79 79) u93 93),Z941,Z941⟩,⟨Z1875,(R (R Z7056 u16 16) u80 80),Z1875,Z1875⟩,Z2846,(R Z4194 u79 79)⟩,⟨⟨Z1099,Z5485,Z1099,Z1099⟩,⟨Z2084,(R (R Z7374 u16 16) u80 80),Z2084,Z2084⟩,Z3089,Z4492⟩⟩,⟨⟨⟨Z172,(R Z4854 u93 93),Z172,Z172⟩,⟨Z1387,(R (R Z5638 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2457 u16 16),(R Z7688 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3519⟩,⟨⟨(R u74 Z500 74),(R Z5009 u93 93),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6779,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2651,Z3849⟩,⟨⟨Z994,(R (R Z5314 u26 26) u90 90),Z994,Z994⟩,⟨Z1967,(R Z7162 u64 64),Z1967,Z1967⟩,Z2872,(R (R Z4261 u26 26) u90 90)⟩,⟨⟨Z1115,(R Z5522 u87 87),Z1115,Z1115⟩,⟨Z2100,Z7405,Z2100,Z2100⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4624⟩⟩,⟨⟨⟨Z193,(R (R Z4923 u79 79) u87 87),Z193,Z193⟩,⟨Z1421,(R Z5712 u93 93),Z1421,Z1421⟩,⟨(R u113 Z2509 113),(R Z7762 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5044,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1755,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1755,Z1755⟩,Z2681,(R Z3996 u87 87)⟩,⟨⟨Z1016,Z5353,Z1016,Z1016⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z2946,(R Z4384 u87 87)⟩,⟨⟨Z1162,(R Z5555 u87 87),Z1162,Z1162⟩,⟨(R u43 Z2219 43),(R Z7457 u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u127 Z3299 127),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1218,(R (R (R Z5599 u26 26) u90 90) u93 93),Z1218,Z1218⟩,⟨(R u43 Z2250 43),(R Z7587 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3378⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4963,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1464,Z5774,Z1464,Z1464⟩,(R u49 Z2532 49),Z3719⟩,⟨⟨Z883,(R (R Z5230 u79 79) u87 87),Z883,Z883⟩,⟨Z1847,(R Z6967 u70 70),Z1847,Z1847⟩,Z2797,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z1039,(R (R Z5437 u26 26) u90 90),Z1039,Z1039⟩,⟨Z2066,(R (R Z7354 u16 16) u80 80),Z2066,Z2066⟩,(R u107 Z3045 107),(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4828 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1250 u87 87),(R (R Z5619 u26 26) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u45 Z2300 45),Z7648,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩,⟨⟨(R Z378 u16 16),(R (R Z4983 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1580,(R Z6713 u70 70),Z1580,Z1580⟩,(R u113 Z2602 113),Z3816⟩,⟨⟨Z970,(R (R Z5260 u79 79) u93 93),Z970,Z970⟩,⟨Z1885,(R (R Z7060 u16 16) u80 80),Z1885,Z1885⟩,Z2853,(R (R (R Z4204 u26 26) u79 79) u90 90)⟩,⟨⟨Z1103,Z5503,Z1103,Z1103⟩,⟨Z2088,(R (R Z7383 u16 16) u80 80),Z2088,Z2088⟩,Z3096,(R Z4516 u93 93)⟩⟩,⟨⟨⟨Z176,Z4864,Z176,Z176⟩,⟨Z1392,(R (R Z5644 u26 26) u90 90),Z1392,Z1392⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z7711 u64 64),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3575⟩,⟨⟨(R u43 Z519 43),Z5022,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1660,(R Z6792 u64 64),Z1660,Z1660⟩,Z2664,Z3860⟩,⟨⟨Z998,(R Z5335 u87 87),Z998,Z998⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,Z2879,(R Z4270 u93 93)⟩,⟨⟨Z1134,(R (R Z5533 u87 87) u93 93),Z1134,Z1134⟩,⟨Z2169,(R Z7414 u94 94),Z2169,Z2169⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127),Z4636⟩⟩,⟨⟨⟨Z263,(R Z4928 u79 79),Z263,Z263⟩,⟨Z1431,(R Z5722 u93 93),Z1431,Z1431⟩,⟨(R u113 Z2513 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3653⟩,⟨⟨(R u74 Z594 74),(R (R (R Z5195 u26 26) u79 79) u90 90),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1778,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1778,Z1778⟩,(R u113 Z2714 113),(R Z4008 u93 93)⟩,⟨⟨Z1020,Z5378,Z1020,Z1020⟩,⟨Z2049,(R (R Z7328 u16 16) u80 80),Z2049,Z2049⟩,Z2975,(R Z4402 u87 87)⟩,⟨⟨Z1172,(R Z5563 u87 87),Z1172,Z1172⟩,⟨(R u43 Z2225 43),Z7489,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3304 126),(R Z4768 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4773 u79 79) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1205,(R Z5578 u87 87),Z1205,Z1205⟩,⟨(R u107 Z2239 107),Z7506,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3319⟩,⟨⟨(R Z272 u14 14),(R (R Z4939 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1446,(R Z5734 u93 93),Z1446,Z1446⟩,⟨(R u113 Z2518 113),(R Z7836 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5213 u79 79),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1784,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1784,Z1784⟩,(R u126 Z2769 126),Z4030⟩,⟨⟨Z1025,Z5408,Z1025,Z1025⟩,⟨Z2055,(R (R Z7335 u16 16) u80 80),Z2055,Z2055⟩,(R Z2996 u90 90),(R (R (R Z4426 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4810,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1239,(R (R (R Z5604 u26 26) u90 90) u93 93),Z1239,Z1239⟩,⟨(R u107 Z2271 107),(R Z7596 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3399⟩,⟨⟨Z354,(R Z4970 u87 87),Z354,Z354⟩,⟨Z1477,Z5802,Z1477,Z1477⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨(R Z908 u26 26),(R (R (R Z5238 u26 26) u79 79) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1858,(R (R Z6981 u64 64) u70 70),Z1858,Z1858⟩,(R u127 Z2827 127),Z4092⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),Z5446,(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨Z2077,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2077,Z2077⟩,(R Z3074 u64 64),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4833 u26 26) u90 90),Z139,Z139⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R Z5626 u26 26) u90 90),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u45 Z2331 45),Z7674,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3495⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4988 u26 26) u90 90),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u127 Z1605 127),Z6736,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2617 113),Z3828⟩,⟨⟨Z986,(R Z5274 u79 79),Z986,Z986⟩,⟨(R u45 Z1892 45),Z7101,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2864 u64 64),(R Z4220 u79 79)⟩,⟨⟨Z1108,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1108,Z1108⟩,⟨Z2093,(R (R Z7389 u16 16) u80 80),Z2093,Z2093⟩,Z3103,Z4592⟩⟩,⟨⟨⟨Z184,Z4873,Z184,Z184⟩,⟨Z1410,(R Z5658 u93 93),Z1410,Z1410⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3604⟩,⟨⟨(R u107 Z547 107),Z5031,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6819,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2674,Z3868⟩,⟨⟨Z1003,(R (R Z5343 u26 26) u90 90),Z1003,Z1003⟩,⟨Z2008,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2008,Z2008⟩,Z2892,(R Z4316 u87 87)⟩,⟨⟨Z1149,(R (R Z5538 u87 87) u93 93),Z1149,Z1149⟩,⟨(R u74 Z2197 74),Z7428,(R u74 Z2197 74),(R u74 Z2197 74)⟩,(R u127 (R u126 Z3291 126) 127),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4779 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1209,(R (R Z5590 u26 26) u90 90),Z1209,Z1209⟩,⟨(R u43 Z2243 43),Z7523,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3337⟩,⟨⟨Z309,(R (R Z4953 u26 26) u90 90),Z309,Z309⟩,⟨Z1456,(R Z5743 u93 93),Z1456,Z1456⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5219 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6934 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2776,(R Z4056 u79 79)⟩,⟨⟨Z1030,(R Z5424 u87 87),Z1030,Z1030⟩,⟨Z2059,(R (R Z7340 u16 16) u80 80),Z2059,Z2059⟩,(R u127 (R u107 Z3031 107) 127),(R (R Z4434 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4816 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1243,(R (R Z5610 u26 26) u90 90),Z1243,Z1243⟩,⟨(R u107 Z2275 107),(R Z7617 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3436⟩,⟨⟨Z360,(R Z4974 u87 87),Z360,Z360⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z6245 u16 16) u80 80),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z932,(R (R (R Z5242 u26 26) u79 79) u90 90),Z932,Z932⟩,⟨Z1866,(R (R Z7030 u64 64) u70 70),Z1866,Z1866⟩,Z2841,Z4110⟩,⟨⟨Z1096,Z5477,Z1096,Z1096⟩,⟨Z2081,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2081,Z2081⟩,(R Z3078 u64 64),(R Z4470 u93 93)⟩⟩,⟨⟨⟨Z161,Z4845,Z161,Z161⟩,⟨Z1371,(R (R Z5632 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7681 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z5004 u93 93),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1636,(R (R Z6771 u16 16) u80 80),Z1636,Z1636⟩,Z2646,Z3832⟩,⟨⟨Z991,(R Z5287 u79 79),Z991,Z991⟩,⟨Z1959,(R Z7136 u64 64),Z1959,Z1959⟩,Z2869,(R Z4236 u79 79)⟩,⟨⟨Z1112,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1112,Z1112⟩,⟨Z2097,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2097,Z2097⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4604⟩⟩,⟨⟨⟨Z188,Z4890,Z188,Z188⟩,⟨Z1418,Z5682,Z1418,Z1418⟩,⟨(R u113 Z2506 113),Z7757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3617⟩,⟨⟨Z565,Z5038,Z565,Z565⟩,⟨Z1742,(R Z6847 u64 64),Z1742,Z1742⟩,Z2678,(R Z3982 u79 79)⟩,⟨⟨Z1007,(R (R Z5347 u26 26) u90 90),Z1007,Z1007⟩,⟨Z2021,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2021,Z2021⟩,(R u113 Z2928 113),(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨Z1159,(R Z5545 u87 87),Z1159,Z1159⟩,⟨(R u43 Z2213 43),Z7447,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 Z3295 127),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1214,(R (R Z5594 u26 26) u90 90),Z1214,Z1214⟩,⟨(R u43 Z2247 43),(R Z7565 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3353⟩,⟨⟨Z323,Z4958,Z323,Z323⟩,⟨(R Z1461 u90 90),Z5764,(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u49 Z2529 49),Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5225 u79 79) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R Z6949 u70 70),Z1837,Z1837⟩,Z2787,(R (R Z4069 u26 26) u90 90)⟩,⟨⟨Z1034,(R (R Z5433 u26 26) u90 90),Z1034,Z1034⟩,⟨Z2063,(R (R Z7347 u16 16) u80 80),Z2063,Z2063⟩,(R u107 Z3041 107),(R (R Z4439 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4822 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1247,(R (R Z5614 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2294,Z7644,Z2294,Z2294⟩,Z3462⟩,⟨⟨Z369,(R (R (R Z4980 u26 26) u90 90) u93 93),Z369,Z369⟩,⟨Z1575,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1575,Z1575⟩,(R u49 Z2578 49),Z3773⟩,⟨⟨Z957,(R Z5248 u79 79),Z957,Z957⟩,⟨Z1876,(R (R Z7057 u16 16) u80 80),Z1876,Z1876⟩,Z2847,(R Z4196 u79 79)⟩,⟨⟨Z1100,Z5495,Z1100,Z1100⟩,⟨Z2085,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2085,Z2085⟩,Z3091,Z4496⟩⟩,⟨⟨⟨Z173,(R Z4855 u93 93),Z173,Z173⟩,⟨Z1389,(R (R Z5639 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R Z2458 u16 16) u64 64),Z7689,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3524⟩,⟨⟨(R u78 (R u74 Z503 74) 78),Z5014,(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6781,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2659,Z3854⟩,⟨⟨Z995,Z5324,Z995,Z995⟩,⟨Z1981,(R Z7166 u64 64),Z1981,Z1981⟩,Z2873,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1122,(R Z5523 u87 87),Z1122,Z1122⟩,⟨Z2101,Z7406,Z2101,Z2101⟩,(R u127 Z3244 127),Z4626⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4924 u26 26) u79 79) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1422,(R Z5718 u93 93),Z1422,Z1422⟩,⟨(R u113 Z2510 113),Z7763,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩,⟨⟨(R Z589 u10 10),Z5047,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1768,(R Z6889 u70 70),Z1768,Z1768⟩,(R u49 Z2688 49),(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1017,Z5358,Z1017,Z1017⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z7324 u16 16) u80 80),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z2949,(R Z4388 u87 87)⟩,⟨⟨Z1164,(R Z5556 u87 87),Z1164,Z1164⟩,⟨(R u43 Z2222 43),(R (R Z7460 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u127 Z3300 127),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4804,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,(R (R (R Z5600 u26 26) u90 90) u93 93),Z1219,Z1219⟩,⟨(R u43 Z2251 43),Z7589,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3388⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R (R (R Z4966 u26 26) u87 87) u90 90),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨(R Z1465 u90 90),Z5780,(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u113 Z2549 113),Z3721⟩,⟨⟨(R Z904 u26 26),(R (R Z5232 u79 79) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1849,(R (R Z6970 u64 64) u70 70),Z1849,Z1849⟩,(R Z2809 u63 63),Z4076⟩,⟨⟨Z1040,(R (R Z5438 u26 26) u90 90),Z1040,Z1040⟩,⟨Z2067,(R (R Z7356 u16 16) u80 80),Z2067,Z2067⟩,Z3052,(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4829 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1251 u87 87),(R (R Z5620 u26 26) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 Z2306 45),Z7649,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3467⟩,⟨⟨Z385,(R (R Z4984 u26 26) u90 90),Z385,Z385⟩,⟨Z1583,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1583,Z1583⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨Z971,(R (R Z5263 u79 79) u93 93),Z971,Z971⟩,⟨Z1886,(R (R Z7062 u16 16) u80 80),Z1886,Z1886⟩,Z2856,(R Z4206 u79 79)⟩,⟨⟨Z1104,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1104,Z1104⟩,⟨Z2089,(R (R Z7384 u16 16) u80 80),Z2089,Z2089⟩,Z3099,(R Z4534 u93 93)⟩⟩,⟨⟨⟨Z177,Z4865,Z177,Z177⟩,⟨Z1393,(R (R Z5647 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z7722 u64 64),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3578⟩,⟨⟨(R u43 Z522 43),Z5023,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1669,Z6794,Z1669,Z1669⟩,Z2669,Z3861⟩,⟨⟨Z999,(R Z5336 u87 87),Z999,Z999⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R Z7299 u16 16) u80 80),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,Z2880,Z4280⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R Z5534 u87 87) u93 93),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2176,Z7419,Z2176,Z2176⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4640⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4929 u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1432,(R Z5727 u93 93),Z1432,Z1432⟩,⟨(R u113 Z2514 113),Z7818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3654⟩,⟨⟨(R u74 Z605 74),(R (R Z5197 u79 79) u93 93),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1779,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1779,Z1779⟩,(R u113 Z2720 113),Z4012⟩,⟨⟨Z1021,Z5382,Z1021,Z1021⟩,⟨Z2050,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2050,Z2050⟩,(R u126 Z2978 126),(R Z4408 u87 87)⟩,⟨⟨Z1201,(R Z5567 u87 87),Z1201,Z1201⟩,⟨(R u107 Z2228 107),Z7491,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3305 126),(R Z4769 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19754 ok19754)
