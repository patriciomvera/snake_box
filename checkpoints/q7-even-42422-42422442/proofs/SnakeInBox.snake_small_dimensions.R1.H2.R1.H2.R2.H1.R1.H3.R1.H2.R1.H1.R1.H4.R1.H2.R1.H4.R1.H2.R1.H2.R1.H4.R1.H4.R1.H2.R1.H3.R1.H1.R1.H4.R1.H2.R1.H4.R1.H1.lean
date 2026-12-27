import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s36889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 7674638246268285353998) (lf 57349)) (node (lf 8191210140627843072142) (lf 7822176171160722800656) (lf 8707718983484380266544) (lf 8191210140627843072142)) (node (lf 8560262138234951729288) (lf 1144030862041055276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 116010826219570) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209028) (lf 3490135) (lf 792723705108496420) (lf 79791760605869320014209028)) (node (lf 101716705222821) (lf 9371657641756916432920) (lf 1153055658985029712) (lf 101716705222821)) (node (lf 53331750412305) (lf 139654083887216) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726093) (lf 9002677715489687502856) (lf 15906726093) (lf 15906726093))) (node (node (lf 113810124955787) (lf 878288798956634136) (lf 140753461575790) (lf 113810124955787)) (node (lf 62126769446953) (lf 7600815249972386922526) (lf 62126769446953) (lf 62126769446953)) (node (lf 581655) (lf 1004399483054063624) (lf 581655) (lf 581655)) (node (lf 9445818463007429755056) (lf 6493893502061884063756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910035) (lf 14228676692) (lf 1153051257985663012) (lf 1677910035)) (node (lf 175926223028272) (lf 116559507521576) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 127557510103144) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 1153014972490792972) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3195179) (lf 882793497827508244) (lf 1597587)) (node (lf 417827) (lf 7822239221555506102288) (lf 1153055656837546032) (lf 417827)) (node (lf 59928551661581) (lf 1080963973643763766) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 17181376595) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 1098969579281874982) (lf 7379382255801213173892)) (node (lf 1342130966025822242) (lf 1080947480969183256) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 132505178595533) (lf 1008919572671742016) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 6567779555349635563528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389073414974177288) (lf 878294296917508126) (lf 7674611236765148987428) (lf 10035389073414974177288)) (node (lf 7852154917) (lf 9150404802561591132190) (lf 7852154917) (lf 7852154917)) (node (lf 2023575) (lf 950357387305697292) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 1153002877862707212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1261021641035644936) (lf 113262784528448) (lf 8707800042780114944038) (lf 1261021641035644936)) (node (lf 117111478853765) (lf 8855337967672552390696) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 1004400584444756004) (lf 141302345441441) (lf 141302345441441)) (node (lf 115457101795695841518534718) (lf 1153019370537369612) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1153012774004375572) (lf 13221568645)) (node (lf 10847144912192706764834) (lf 1008885487811166224) (lf 1062953978012991550) (lf 10847144912192706764834)) (node (lf 1062963875027697804) (lf 13825065024) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803273) (lf 1099008065611399276) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3252619) (lf 1062946279820984368) (lf 11476885643)) (node (lf 11879669927) (lf 900803493190172696) (lf 11879669927) (lf 11879669927)) (node (lf 132505178546321) (lf 8265060189303468556360) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 6567833598545164107784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559501) (lf 107213658521640) (lf 828760198977306660) (lf 114910844559501)) (node (lf 135802102669479) (lf 1144001175226941470) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 950356287928270862) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 6272631652368769122316) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969714099905612644488) (lf 1144027565989544014) (lf 882806693443436586) (lf 7969714099905612644488)) (node (lf 13893165191) (lf 927841584031383596) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 1004399485067329574) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1153029266142167052) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 1098979474081218580) (lf 11208302727)) (node (lf 57727649128487) (lf 8855391997673941401616) (lf 8707800055974254477374) (lf 57727649128487)) (node (lf 131405532717199) (lf 131955086458956) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 7231754255613330292744) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270727) (lf 3506559) (lf 17181376672) (lf 43431850270727)) (node (lf 12819161231) (lf 9150503878454858579992) (lf 12819161231) (lf 12819161231)) (node (lf 102762089264516544363790356) (lf 9371900865823608832078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 8707745983091911983112) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 8781505953182282924068) (lf 7748434236364146507923)) (node (lf 1116994424628641944) (lf 9150539910550412492830) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1007643) (lf 122606553661476) (lf 1007643) (lf 1007643)) (node (lf 141303956185305) (lf 7674593209172499939340) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269901) (lf 9371630615761105649680) (lf 1153055656434892842) (lf 1269901)) (node (lf 128106595147973) (lf 1008916274136809516) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 140752455024682) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 747685508603494414) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 7674728318260832927758) (lf 1138821)) (node (lf 15100813471) (lf 819734300642869264) (lf 8781532981377116962864) (lf 15100813471)) (node (lf 5302231115) (lf 12214337590) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1062965522482430002) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325703) (lf 3375457) (lf 882795697656070180) (lf 92919001325703)) (node (lf 128105521160357) (lf 7379454317788934766616) (lf 1153055660864077932) (lf 128105521160357)) (node (lf 44535388905489) (lf 954873077803057216) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676941) (lf 765699906710355976) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892837519) (lf 13087473688) (lf 6567788577942053109796) (lf 13892837519)) (node (lf 11879653521) (lf 9371702681051725103134) (lf 11879653521) (lf 11879653521)) (node (lf 1827033) (lf 1044957718224109576) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 9002650696090946486284) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 16107724912) (lf 828755801064947750) (lf 3691241495)) (node (lf 1614019) (lf 139649252048936) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 134155385176180) (lf 1843423) (lf 1843423)) (node (lf 2056437) (lf 7231916387398939181068) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1071944682177413140) (lf 1409359877)) (node (lf 1466531) (lf 109960827043856) (lf 1062950679075455026) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 8855337975369133785142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 140751649882174) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 101166479573034) (lf 7379454317793767399556)) (node (lf 128654337392778) (lf 819738699360550936) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858284177) (lf 1008922871206674496) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114734831) (lf 8560027915313891016712) (lf 17114734831) (lf 17114734831))) (node (node (lf 79724190736521) (lf 13087522846) (lf 9002776810074652622884) (lf 79724190736521)) (node (lf 169332575715348) (lf 113260301500446) (lf 169332575715348) (lf 169332575715348)) (node (lf 5973385289) (lf 950363984375562252) (lf 5973385289) (lf 5973385289)) (node (lf 8121147507) (lf 792721504743063564) (lf 8121147507) (lf 8121147507))) (node (node (lf 1261056275853262856) (lf 123158389325888) (lf 6567833617236861780010) (lf 1261056275853262856)) (node (lf 8412670172896167502018) (lf 8265060171711282511912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564909216) (lf 1004407181514620964) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445881521099734106334) (lf 1044936278015803404) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 6567833605142233874452) (lf 11074183301)) (node (lf 12282306727) (lf 7527172381168909221904) (lf 1044949475108126800) (lf 12282306727)) (node (lf 61028331806735) (lf 16643981376) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 140753462091886) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42332338626571) (lf 3449251) (lf 101167016443954) (lf 42332338626571)) (node (lf 12819243175) (lf 1080947480969347096) (lf 12819243175) (lf 12819243175)) (node (lf 8855378520966094717072) (lf 8265069196502723313736) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 8707655911099364409352) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114910844690577) (lf 1597484) (lf 8707664933691781955620) (lf 114910844690577)) (node (lf 9076653869361651925158) (lf 8855337962174994251806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 1004392886789505044) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264583272) (lf 7010501415318493364236) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7969822190145161560200) (lf 1117015865977405536) (lf 8707718980185845383210) (lf 7969822190145161560200)) (node (lf 57729259987013) (lf 524332) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 140752454991910) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1153035863212032012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 9002866873271107174420) (lf 11208417415)) (node (lf 57727112224777) (lf 9372026932528314974224) (lf 1153052359242137662) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 8781280757807751200776) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593089371192508422) (lf 734173610343907344) (lf 1071961175657136190) (lf 9961593089371192508422)) (node (lf 1071961176731369638) (lf 9150512885654113337368) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098997070630109380) (lf 9372026969911710318676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347153) (lf 8781587002582412951560) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704425491) (lf 1008913531129298998) (lf 8707745998485074772004) (lf 5704425491)) (node (lf 35738356211743) (lf 9372026940224896368670) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 122606956314666) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360920) (lf 9002758782482003574796) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220749) (lf 86871082516496) (lf 8560090987698906873904) (lf 1220749)) (node (lf 128106595147913) (lf 927853678659469356) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 950363986791481392) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 1062937482520002574) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1153035863346249742) (lf 1138823)) (node (lf 10805780625) (lf 927820693310373904) (lf 1153035865627951152) (lf 10805780625)) (node (lf 15772278987) (lf 116560447045686) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 116011228921918) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3490145) (lf 1071946882005975076) (lf 92918464454789)) (node (lf 128104984289417) (lf 8855193843688383250456) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 1144024264971190336) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 882793497022201864) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 26939175854093) (lf 918823944382414872) (lf 8707610890496253411364) (lf 26939175854093)) (node (lf 131953274978448) (lf 918821190502809630) (lf 131953274978448) (lf 131953274978448)) (node (lf 1728711) (lf 1004384090159480844) (lf 1728711) (lf 1728711)) (node (lf 8121131123) (lf 6124985642184786214924) (lf 8121131123) (lf 8121131123))) (node (node (lf 12282175639) (lf 17046986878) (lf 828759099599880230) (lf 12282175639)) (node (lf 46734412161093) (lf 954855485616947240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 17181696160) (lf 1843297) (lf 1843297)) (node (lf 2105581) (lf 8781442889593360089100) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 6272631656766815633428) (lf 2483134469)) (node (lf 125905424130181) (lf 123154966773776) (lf 1153025970157371442) (lf 125905424130181)) (node (lf 114912724082829) (lf 8265069186607118663734) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 1098994320709419076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 3244399) (lf 1098971778305130538) (lf 2885804043)) (node (lf 24741897609229) (lf 109961363914776) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 1080987063388209216) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 6494001586253917896712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697059465) (lf 918823944785068062) (lf 7010555471708161441828) (lf 114908697059465)) (node (lf 11437512784544503480342) (lf 136350046027806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 1044951121422778380) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349909) (lf 918844288233209928) (lf 7674638261661448142890) (lf 101715631349909)) (node (lf 8412670172895966150788) (lf 9371873823335123632168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1062965521542905892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 140749837533196) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1153018271562596372) (lf 1105927)) (node (lf 12282290311) (lf 8855337954478412857360) (lf 1062977067757174888) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 116561655005256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579047833768) (lf 5460866824533992112136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 140749435043890) (lf 9887797121270128132100)) (node (lf 16040583345) (lf 7600959361861928157208) (lf 16040583345) (lf 16040583345)) (node (lf 696403) (lf 8855446071655795523656) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 8707664918298619166728) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850316) (lf 112161125400620) (lf 1044936279626416164) (lf 7674638256168252850316)) (node (lf 9076653868811560468630) (lf 9150503881753393463326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 116010825973780) (lf 778333) (lf 778333)) (node (lf 1693419988130267224) (lf 8707601870102859120652) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1269899) (lf 83572547584016) (lf 8707800044979138199594) (lf 1269899)) (node (lf 44535120437257) (lf 14227767340) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 950367284923760682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 8781713105571002810380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3342673) (lf 9002947938064399990804) (lf 13745036271623)) (node (lf 101716168335525) (lf 86871619387416) (lf 8781713136357328388164) (lf 101716168335525)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 6493893499862860808200) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 89619861864464) (lf 140750643003460) (lf 113809185431691)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 116009215262728) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419314353) (lf 8781713103371979554824) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108257235091) (lf 13423370312) (lf 8781587017975575740452) (lf 117108257235091)) (node (lf 12819292319) (lf 100066832859176) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 122607493185586) (lf 1728667) (lf 1728667)) (node (lf 9445854497302006923448) (lf 828755799320117260) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960965571011592206) (lf 8264852992934283558928) (lf 855785096081817648) (lf 10551960965571011592206)) (node (lf 119310502109321) (lf 1144026463994478636) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 1044951123838697520) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 7010501416418004992014) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 765699907515662356) (lf 1204363)) (node (lf 1008894837821472912) (lf 1143993478645383184) (lf 8781713125362212110384) (lf 1008894837821472912)) (node (lf 1679437) (lf 139650191573046) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 129756533555308) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 3195235) (lf 792724804620124198) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 10200907800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101553901283135817486237712) (lf 1080976068271767616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573198) (lf 140748226887688) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 6567806592340562624548) (lf 44533509398543)) (node (lf 133053122240674) (lf 1144001175226777630) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023647) (lf 1004392886252634124) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 7010429357724455305228) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224791) (lf 109964249595968) (lf 1044936279760633894) (lf 12282224791)) (node (lf 117111747322053) (lf 1144006672785080360) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 792723699941113892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 7010564465713276665868) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 1026913085091496068) (lf 900799095143661584) (lf 1153051258925187122) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 9371954895824997842998) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 140752455336016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3441009) (lf 855780696961564720) (lf 13624254603)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556881) (lf 1144046255204073536) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 828755799051681800) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 1008913529518686238) (lf 8707655926492527198244) (lf 88520417976457)) (node (lf 135802102669491) (lf 927828389891932190) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901657) (lf 1099000914021089292) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 1071944681640542220) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 1144024269602144328) (lf 9002803834970951778346) (lf 119307817394313)) (node (lf 13893181639) (lf 9372026945722454507560) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 1099000915631702052) (lf 1876163) (lf 1876163)) (node (lf 141304358969585) (lf 7674728317161321299980) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1153019371074240532) (lf 2617368583)) (node (lf 26940786663461) (lf 8855355968876922372112) (lf 140753327554668) (lf 26940786663461)) (node (lf 114912858300559) (lf 139651399532616) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 6272523563778688778248) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758505101) (lf 3359103) (lf 127555698163816) (lf 13758505101)) (node (lf 16040419495) (lf 9150485864056349065240) (lf 16040419495) (lf 16040419495)) (node (lf 1728659) (lf 8265069198701746569292) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 1062950676256882696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 136350381572140) (lf 140749837729828) (lf 3422724115)) (node (lf 136901614182553) (lf 8855364983772758523934) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 1062965520469164052) (lf 1007699) (lf 1007699)) (node (lf 141303956283625) (lf 6272640659568023879692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805797005) (lf 7600743184681767469072) (lf 8781713122063677227050) (lf 10805797005)) (node (lf 99135164195684672269221896) (lf 17046683692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 1062965521945559082) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1153052355886694412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 1153051256911921172) (lf 40134926082057)) (node (lf 97318121824393) (lf 7600770210677578252312) (lf 1153049061915164752) (lf 97318121824393)) (node (lf 53331750412361) (lf 131956428636256) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749317144620) (lf 6051198663690790535176) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671497359) (lf 1008913528579162128) (lf 1062977066146562152) (lf 10671497359)) (node (lf 35737416605713) (lf 92369580261406) (lf 35737416605713) (lf 35737416605713)) (node (lf 729111) (lf 1004393985495842824) (lf 729111) (lf 729111)) (node (lf 9445818464107210014896) (lf 5460875833932270125068) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108257235077) (lf 13826023502) (lf 9003056033251550101540) (lf 117108257235077)) (node (lf 139650796011678) (lf 11274813480) (lf 139650796011678) (lf 139650796011678)) (node (lf 1126021966727823514) (lf 122608298491966) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089211) (lf 8560054939110678544396) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 92368640737296) (lf 1071957878195994672) (lf 86441664369572064459407374)) (node (lf 128107668906121) (lf 1117005965339246636) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1098994319367241776) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 828755799454334990) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 8707655914397899292686) (lf 90119)) (node (lf 8191210140077751713934) (lf 8855193839290336739344) (lf 1153025970023153712) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 1117024657037197356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 122607895986226) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 3539287) (lf 801730904363253796) (lf 84122371432583)) (node (lf 97318121808009) (lf 6715371531134182948888) (lf 9003074085033454960744) (lf 97318121808009)) (node (lf 62127843434513) (lf 139654620758136) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 1153002877594271752) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 83565836787736) (lf 140753864228980) (lf 13892706443)) (node (lf 62125695639569) (lf 7822176178857304195102) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 116010825875464) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 7231763265011608305676) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 15033720928) (lf 1153052357497307172) (lf 2080579607)) (node (lf 175926223028272) (lf 123156577386536) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 129756533358700) (lf 778319) (lf 778319)) (node (lf 17249034485) (lf 6567833600744187363340) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 936836693356052500) (lf 7158066364012550996100)) (node (lf 1351843) (lf 8855256889685120040976) (lf 855785096216035378) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 1144014369366474806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 17181597880) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 140748629737510) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 1116976278525018136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858316945) (lf 1080977167783411776) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192058063) (lf 828752500516749320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750796) (lf 89620801224734) (lf 8560054952304818077732) (lf 10035389090457605750796)) (node (lf 7852154901) (lf 10603724830) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002143725928598) (lf 1004400582834143244) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 738678309214519308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 116559171977280) (lf 1153035864956862502) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 9371846801737359360040) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345375905) (lf 116010826104868) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985967) (lf 855785093665898508) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 6494019607249497178132) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 1080943082922835984) (lf 140750240546878) (lf 10847144904496058220550)) (node (lf 1062962225558880396) (lf 14227767360) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803241) (lf 1099008066416705644) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3375481) (lf 1071953479075741744) (lf 13624500363)) (node (lf 12819243179) (lf 918817891968090136) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353681) (lf 8855355999663247949896) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 828759097586614280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97317584773257) (lf 918841537642201128) (lf 7010564478907416199204) (lf 97317584773257)) (node (lf 105015642841239) (lf 7600959365160463040542) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 116009215361044) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 6493992581253686394892) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576596) (lf 1008922877850550356) (lf 1044936280029069354) (lf 7969822190145161576596)) (node (lf 15503777927) (lf 1080963973643681836) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1044957720237375526) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 8560226075896518934540) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 140749837598740) (lf 13355786375)) (node (lf 57727112241161) (lf 8855446040869469945872) (lf 8781587032269226901566) (lf 57727112241161)) (node (lf 131405532684431) (lf 136353133035596) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 3539327) (lf 936853186835775550) (lf 43432789811215)) (node (lf 16040386703) (lf 9371864807339775852568) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 8855446074954330406990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 1153029265873731592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 13087719478) (lf 9002866882067200196644) (lf 1220629)) (node (lf 1116994424628641944) (lf 9371900839435329765406) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608356753915930) (lf 116009618112550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956185273) (lf 8560036924712169029644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805747853) (lf 6198817656675055681552) (lf 828760199782613040) (lf 10805747853)) (node (lf 110514274869385) (lf 1080973869248479276) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 950357389721616432) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 792721504877281294) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 8707745986390446866446) (lf 1204357)) (node (lf 88521357598865) (lf 9664036880) (lf 1153029268558086192) (lf 88521357598865)) (node (lf 13893214411) (lf 109963377180726) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 1062972119552196658) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 3408225) (lf 936838893184614436) (lf 110511187370119)) (node (lf 128104447385737) (lf 7527028270378879615000) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192781) (lf 1008916274136809536) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 792721504474628104) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600770206283894702214) (lf 89620398735384) (lf 828753601907441700) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 819741997224263710) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 140751649439752) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1152999579327774732) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 16644333688) (lf 8707628905994274553894) (lf 10268893331)) (node (lf 1630403) (lf 900812289283194920) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 17181179987) (lf 1827023) (lf 1827023)) (node (lf 2056429) (lf 7674638245168773726220) (lf 2056429) (lf 2056429)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 1098966279941685268) (lf 2483101701)) (node (lf 1351717) (lf 112159850332176) (lf 1098979476094484530) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 9371846809433940754486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751456828358694338600) (lf 950373883738456132) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3244397) (lf 882798996190953514) (lf 1138699)) (node (lf 26941055131685) (lf 7527091320773662916632) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 1080980466318344256) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 8707601867903835865096) (lf 16175194319) (lf 16175194319))) (node (node (lf 97316511015053) (lf 89620801388574) (lf 1153014974101405732) (lf 97316511015053)) (node (lf 1499191) (lf 116558836432926) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1004407179904008204) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 801728703997820940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056275853246472) (lf 131952334995520) (lf 828759099868315690) (lf 1261056275853246472)) (node (lf 7822338331541218279556) (lf 9371864816135868874792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564843680) (lf 950367284521107492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099733975230) (lf 1062950676525318156) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 828759098391920660) (lf 13221666949)) (node (lf 11342766215) (lf 7600959357463881646096) (lf 1062963873617641552) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 17046683712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063144) (lf 140753864646772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217707533) (lf 3473785) (lf 1044932980823097394) (lf 42334217707533)) (node (lf 11879637135) (lf 1116976278525181976) (lf 11879637135) (lf 11879637135)) (node (lf 8855446076609906966672) (lf 8855365006862502707272) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111225344864161882050265136) (lf 8781442887394336833544) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6493974569610265067656) (lf 109962102112300) (lf 1153019372147982372) (lf 6493974569610265067656)) (node (lf 9076653869361651925142) (lf 9150485867354883948574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 950352989795991572) (lf 14564270233) (lf 14564270233)) (node (lf 1693419988264583256) (lf 7231862344203410636812) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 5829855753602429288464) (lf 1153025969620500522) (lf 1269787)) (node (lf 40136939708425) (lf 13422362668) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 950356289807319082) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 1153025968144105492) (lf 13356032135)) (node (lf 57727649128457) (lf 9372062961325334003728) (lf 1153055657777070142) (lf 57727649128457)) (node (lf 8781650092566125265038) (lf 131955220676686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 9002641686692668473352) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593097067841052682) (lf 89619861700624) (lf 140750240350270) (lf 9961593097067841052682)) (node (lf 1071953479747289230) (lf 9371873814539030609944) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 972894631594852500) (lf 9372062998708729348180) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419347121) (lf 9002947931467330224136) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677893637) (lf 1335360) (lf 1153029267752779812) (lf 1677893637)) (node (lf 69823350956087) (lf 9372062969021915398174) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 116010289201200) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360888) (lf 1153012773467504652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87971266199692) (lf 711647910256951312) (lf 8707664940288851722288) (lf 87971266199692)) (node (lf 128107132035269) (lf 1008918473160097836) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 950367285326413872) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 140748226936846) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1153051256509267982) (lf 1204359)) (node (lf 15100813465) (lf 1008885487811002384) (lf 8707908134668730171440) (lf 15100813465)) (node (lf 13893197963) (lf 123157516910646) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 116011631575108) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 3514795) (lf 1098968479770247204) (lf 92919001325701)) (node (lf 128105521160329) (lf 9150341748868272947224) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750363153) (lf 927853678659469376) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 936836692550746120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 927831143637172248) (lf 9002758795676143108132) (lf 44531361898509)) (node (lf 1466419) (lf 927828389891768350) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 116009215295500) (lf 2023635) (lf 2023635)) (node (lf 7852679253) (lf 6272559594774731063308) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546515) (lf 17046683715) (lf 8560081975002093977638) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 1008898681950699560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1004393987374891044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2007277) (lf 9002803818478277361676) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 6493992585651732906004) (lf 4630618117)) (node (lf 92370051022980) (lf 131951059927056) (lf 8707746006181656166450) (lf 92370051022980)) (node (lf 130305886871749) (lf 8855392018564662329398) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915945) (lf 140751649931332) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3285391) (lf 140748898172970) (lf 9597722763)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178579145) (lf 1117015860944044096) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 7674593206973476683784) (lf 17114718439) (lf 17114718439))) (node (node (lf 97317584773263) (lf 954849988058570782) (lf 7231916400593078714404) (lf 97317584773263)) (node (lf 105015777091763) (lf 139648580960286) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288921) (lf 1062965519932293132) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 936836692819181580) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094446217) (lf 954873085252239432) (lf 8560081977201117233194) (lf 101715094446217)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1062972118612672548) (lf 1892581) (lf 1892581)) (node (lf 17249067257) (lf 8707718963693170966540) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 828760197903564820) (lf 1006706695)) (node (lf 15503646887) (lf 9371846788543219826704) (lf 140753059119208) (lf 15503646887)) (node (lf 100949364644899552838074382) (lf 123158724870216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052578913616040) (lf 720652915320127496) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731940491) (lf 3219847) (lf 104465953980478) (lf 9731940491)) (node (lf 16040468623) (lf 7822320290746845429784) (lf 16040468623) (lf 16040468623)) (node (lf 1745107) (lf 9371954905720602493000) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 9002812823478508863496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252850312) (lf 113260637044780) (lf 1062950678135930916) (lf 7674638256168252850312)) (node (lf 101717107875993) (lf 9371864810638310735902) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 122607895740436) (lf 761931) (lf 761931)) (node (lf 141303956300009) (lf 8781388846397831544844) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671579283) (lf 684626312492679184) (lf 8707908131370195288106) (lf 10671579283)) (node (lf 57729259970569) (lf 15033172012) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 950373881993625642) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 9003074034455920082956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 1153035863748902932) (lf 22541666230281)) (node (lf 92919941079177) (lf 711652308303462424) (lf 9003074065242245660740) (lf 92919941079177)) (node (lf 53331750412365) (lf 131955623329876) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 7674485120582419595272) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87420906365063) (lf 107212047908880) (lf 1044949473497514064) (lf 87420906365063)) (node (lf 35737416605737) (lf 9150666008041444212760) (lf 35737416605737) (lf 35737416605737)) (node (lf 778329) (lf 122606285029384) (lf 778329) (lf 778329)) (node (lf 132506789224625) (lf 9003074032256896827400) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408787) (lf 13691543628) (lf 1153035864822644772) (lf 14295408787)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 14161477792) (lf 2056395) (lf 2056395)) (node (lf 9445854496202495295672) (lf 7010528436916257636364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960982613777399830) (lf 8855148803294062952464) (lf 936849889374634032) (lf 10551960982613777399830)) (node (lf 128106595131529) (lf 954876376337989676) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 1044957720908464176) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 8707601871202370748430) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 792721505279934484) (lf 1335435)) (node (lf 303139) (lf 100065222246416) (lf 9003074054247129382960) (lf 303139)) (node (lf 59928820162629) (lf 900819985864589366) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642341) (lf 129757338861676) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110512261177481) (lf 3309923) (lf 801732003874881574) (lf 110512261177481)) (node (lf 8560118009301034123400) (lf 900803493190008856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101553901350691461298487312) (lf 1117004865827602496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503584177088541540430) (lf 6125057697579801018376) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 26939175837705) (lf 1080953530968047640) (lf 828755800930730020) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 100066161770526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 950352989259120652) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 7231790286609372577804) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 112161125400640) (lf 1062950678270148646) (lf 12282159239)) (node (lf 125907840344261) (lf 7600959370658021179432) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 950356289404665892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 7231925394598193938444) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 125355399856260) (lf 918813493921579024) (lf 1153055656971763762) (lf 125355399856260)) (node (lf 130305886822541) (lf 9372026953419035902006) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 1062977069569114216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 3457393) (lf 882802294725836848) (lf 10403045515)) (node (lf 59926672416781) (lf 131951596797976) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178579089) (lf 1144050653250650176) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946281) (lf 7674611221371986198536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316510998665) (lf 1080971123556745246) (lf 8781442902787499622436) (lf 97316510998665)) (node (lf 105015777091751) (lf 954849988058808350) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 140751649472524) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 1098966279404814348) (lf 17114783987) (lf 17114783987))) (node (node (lf 119309428072601) (lf 1008918479804039244) (lf 1153018273038991402) (lf 119309428072601)) (node (lf 15503794375) (lf 12214255660) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 140751649669156) (lf 1876131) (lf 1876131)) (node (lf 141304358969569) (lf 8707745985290935238668) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 855785094202769428) (lf 4764852231)) (node (lf 22542605918217) (lf 7822347307946563190800) (lf 140753461772398) (lf 22542605918217)) (node (lf 131405666967751) (lf 113263388508236) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960491) (lf 6493884492663606050824) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472325) (lf 3383707) (lf 129754721419372) (lf 13758472325)) (node (lf 12819193999) (lf 9371846792941266337816) (lf 12819193999) (lf 12819193999)) (node (lf 1744981) (lf 8855365009061525962828) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 140749837500424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 136352529055788) (lf 7674701308757696561188) (lf 12013707411)) (node (lf 101717040758936) (lf 9150512888952648220702) (lf 101717040758936) (lf 101717040758936)) (node (lf 679963) (lf 140751649538068) (lf 679963) (lf 679963)) (node (lf 141303956283577) (lf 6494001588452941152268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319067) (lf 7822104113566684741648) (lf 9003074050948594499626) (lf 1319067)) (node (lf 99135754527527676485877768) (lf 918844280247222316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1062972119015325738) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1153055654421626892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 1153055654958497812) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 7822131139562495524888) (lf 8781713142954398154832) (lf 128104984289447)) (node (lf 62127843434569) (lf 136354475212896) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 6567707497755597504520) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124972175) (lf 1080971122617221136) (lf 140753058922600) (lf 113810124972175)) (node (lf 62126769446957) (lf 756691603112132638) (lf 62126769446957) (lf 62126769446957)) (node (lf 974931) (lf 950352988990685192) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 720654015100207116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 14227767331) (lf 1153049058962374692) (lf 14295408773)) (node (lf 175926223028272) (lf 109962437656616) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 107762877620292) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 8707628891700623392780) (lf 2056435) (lf 2056435))) (node (node (lf 8191075032088930599054) (lf 756683906530738192) (lf 1098979475960266800) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 1144027563506122796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1099000916437008432) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 1153014972625010702) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 1153018271159943182) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 9150341744470226436112) (lf 7674728336952530599984) (lf 10805829785)) (node (lf 8560262142083443753096) (lf 1144046255204073516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 950363986925699122) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 3391835) (lf 101166076919844) (lf 92918464454791)) (node (lf 128104984289445) (lf 92369177608216) (lf 1153051262549065832) (lf 128104984289445)) (node (lf 53331750395977) (lf 918844280247222336) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 738678308946083848) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 83567380365336) (lf 6272640672762163413028) (lf 10671480967)) (node (lf 62126769446929) (lf 8855193846986918133790) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 8707502790911056789516) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 15033983072) (lf 1153055656032239652) (lf 1677910023)) (node (lf 21475369008) (lf 131952670539816) (lf 21475369008) (lf 21475369008)) (node (lf 1040479) (lf 129757338665068) (lf 1040479) (lf 1040479)) (node (lf 17249034477) (lf 828759097855049740) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1044923084413141012) (lf 1089541)) (node (lf 1368227) (lf 9371765723749927010320) (lf 882806693980307506) (lf 1368227)) (node (lf 100344237589254090412032012) (lf 7822320307239519846454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 17181696184) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 792727003643379754) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 1143997876691894296) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573321) (lf 1117005965339246656) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194343) (lf 7010501413119470108680) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605750792) (lf 107212987269150) (lf 8707628904894762926116) (lf 10035389090457605750792)) (node (lf 7852040213) (lf 109961766567966) (lf 7852040213) (lf 7852040213)) (node (lf 1777753) (lf 116010825908236) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498644) (lf 747685508469276684) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261056275853262868) (lf 116561319460928) (lf 1153051258119880742) (lf 1261056275853262868)) (node (lf 117111747289221) (lf 7600977385056530694184) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564909264) (lf 122607895871524) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358985919) (lf 882806691430170636) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 8707628896098669903892) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1116971880478670864) (lf 1062957276547874884) (lf 88859811120682653817520134)) (node (lf 1062963875027648652) (lf 15033172032) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132506789159081) (lf 140753327775852) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 1098975076840013872) (lf 7453250302387237781643)) (node (lf 11879669903) (lf 927825091357048856) (lf 11879669903) (lf 11879669903)) (node (lf 8855446076609906966728) (lf 9371864833728054919240) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 7674638242969750470664) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 100066497314860) (lf 7231925407792333471780) (lf 114909770817673)) (node (lf 135802505322675) (lf 7822320294045380313118) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711950553) (lf 122606285127700) (lf 16711950553) (lf 16711950553)) (node (lf 9372063017957968363702) (lf 6567779557548658819084) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969822186296669536392) (lf 1080980471888609364) (lf 1062950678538584106) (lf 7969822186296669536392)) (node (lf 8486430125394151096454) (lf 1116992771199516716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891)) (node (lf 141303956250849) (lf 8707800028486463782924) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10134610055) (lf 3440975) (lf 7231979442191768993812) (lf 10134610055)) (node (lf 26940786647049) (lf 9371954874934276915216) (lf 9002947961154144174142) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 139651667968076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 8559919828922833928200) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794827) (lf 734170311808974864) (lf 1044939577892864062) (lf 43432789794827)) (node (lf 16040583311) (lf 7822347312344609701912) (lf 16040583311) (lf 16040583311)) (node (lf 102762974708232082422267924) (lf 9372062995410194464846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856721) (lf 8560226073697495678984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677893651) (lf 100066497396790) (lf 1153025969217847332) (lf 1677893651)) (node (lf 136351858360472) (lf 8855446048566051340318) (lf 136351858360472) (lf 136351858360472)) (node (lf 1827027) (lf 122606687879206) (lf 1827027) (lf 1827027)) (node (lf 141303956054201) (lf 8707610877302113878028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319061) (lf 711647908914774032) (lf 7231925414389403238448) (lf 1319061)) (node (lf 128107132035271) (lf 1117002666804314156) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 116010826203184) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 801728704132038670) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 8707800029585975410702) (lf 1335429)) (node (lf 123705863954585) (lf 900799095143497744) (lf 8707800048277673082928) (lf 123705863954585)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 140751649783858) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 3440993) (lf 1044925284241702948) (lf 110512261111943)) (node (lf 101716705222793) (lf 7600815246673852039192) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750395921) (lf 1080973869248479296) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 101165808287752) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 107212584779800) (lf 7674593222366639472676) (lf 1187857)) (node (lf 16174686353) (lf 10603560990) (lf 16174686353) (lf 16174686353)) (node (lf 2023641) (lf 140752454746120) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 720657313635139596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 16644595832) (lf 1153014974235623462) (lf 10671562903)) (node (lf 1663171) (lf 918826688061112360) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 17181597856) (lf 2089183) (lf 2089183)) (node (lf 17248985325) (lf 8560081960708442816524) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 140748226986004) (lf 4630585349)) (node (lf 3020234789) (lf 113259361976336) (lf 140749837844530) (lf 3020234789)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 1044951125180874820) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3342701) (lf 1044928582776586282) (lf 1006739467)) (node (lf 26941055131661) (lf 7822239225953552613400) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 1117009263874179136) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 9002749773083725561864) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059469) (lf 900809546275553310) (lf 6567833613938326896676) (lf 114908697059469)) (node (lf 34638307680295) (lf 123155906297886) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 950367282910494732) (lf 5973385241) (lf 5973385241)) (node (lf 8121147495) (lf 101165808320524) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349911) (lf 131954482479168) (lf 7010555475006696325162) (lf 101715631349911)) (node (lf 8412634141899923931268) (lf 7822347321140702724136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1044951123033391140) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 1071957875780075532) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 8707655917696434176020) (lf 13221798021)) (node (lf 15503532199) (lf 7822320286348798918672) (lf 1098992670636671056) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 112163608428616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 140753864745076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 1062947379332612146) (lf 9887797105876965343236)) (node (lf 16040468647) (lf 1143997876692058136) (lf 16040468647) (lf 16040468647)) (node (lf 8855446076609906933904) (lf 8265096218100487585864) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 1153018270757289992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674566190327676371080) (lf 109964249595948) (lf 855785095276511268) (lf 7674566190327676371080)) (node (lf 9076626847213796245654) (lf 9371846796239801221150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 950356288330924052) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 7674584201973245181964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 6198790635077291409424) (lf 8707746001783609655338) (lf 1302683)) (node (lf 57729259986953) (lf 13690830892) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 950357389318963242) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9003056020057410568204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 8707745989688981749780) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 6198817661073102192664) (lf 8707800059272789360708) (lf 10920940892388331913224)) (node (lf 8781650092016033906830) (lf 136353267253326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1152998479547695112) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 10939924496) (lf 936856485370658884) (lf 87420906365067)) (node (lf 1071961176731336846) (lf 8855392002071987912728) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098997070630109332) (lf 9372026976508780085344) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507057660081) (lf 1153035862943596552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704458261) (lf 1597504) (lf 8560226089090658467876) (lf 5704458261)) (node (lf 69823350956063) (lf 11274649640) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 122607358967856) (lf 1728715) (lf 1728715)) (node (lf 9445854497302812229816) (lf 6494019602851450667020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 7379409277394614468624) (lf 9002812845468741419056) (lf 1302559)) (node (lf 114912455598217) (lf 1080976068271767596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 1004410480854859824) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 6493992582353198022670) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 738678309751390228) (lf 1335431)) (node (lf 15100813457) (lf 1080943082922672144) (lf 9003056039848619868208) (lf 15100813457)) (node (lf 15772246155) (lf 131953610063926) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 122609506648144) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3539297) (lf 140748495519780) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 9371702677753190219800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 62127843385361) (lf 954875276826345536) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573222) (lf 1044923083607834632) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 26939175854089) (lf 954852741401444376) (lf 1153012775078117412) (lf 26939175854089)) (node (lf 133602945163411) (lf 1080950779504066590) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728663) (lf 122606285062156) (lf 1728663) (lf 1728663)) (node (lf 8121131093) (lf 6493920523659648335884) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 17047249022) (lf 8707655927592038826022) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 1080956277062369320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 950352990869733412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140754267570412) (lf 1153018271025725452) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 828752501322055700) (lf 2483200005)) (node (lf 125355601207458) (lf 136349106503696) (lf 8707800049377184710706) (lf 125355601207458)) (node (lf 112713566560397) (lf 9371900852629469298742) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 1062965524495695952) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403029131) (lf 3342703) (lf 801737501433020464) (lf 10403029131)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724066449) (lf 1144037459110920256) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718415) (lf 8560036922513145774088) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817679) (lf 954852741804097566) (lf 7674638258362913259556) (lf 114909770817679)) (node (lf 101717107957927) (lf 900806791725056030) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 1062972117002059788) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 1044923083876270092) (lf 17114800375) (lf 17114800375))) (node (node (lf 119309428007061) (lf 1008916280780783688) (lf 8707655929791062081578) (lf 119309428007061)) (node (lf 5302198343) (lf 9371954888128416448552) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 1071972720797663268) (lf 1925349) (lf 1925349)) (node (lf 17249067249) (lf 9002866868873060663308) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 7010564470111323176980) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 7600977371862391160848) (lf 1071986466035187820) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 131954818023496) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 3277179) (lf 107764488863812) (lf 13758472331)) (node (lf 12819194023) (lf 8265042148516679974936) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 9372026963314640552008) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 855785093397463048) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 116559171977260) (lf 1071957877390688292) (lf 7674638256168252833928)) (node (lf 136901614297257) (lf 7822347315643144585246) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007709) (lf 950363984912433172) (lf 1007709) (lf 1007709)) (node (lf 141303956299961) (lf 9002749775282748817420) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671579275) (lf 7379382255796850196496) (lf 9003056036550084984874) (lf 10671579275)) (node (lf 57729796874249) (lf 16107044908) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1004417077522071594) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1153051256375050252) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 1153049057888632852) (lf 40133852274697)) (node (lf 128104447402149) (lf 7379409281792660979736) (lf 1153051260133146692) (lf 128104447402149)) (node (lf 62127843434573) (lf 136353669906516) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 8707502788712033533960) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 1062963872007028816) (lf 9731956871)) (node (lf 26941055115281) (lf 9372026936926361485336) (lf 26941055115281) (lf 26941055115281)) (node (lf 729159) (lf 950349690455752712) (lf 729159) (lf 729159)) (node (lf 141303419117745) (lf 1153051256106614792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876933) (lf 13691805772) (lf 8707908128071660404772) (lf 10268876933)) (node (lf 140200551833759) (lf 7527091329569755938856) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 14966784160) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 9150296708473952649232) (lf 1044936280431722544) (lf 10551960982613777399822)) (node (lf 128107668971721) (lf 1008919572671741996) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 1062965522348212272) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 1153011674090078222) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3424553) (lf 801728704534691860) (lf 1597579)) (node (lf 319523) (lf 819734301314039824) (lf 1153051258790969392) (lf 319523)) (node (lf 44535388872717) (lf 918834384642506806) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 134154580066420) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110512261243017) (lf 3342691) (lf 101166211137574) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 918817891967926296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858317001) (lf 1144026463994478656) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 6272631650169745866760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 1080971123154092056) (lf 7010528450110397169700) (lf 44531361882121)) (node (lf 133052920774802) (lf 819741997895434270) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023623) (lf 1004396184787566604) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 8559955859918876213260) (lf 16712114405) (lf 16712114405))) (node (node (lf 6715326495144419672198) (lf 112163272884288) (lf 140749837746214) (lf 6715326495144419672198)) (node (lf 112713432342661) (lf 7822320299542938452008) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 1004399484933111844) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544365527102) (lf 8560090967907697573900) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8707601874500905631764) (lf 10000343173)) (node (lf 1368103) (lf 927820693310537744) (lf 936853188446388286) (lf 1368103)) (node (lf 1062963875027697860) (lf 13422362688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835899561) (lf 1062977070374420584) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3482023) (lf 936845490254381104) (lf 11476787339)) (node (lf 59926403915789) (lf 136349643374616) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353737) (lf 7600977402648716738632) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 8707628889501600137224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697043081) (lf 13087604776) (lf 9002803831672416895012) (lf 114908697043081)) (node (lf 135802505339063) (lf 1080950779504230430) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368585) (lf 140752454778892) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 140748226920460) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007049) (lf 1080976073842098252) (lf 8707664936990316838954) (lf 119309428007049)) (node (lf 13490512007) (lf 900819985864507436) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 140752454975524) (lf 1925351) (lf 1925351)) (node (lf 141304358904033) (lf 8781532961585907662860) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 936849887495585812) (lf 9597689991)) (node (lf 57727112241189) (lf 8265069165716397735952) (lf 140753864425588) (lf 57727112241189)) (node (lf 131405666967695) (lf 116561923440716) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 6567671468958578475016) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 3441023) (lf 130854233047150) (lf 918813498284261508)) (node (lf 16040583339) (lf 7822338305145354944536) (lf 16040583339) (lf 16040583339)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1153025967338799112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 139648916504620) (lf 8560145024297365651492) (lf 12013723795)) (node (lf 136351858475176) (lf 9371873817837565493278) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007691) (lf 140752454844436) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 6567788564747913576460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094669) (lf 8855121781696298680336) (lf 1153051258388316202) (lf 10403094669)) (node (lf 99135754527527676485861384) (lf 927851479636181036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 1098994318964588586) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 720657313769357326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 747687708834709540) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 8855148807692109463576) (lf 9003074071839315427408) (lf 128105521160359)) (node (lf 44535523123217) (lf 139653010145376) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148749316948012) (lf 7674512142180183867400) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 13892722831) (lf 1144021517400522768) (lf 1099008062188847212) (lf 13892722831)) (node (lf 62125695672337) (lf 7379454321087469649950) (lf 62125695672337) (lf 62125695672337)) (node (lf 778263) (lf 792708306778325000) (lf 778263) (lf 778263)) (node (lf 9445818464107209818288) (lf 6051171644292049518604) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954846693886673028) (lf 14228414548) (lf 8781713118765142343716) (lf 954846693886673028)) (node (lf 175926223028272) (lf 112161460944936) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 116011631378500) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 8781415867995595816972) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104918) (lf 7527028265980833103888) (lf 140749837828144) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 1080980466318344236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 140751649767472) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 828759097989267470) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 140749837549582) (lf 1106053)) (node (lf 10805829777) (lf 9371702673355143708688) (lf 8707746005082144538672) (lf 10805829777)) (node (lf 1663051) (lf 1144050653250650156) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 950367285460631602) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 3318163) (lf 855774099891798052) (lf 110510650499207)) (node (lf 101716168319113) (lf 756688304577249304) (lf 1153055660595642472) (lf 101716168319113)) (node (lf 62127843418185) (lf 927851479636181056) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 747685508200841224) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124955783) (lf 10939990040) (lf 6494001601647080685604) (lf 113810124955783)) (node (lf 11216124826914660876304) (lf 9150341752166807830558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777875) (lf 1004417075240370184) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8781289767206029213708) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 16107462768) (lf 6494019617145101828134) (lf 3691192343)) (node (lf 565315) (lf 136350717116456) (lf 565315) (lf 565315)) (node (lf 778271) (lf 130856044986478) (lf 778271) (lf 778271)) (node (lf 2105595) (lf 7010555458514021908492) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1062937482922655764) (lf 872488965)) (node (lf 1400995) (lf 9664200720) (lf 936849889508851762) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 8265042165009354391606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487820872) (lf 1062972120357503038) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 801734202898137130) (lf 7379454317793767399558)) (node (lf 15771984011) (lf 100065759117336) (lf 15771984011) (lf 15771984011)) (node (lf 132505178595529) (lf 1144027563506122816) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 7674584199774221926408) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090457605734408) (lf 10940039198) (lf 8781415881189735350308) (lf 10035389090457605734408)) (node (lf 169328146415636) (lf 112160789856286) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510288981) (lf 122607895674892) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 123156241842240) (lf 1153055656166457382) (lf 10330573011789929414664)) (node (lf 125908377182341) (lf 7822338313941447966760) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 950363985986175012) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204578889919) (lf 936849886958714892) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1153014973027663892) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1143993478645547024) (lf 140750643200068) (lf 10847144912192639614982)) (node (lf 1695823) (lf 16107044928) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 140753327874156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 3424633) (lf 140749300826160) (lf 1155085)) (node (lf 16040468651) (lf 954846689523925016) (lf 16040468651) (lf 16040468651)) (node (lf 8265082710607389065360) (lf 7822347338732888768584) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695729) (lf 8560081958509419560968) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559497) (lf 1335340) (lf 8560090981101837107236) (lf 114910844559497)) (node (lf 7010591510958326464662) (lf 8265042151815214858270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 950349691261059092) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 828752500785184780) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576584) (lf 1144030866671910996) (lf 140749837778986) (lf 7969822190145161576584)) (node (lf 1646665) (lf 1144014369366392876) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 140751649685542) (lf 1925315) (lf 1925315)) (node (lf 1157564758855909600) (lf 8781587004781436207116) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 7674701299961603538964) (lf 13355835527)) (node (lf 57727649128485) (lf 9150666003643397701648) (lf 1153051259730493502) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 116562057658446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794823) (lf 878285499884830736) (lf 1062953976402378814) (lf 43432789794823)) (node (lf 855780697633505422) (lf 8855364980474223640600) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704470204565) (lf 9371954912317672259668) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 8707800026287440527368) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074131) (lf 107214598045750) (lf 7674728330355460833316) (lf 46730922074131)) (node (lf 1564735) (lf 9150666011339979096094) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 116009886548010) (lf 1827019) (lf 1827019)) (node (lf 136904835801273) (lf 8781397853597086302220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319053) (lf 6715326490739862650896) (lf 7674647272159237783600) (lf 1319053)) (node (lf 114912455614601) (lf 1144024264971190316) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 122607895969840) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 101165808336910) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8781587005880947834894) (lf 1597573)) (node (lf 123705863954577) (lf 918813493921415184) (lf 9002947953457562779696) (lf 123705863954577)) (node (lf 13758980235) (lf 113261912113206) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 140752455090226) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 3473761) (lf 1062939682751217700) (lf 84122371432581)) (node (lf 128105521225897) (lf 7822176175558769311768) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843418129) (lf 1117002666804314176) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856929871) (lf 855771899257929736) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 132503030800529) (lf 900806791724892190) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777815) (lf 950340894631034892) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 17046683683) (lf 6567833615037838524454) (lf 10268893319)) (node (lf 1613893) (lf 927833887450071080) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 17181179999) (lf 1826975) (lf 1826975)) (node (lf 2105589) (lf 8707655913298387664908) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 6125057704176870785044) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 116557896908816) (lf 9002866889763781591090) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 7822347328837284118582) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 1062965523690389572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885787659) (lf 3211631) (lf 1062942981286101034) (lf 2885787659)) (node (lf 59926672416811) (lf 10201071640) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595473) (lf 1144030862041055296) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718443) (lf 1153011673687425032) (lf 17114718443) (lf 17114718443))) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 828759099465662500) (lf 97316511015049)) (node (lf 11437512784544503578646) (lf 131951999451166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 950373879980359692) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 855771899526365196) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462601) (lf 136350381572160) (lf 7231916403891613597738) (lf 101715094462601)) (node (lf 8412670170696942895236) (lf 8855364989270316662824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1044957720103157796) (lf 876647) (lf 876647)) (node (lf 9445881518900173848766) (lf 1098979473544347660) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 9002803822876323872788) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 8265042144118633463824) (lf 140751448506448) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 113263120072776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 5239505895649074839560) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 1098976176351641650) (lf 81000834017446539126980612)) (node (lf 12819243151) (lf 7527172385566955733016) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609772716176) (lf 9371900862525073948744) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 7674647250169005228040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638247921714299016) (lf 112155286667299) (lf 936849888569327652) (lf 7674638247921714299016)) (node (lf 9076653869361651826838) (lf 8265060166213724373022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187708924056) (lf 1004399483859370004) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1693419988264484952) (lf 8560027917512914272268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269907) (lf 684626311150501904) (lf 1153029268155433002) (lf 1269907)) (node (lf 57729796874309) (lf 13825065004) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 116010826154026) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 1153049057351761932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3244369) (lf 8707800032884510294036) (lf 1122313)) (node (lf 97318121824421) (lf 711652306961285144) (lf 1153035866970128452) (lf 97318121824421)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 720654014831771656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 13087408144) (lf 1062957274937262148) (lf 9731956875)) (node (lf 1071961176328683662) (lf 9150539907251877609496) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9002984002601856041108) (lf 9372063014101892137072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 1153049057083326472) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876947) (lf 13423108168) (lf 8707800041680603316260) (lf 10268876947)) (node (lf 69823216672799) (lf 1116985074618040360) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 116010423418930) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 6567806579146423091212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 34636696870927) (lf 7600770206279531741200) (lf 1153019372953288752) (lf 34636696870927)) (node (lf 128107668906181) (lf 1117004865827602476) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 950373882396278832) (lf 15638241445) (lf 15638241445)) (node (lf 3326223) (lf 828752500919402510) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 747685509006147604) (lf 1597575)) (node (lf 123705863905425) (lf 1116971880478507024) (lf 1153049059767681072) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 136351656640566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 127557510299752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001391241) (lf 3162467) (lf 765703206855852070) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 819738698689380376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192721) (lf 1008918473160097856) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 1062937482117349384) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44531361898505) (lf 954870333587488792) (lf 6494019616045590200356) (lf 44531361898505)) (node (lf 100067571941522) (lf 1116979577059901470) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827015) (lf 950349690724188172) (lf 1827015) (lf 1827015)) (node (lf 16712114419) (lf 828743704692031500) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546503) (lf 109962102112320) (lf 1153018272770555942) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 1116985074618204200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1004396186398179364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 828760197366693900) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 7010501419716539875348) (lf 4630683653)) (node (lf 1026913085091496068) (lf 139647641436176) (lf 9003074055346641010738) (lf 1026913085091496068)) (node (lf 130305886871693) (lf 8855446061760190873654) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803301) (lf 1062972121565462608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3375473) (lf 101166882226224) (lf 11476770955)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1117024657037197376) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 6494019600652427411464) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114910844559503) (lf 954870333990141982) (lf 8560081973902582349860) (lf 114910844559503)) (node (lf 101717107957911) (lf 918821190502973470) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1098994316951322636) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 1062937482385784844) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349897) (lf 1080973874818842696) (lf 8781442906086034505770) (lf 101715631349897)) (node (lf 6912860231) (lf 9150666016837537234984) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 1098994318561935396) (lf 1990885) (lf 1990885)) (node (lf 17249067233) (lf 1153025967607234572) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 8707664924895688933396) (lf 1543626759)) (node (lf 1384489) (lf 8265060158517142978576) (lf 1099008063799459948) (lf 1384489)) (node (lf 131405666967755) (lf 136352864600136) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976939) (lf 6124949611188743929864) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940485) (lf 3416479) (lf 114361558630480) (lf 9731940485)) (node (lf 11476983951) (lf 8855337958876459368472) (lf 11476983951) (lf 11476983951)) (node (lf 1990867) (lf 9372062992111659581512) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 936849886690279432) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 131952334995500) (lf 1098979475154960420) (lf 1204243)) (node (lf 136901614297241) (lf 8265069173412979130398) (lf 136901614297241) (lf 136901614297241)) (node (lf 761883) (lf 950367283447365652) (lf 761883) (lf 761883)) (node (lf 136905775456441) (lf 1153011673955860492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805797013) (lf 7526956208386795044880) (lf 1153049059365027882) (lf 10805797013)) (node (lf 99135754527527676485877828) (lf 16643981356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 1044951123436044330) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 9003083041655174840332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 9003074038853966594068) (lf 40134926016521)) (node (lf 101716705222823) (lf 7526983234382605828120) (lf 8707908152260916215888) (lf 101716705222823)) (node (lf 44535523155985) (lf 139652204838996) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 720657313366704136) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 140751448309840) (lf 113809185431687)) (node (lf 62125695672361) (lf 9372062965723380514840) (lf 62125695672361) (lf 62125695672361)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 1153055654153191432) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295441557) (lf 13825761358) (lf 8781695104366632828964) (lf 14295441557)) (node (lf 17114325151) (lf 7822239234749645635624) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 116011228725310) (lf 2056347) (lf 2056347)) (node (lf 1702429936633921642) (lf 7674611223571009454092) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 10551960982613777367054) (lf 9371657637358869921808) (lf 1062950678941237296) (lf 10551960982613777367054)) (node (lf 119311039013001) (lf 1080977167783411756) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 1071972721602969648) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 6494019603950962294798) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 101165808386068) (lf 1335443)) (node (lf 352291) (lf 7379517363785671557136) (lf 1153052358302613552) (lf 352291)) (node (lf 59928820162573) (lf 954863182198341686) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 134155385372788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 1062940782262845478) (lf 6198790635083801870468)) (node (lf 1342096881098178570) (lf 927825091356885016) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 123709085573325) (lf 954876376337989696) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 6493992579054663139336) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 1144021517937393688) (lf 7231889378995314442276) (lf 44533509398537)) (node (lf 3422855189) (lf 7379517371482252951582) (lf 3422855189) (lf 3422855189)) (node (lf 1630359) (lf 950356287794053132) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 8707529812508821061644) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 113260637044800) (lf 8707745999584586399782) (lf 1253401)) (node (lf 125908377215173) (lf 8265042157312772997160) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 950357388916310052) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884494345342271550) (lf 8707664920497642422284) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 1153011674492731412) (lf 11074084997)) (node (lf 10846928731713944436742) (lf 954842291477413904) (lf 1044939579503476798) (lf 10846928731713944436742)) (node (lf 936861435992506508) (lf 13690830912) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108474212521) (lf 140753059438696) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 3506545) (lf 1044931881311469616) (lf 13624270987)) (node (lf 11068532859376786243596) (lf 139648178307096) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085524113) (lf 7822338331533634011208) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 1153014972222357512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773261) (lf 92369916002344) (lf 1153018272636338212) (lf 97317584773261)) (node (lf 101717107859607) (lf 1116979577060065310) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 950349690858405902) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 6125057699778824273932) (lf 17114783975) (lf 17114783975))) (node (node (lf 6789122479188201341064) (lf 1144026468625399884) (lf 1153019372550635562) (lf 6789122479188201341064)) (node (lf 15503843527) (lf 918834384642424876) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 950352991003951142) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 9002893890470824935436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 1062950677062189076) (lf 10134560903)) (node (lf 26940786663433) (lf 8855364976076177129488) (lf 8560172060188781084734) (lf 26940786663433)) (node (lf 131405532717255) (lf 123158993305676) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846266603) (lf 828739306377019400) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3473791) (lf 134152767930484) (lf 1171471)) (node (lf 16040419471) (lf 8855355973274968883224) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632900) (lf 9372026965513663807564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 7674728314962298044424) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 139651063988268) (lf 8707718976887310499876) (lf 12013756563)) (node (lf 136351858475160) (lf 8855392005370522796062) (lf 136351858475160) (lf 136351858475160)) (node (lf 614427) (lf 116009483894820) (lf 614427) (lf 614427)) (node (lf 136905641107641) (lf 828753600296828940) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269909) (lf 9150269686876188377104) (lf 1153052357899960362) (lf 1269909)) (node (lf 114912455614661) (lf 954873077803057196) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 140751649718314) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 738678309348737038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 765702107344224292) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 9150296712871999160344) (lf 1153051260938453072) (lf 128104447402121)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 8707529810309797806088) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671480971) (lf 734173610880778264) (lf 140753327358060) (lf 10671480971)) (node (lf 35737416572945) (lf 7527028273677414498334) (lf 35737416572945) (lf 35737416572945)) (node (lf 974919) (lf 950356287525617672) (lf 974919) (lf 974919)) (node (lf 9445818464106941382832) (lf 6124958620587021942796) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 14227767363) (lf 9003074047650059616292) (lf 1237015)) (node (lf 21475369022) (lf 113260972589096) (lf 21475369022) (lf 21475369022)) (node (lf 6241820749) (lf 116012436684880) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 9002776796880513089548) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104910) (lf 7600815242275805528080) (lf 8560145030894435418160) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 1117009263874179116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 140752455073840) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 7231916388498450808846) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c7754ee98452034475382b705560ae47318ebb1dce39ce05b9318903f034475385e12649090601a8031261a39f2001ceb31d8a4c3c40f881301a23a9c10d832b048208fc2d78605000601647748e7326520a8c993532981a23a9c155932785be3aea987c229062e0344753815b1cfa08a418c8707064a3baa120c0d11d4e086c19583351d66096412052ff87c2148c305864ea5fb14f429152fb8bd6193297cc6d30c994b4e03582548ee7012c969476b8ed614343b947e591a61f9297bc5ef26414bd646d88c28f931f2400247cd8f9a0012335c66b0af1230646088aaa5e71e2c05a528f83ce3a4a1d8c38908760ec2776c3870bc613741cb4edf84464a3a4a7c4330af11f6e3ed8804915b15cc2204239844617bc11c489d8bea2266111823880cf019c291482987120ec2410c06b0a4508ce1118045046508d611182348463088c97e40d18462034240bc5b1102a234c44c47d784464bd23e5c7d711590a7e468881284630884767821f104103460688ec5044608c414f8235046617d40228ee70576398a14fc23104460a7c2fa8234853f08c477380d11d8a088c11b823504663b7c2f780451dca398c2228421129d08ee11185f9046908c676b87cb053e3b3c11d8025008a013411880491cc63b7c73e83231dd6205c75d92f908424c9240bc7931dbe398c773844508424bfa11dc7cb05123b941388eb30c020a7c76782230476174c2fa85fb0bf23b9c76f8eeb070e1c141918e7d10523aec0f4889c8fa31f4440b489d844608ec2fd8edf0bea3b9c0688ec51cc6111421092fb25e520a61508659104a16c43eb889c8f970344762822310521f2c75d4829844620a4776823b0b6a0aa2776c29f1d9e034476280450092398c73e82bb06463b9c3c98eea905303447628223001202dc11d8e630bea0aec77344638716019c231860f07890a8632c82a08cbf197c3308578853f0a7c410cebb0f9f088c3e785b50b6e0c7400c82a88f9f088c11d800900160c742e282a8853f03447628223053e1f2e15682af1cc63b9c022930e853f0a7c1958ed705123b9406882571d8a088c3e785b70bea17ec11892f706363b9c76f84190032196436384210542398c40f80dd0f96043441483068f9f088c11d8025008a01347318edf25f2108477387911dd90a7e76b825701a23b14111827105123acc7728601048220543e78821053e398c022823b0bea3b9c32c82af05410a7e05782ad053d03460688ed6a64b1e4c77353238bf24c7e111931ea643088c11d531f808a08ea98ec389009a17ec1d6531b871201342fd83aea633198c1545317843a090298ac7cb10260902989c2230bde08d2988c8d1103d4c3e2fa823aa61b398c0f18e92a61714f427647e78fce4c26460884881a30a0411182371dbe4c2411a80491cfa0114731802500160e1c11185b70ba617bc2fa85f91dca3b9c775842109ba0e5c42288490f961f4440988970fce4c2c75d80af056a0342985c2c7058a0b047748e731d66195c2ff8059043a16c4123870506560c6c767530985024c1e1118232846f088c02685fb046d4bfe4a8831f1dae3a9c97f823b046a3b14144894f1dc94c1633680c305514c0e0ad93018e0e0c7297fced7050208d411985b500120aa297ec5f90e0e0c74005823aa5f70bc430c8951047617d477382df0d8e1bec5f6494f8c320bc44a78025008a398c97992f91d760b7c77486c317da1bec3c886fea5f302bc97c87cb103e0a7a97cc7e301a14bde2e985f51dce196436382a10cf6207c46888a6a5eb0c5c18c800b0b6e08ea979ce6305e239cc0a78111141d4bc629d85a6a5df087c02c8242a5db236c40352e78be61e52972c5051012232443f4a4b94964b9c972848708e2297a525d2ed25ca294423a8a4aa5db4bb4661847719954bb6247848319794bae11492e9839e0c72973c495091211f466d52e594aa296423d8a48a5c70154300824296df2dbc3118be4a5c31cac3a792df87064b7646388c910754b6e2c485a10b3e1ea42b98464960b2c1457e8b4b0c422d2296cc8bd10a93ab62c48543097e169a754ca7514fa187c53f4b6781e64b52582cb67160e187c5824b678c4618945b346538dde194632985b30ca13a0613082591d5139e673c8e81063e3ab273cc323064239e296bc589093e102c23352d5839a07ea695c58b25710f861f783e10a4534a66948d2b0a4510160ea802287ff101428583fea5a70e2427385f707614b4611185fb0475199633386650af14b3e2a581c4a59b073c0e88022a597152c0e352c991164b1e46b8874a58b102421252c3882611b2960d089050242ea434cf2305023ca23d3c58d0a461e9c2bc47d98fb221a295fc377171113f628184fd0f354af62c583b90816127423352bb8b12129495cc3b908d54ade2c484b10b494ad6205843ca5671c2c18e52b18b0e14e40c181f703524abe40388db0ff54ab61ab854d038d4aae3cd880d112623820e4c7430ba106fe0e4850f037d030606082a8a55317fc32d8696a54f17ac32452a58d021a242e852a38a721d2a950c36925314a7e0bb82110aa307040e1809706b913ce26884f30aa2138a94ec5810a4e15ec2cb529b839a07f294cc18903e54a5e2c084970a66166a94ac57d0b021234949c5330b2502d605a80b90af14a462e485b5251f012411d528d82b60c6a945c21b045d) (ReplayFast.packedGroup 6 0x22e2a23c16309db14fc276544586020e0aa21c7b328071cd43b653f786da1cac2c381830a72500c9fb53a18b0e4e82a20c5e90ba150fe0c181a4a7ab134c9ea543d8e1e1d42a1dc07303514a662c3836f253150e61b39418a86f06fca1ac1c103220d729c6c3b9271950ce28f81c0a8634b64400542f8e9e1a4ca0bd417119521e644988788ff3210c3fc542da7321fd2a15c8db10c150a618082ff142906ae0398077153506860d584f9034120164028583089e210c43554278f864f42a12c76927124cb2a0cc58d2831508e2598444a8430694a0fd399107513b626984eca70b134c9c2528f89a64a3aa0ec8410709506e1b5837ea8331ed435487aca82f1b3ca0ac8bd1175504e28785210ed950463438794a74f15e43ca93a70d0e105aa07c7370c5a1da2a06c5230ed219041e2540b8c421d3aa04c39f09d1501e2c687b30e6a1eaa276c71f09d9501634986cea807236c41b88c30ff60e0c3a7826b035150062538d2aa5ff161c97f52618d761b0493052ab8b0a4aaa1a4c53906914ffe9f5874aa69716149a553fd8c3e0f6a9fdc40b0af14fe6298929d0e2a4c329fbc80711b207cc2b0879a8693069476b874a868f0d1c2908348a5574aac0f953f582ee4fce0c8854103854fc630f86ce901b20340f952f1a5e20e029f7c09925954fb696681eaa7d74b1c46253e981b205529f3c08f0106008a9f2c7150e954f8e2c781cd03f62d9c0768131268a0702985c4d326154f8601d80dc9063236c41853df8d5e4f6299ec4d10af64a7438a933ca7bb4d5c46153db876a21f646d887d0a094f6639d873f0ba14d462b09350a7af134c0bb93d58a8213b29e9c70f0e954f462c484bd0a8616929c8c3690b0e06249c853cf86d2161c0c4853127214f362bd8715267121064218840a7970d7487053c991be219e45e8866a78f20dc1be53c581b24f0e34384bb08814f0603a81a8a77f130c2d553bd8f6e16a29ddc5352773187c3a753b38b1208249d945938a5e12442c9537589a64dd29add35b11214ede03a8002a76b1364269817ca76706641b8929aa76303fc01153af895e11aa9d6c4b70b494eae31b93a70ba14ea603a81a2a74f19fc3be8794a74b14bc2498594a74703f495e536d906e20fc46d8893100e22449b681f2a7434d340c1889503e6203e421880ea73f12e42d34833919220ca9cec1a5273722349ccc8c90ffd4e5e39b87330ba14e564488893107e0e129c9c17300454bfe97f81f2a7230dfc9c7c837107e236c4498807112207cc2ab8596a6930dac9a452f1a5e223629a4d34926a94e363538464a6c34d84403538b8f021dfc2e8538989ae1dfc386480d901a4d6e9ad8380a70f134c2765385873213a29c1c0d90946102c21f5381880e110a9bfc19926e14df626984e8a6f7224c44853798e6a4dde2c6877926d14dd60bb84ec9d9f08542d446d38cba1b4c767537382b60c5a957d2af03494dc6103929a815316341bb86a90f5d029e053800701514dbe3bc858d06ee1eaa996c63726594be630385e925f14db627c8596a6d71abc35985d0a6d31aa43d453678f721cd42c687170e3a1de43d493658d3a1a842e853638a9a070a9b0c8db11114d7e04792cca65715349954b67832e2d9a0eac1d501da07ea99bc52d09a24cda9aec89126b7224c41f53338b12084c999487589a214b40c1816d034a1fec3fe88db11ae201c43a81f30aae138a9acc5490c821dc29abc8db11b14d562c2873106d61e6a9a9c88925394d462c2873106de1e6a9a7c25306a14d362998596a6971e6c9a4c8d911b64d1e41b837ea68b05d40b78022a68716242d453418b124cca99fc3b908054cf696484e2a6770f74428c87511ae214299cc4d10a4e138c964929ca66f138c0d2933590ea235c3fe53338a8a4c3a998c18d03854cbe30387a8a65b1cd42c6862d0ba21e0434e87a8a65706440e1532981c60492993c7170e3a1742992c89310194c6694e93159122224c41f837ea61f1f042d4530d8e964c0e448889311994bfe1bf880725e3236c41b52e9882a15e296dc58925e14b4e29e84eaa51f0e642754eeb8a7206a2409c07b0c2b204c46887dc8c27185430985229dd31d043d54ee7844a18549694ee58b8a17249744ed7919a200e449880287c317b41f0864e9d9f17a434542a1844e3b5a10dc21b05660a8273ec76306b9000e0018ecf01a23a9c18f8e7c9daf02dc154400380063b5a13dc6e70bd2183413d864a9d8b08a49814eb38cb63aca75dc50b0a1a4b6a759c0b10545341e39c85490c8e1dba682c2290e0e0c6a425c887109519ae14f8810886f10dc2bc424184ee0952117c1b106c9000e33580d11d4e086c987832b066a3acc12080031dca176c300825d045e4c544084003a61e0ce419b800304523414683828f1d763bac38393010eba17ac0ad872506ca150497f84ea9d77034475383251cfb39f40f28e92848303441208ea69cc710d42bc466b81a23a9c114866b1d760ac49478e628cd703447538d051a0e4c143358e63057a3b9c331878b018215e2335c0b703c219ac154481f877a008a035c38709ba0e52001cec501a23a9c00182591d66095c19a822904ce3b94306825500d201ac0098d051a0e0c6c2db87090a461d9c1b0854b0c9d000e0018335261d000e76280d11d4e086c00188d110223ba440f8241045d207e0688ea70bca)) (q (ReplayFast.packedGroup 6 0x3f423554e58f6e5392a78c3cd10f953be2f683aca9db102421186bb089553ae346824905d953a6124834ea9af2214a6b94dd071e1c3c27854dba9b606a2a73c04d25a1536e9cc94daa9cb1d04a71c7790f555386981859aa9bf1d3427f83d6a9bb187c3a854db911a166aa6cc8890b35535ea3688850c3e0f5c27f874ea9ab1a9ca69c7790f515346204844aa99f1c5427154cd879a1d3aa65c51d0edd5326a15844aa93f0f4c936549b80960eb2a3dd33509c150a61248346a7c710bc2bc53af8d26112a9d2c5ed07514e3e1b39406a71b1ce43b7538180f61f343ef536d87720fea99cc03d008213aa996c0630a454b8e0ca8022a53f14fc3ac83f326f9215e211844b2856215a767c58327013a062c1949a89d3134c27448d784164f8a46ac541253d234e103949e8b0316049c748d18b024db2464c54b28f5231e3dc932c917b15ec99c48758b0e21d245ac04525a122ce253938c91530bcca1448a58b164eba44dc5812749225e2c48ece84830894120489384be3a02421c26325c507d62c381f4847f087411f459b8b02166a121c21d0485091e10e82468547087c15142a5843e0a921c9c38707250e561c38394872f0e1c1cb44e589a21392226c5830899138e26884e289bf134426f45998b0216623cdc5850f3507e62c381f883e3161c0f841f78b0e07da3cec5850f391e662c287988f4316143d044538b06114a228c58308a1112e2c1844a889f160c227482f908620ba3eac8930fa91f3646987cc908f234c423488791a622a242dc8bd10b51fde45e87f690ff232443f481d91922072442c8c9118d158e46b856290b3235c42c482d91ae20b2413c8d7104d20d641a88b4910720d44524871906a21c2426c83510991fb644387ec8fc3221c3f0477791661dda2d8c8d10b611f2646887c88eef23543bb45b1912e16c2440c89b0b61158e44285628a0b220c282487f90fe14123eac8810a0900163ea80048fa71f4c00254c78c02091610e82448b2716042c941f38b0e07caa62c5330b2b16042ca54c380320c72a60c70702ba0cdc18d53858a7a4e12a5fc1cd040a52f60c681fc8f3f16143cf54bb8e5e4a8a950c58725414cbe2c6932ea73f16249cf545d8a9a5172a2dc7c328b5518e2a59462a8c3129ca3054198ef25062995c35726554dce1149372a5a7134c96953bd8b1a4ef2776c0371dd93ace10f8eb29a0f0d546834b678b1e2d9a96ac58f25a94c061149300a587162c96152b384524aca1d4c38907510ebe1c483ae8e1b135c38640c1844e03020b0c4d902c1095611282548b5716242d545a78b12169a2d2c5890b4913c626984f089d7134c27544ef89a613ba20bc38d082d0eae1c483aa875b0e241d644678b16119a1e2c38b07890aa611382a888d3162c23444658b161192235c58b08d511b62c5846c8f6316343d847a98b1a1ea23d6c58d0f593a9e0688ea6863b08a418e431b84520c6a18bc229062d0c661148318a51b08a494652ad83224ab2100c58f04014a6e2c7929a83f7163c0fd41fd8b1e07f20ffc58f03fd1eae2c687aa8f5f16343d7534d8a864d32a03c779280d4e2639d93889ce7089c7395305844e4c1295bc543256d52e610880d701a652de0119345296b062c0e053bf8b1208549df54b38b12085426187c30b5552c63fd81a8a5eb151410a92f4a7571db43b5940f0e664eaaa57c199295b0dc4101c58f04054dc62c7819906e24dc2a55c501035152a60c194a4a94f076c2bc54a582da0692a51c3bb0a4552860b1949ca93f163c5b380d30252008c0c992d4a93b03640f5549b83e2157c2265499877212a420154978812108a9cdc01302f94a4e299858103524e6c9495495a8de50441d6549388161102a48c5490f7e19043b4548fa7ba1d2a9bfc58d06ea4dfaa46c2530c2d522e01d809ea9131e3422254878b7e192aa04c4d30e465022997c73f265d4cde0b69336a90b1cac9fc548383d20552a40c0d702f607aaa3fc67f27b151f60698022a8a3162c1dc852283ab163c0ea544987d2148a9d6c4dd1bf14d362c484b10b4d230618186ce909323044244853a892214a42ec89310b922462c493ac90ab21441eb47ff8b024d34448888d1126232446687ff28a103ce45e84ff10aa0f6a076c0ed01e6008aa28c53900f21894a2845978b02165aa3dc4c10132070428f8402a8f314e403c862528ef06a476b874ea8eb127c21e46cb8ed21e5430c86710d9551ce2c3818303e522ee2c6883b107a232445e88c711761d3c36787270d1a1ea2a38d39903514c3e0b19386a5eb16249874861a5ea2182a37c77d0ef61742a36c8c910a551ae9cd81a0a8d3507c0d454658d065192a33c7ff119220ec1bf5451a8a206a2a32c67f0ba1518e0c6820b01320702a30c6ab257150e63bc9438a6ef1ed49bb4beb88e22faaa2fc77906ee50622d4c5890f8616a246dc74f1186236646d858511b21e6a9b4c58d26d14de63df9378a8bb1ce41ab8770a8b7162410793bea7031b242258671270151662c686a70f52147407e93aea8af1cbc3a74ee98b1e0dd4774484fa856213a95cc58f02124ae2270c4d109c151562c78547041a16a2274c4e9270a0e7c3455453a8420e1299bc715266d20362c3880c900f161c1c188371076236c4648807118e07cca28c5030e9d513e310862517c551361da83daa8971b4446394499192) (q (ReplayFast.packedGroup 6 0x5662b47c2a905be1e043d8568d8c8a13041ff539b800e4e6ab1dc0490e9b17e499043cb801200640be41a789a20f2c439887b258e21f43ed88c5034e0f343a652af83064abca3946ff898e1bfa279c04b105113963498ab48797134427984e50796069c3fd87db10fa233cb1d43cb87960f4c43e88c30e99566603a9598ad1715542cb43f58afe138a1f2c3f507ca148a305c60b0c12148ab44c6b705d55a16b428466ad0f15ec271533b890e4ceab42c2e508c94fae9f584e2ad07216421455138afe10a4a8984e2acf71c54b3d56818d0e0372b3fc7312caf595c2ca567d8bea4c82512c72b0e5e2892b3dc57b2b454a569ce9294acf3061c0d2567782b605f2b3ac52b2ce71c542bf95a289c30e4427056718e561cbc61a566f8e964c0c2ca4c398e561cbc61c566d8a7222149cc874f0a060692946c70925192c860c18b20acd712ac2d556698aae15549555667830e0d22417c82f119d599625b85aa9df7150c9a14e6f9df639bc08d8fe2acc7125c2cc56618b020dfa965c09d06a60644965565f896a03640a7565d874205ec969565b814e39b2b2cc6872569595e46c8888acab01cc0d056538d0e10f2b28c5490c820feaa75c0df29d5593e00480a0ac9b2a7495b8a9aaa2b14a4a8a564b909a0012b24c10908d9591e5b68d071795591694e9643aaa62222b20c4a108d1522e030948aac7f0e342bc563d8d521ebab1dc3c90e9958e603b8124ac6f0e3c21f56358af61652b19c6a708c958c603a861f2a89552e395954aa6a323749a8562f8e561d2ab16c249052d18fe31a863f0ba158ae32e85d0910322044258392ac531ad43d855b581c656d422756278c8e1dc2090c0e30241589607181f0ac47482c26e9050ac43190c3b5561f8be60eb2b0ec61f0a6a1cac20483b50d26112cb0b8864ac370f14291552981c654a2b0cc4df2a2610aa962c57f258a544c26f556190ca2374ab05617910a1d3ab0ac7d51199584e1c78442ab7f56fc0f856118bee0ea2b07c8cd2c1b4dec2cb560b8d0e1a0c1d65609910a1d2ab03c191038d58161dc8464ac07063c0e056018c421d42affd38709d61c3c1c794deabfb157421455fb910a51b4a6f55f98112063cae555f7842202640df547f8d0651faaf5c1750a9a57ac1ac95e50e3a148428985190e6e071c993946f01124d1496692e8abeb143429081c0abe7011c1d555f18a9a0d64af295ef8a42070aaf6c575088157ae2a68359275557a62fb83aeabcf0ed4a6855e58a9a190c1ac8770abc715ec293848507225442af0c04b075d545ea8b84e2abbf03649c1840b2bbb0ebc2f98440a7571efc9d555db81fe0414011551b8942102ca8d52b589424ad2aecd3670f29229635588a48497092c03655d786b2575604b81beaba706340ea8b672689542604b9508aba31ecc3bc95cf8e6a1ea2ae6c63d0ba1572e2a68359038957262fd8828ab8f1cbc9fc55c58a42071aae1c867111d57060c681c6ab7f140422655bd88e65342addc0df05e2053aa5bc18f296d56e63c7876eab6f1a4c228844f0a0256d62af81f091af063446b55b38d661abc99355b18cba1a2aad7c7790f6a5532ad6c37503f956ae269857909d607ac02384352aa956a61c78424ab4f219c46f879e900b060c07188050349569601e81eaa6770e442bf933b09c1568e9ff84e2ab431ad43e3559f808e0eb2acec6ab08c9566e9e48798ab33060c07181a32a7f4e64a9f4107820e4b52acbc4bd0a86169aacac1cd2b270664ac8c37103f9563e0cc92d4ab1b51b41ed558b809607aaac4c70f09bd51c6a38953eab0f0e3c0b184eaab0b058c0d055838a6e1c3c278838f295556062b98442aaff0104050557d8e820dd43d8557b8e82534aabcc1830a72102407181f11012202c442939910ce0694226816309fe4f4c9c35577830655d60718e80aae71eac3d483670d1a07dc227957190ce202aab7d46f0af154ce2999532aadb0694ab5c5030e9555a6020803b08894cd699a81a0aacf10342e8556586e253a2ab1d2a5081a10f2ab0c44b2abf15743cc555d83ca4e1aaadc1f32ab315843cd555782c61e3c9c35555816a0372aa9d2ed26ae4d469a89298aaa31edcaa7c7792a9b1d041b987aaaa971c540b68348aa9314ec2d255478e561e62aa2d52b1dae515aaa1c03d0141550635a846890a3214426f552d81aa54b2a9fc80910ca3a02a55d4ab07b154f628083d8aa7700ec06e8011014154e6395879aa95b037ca56530f8e1e4c3a230c66508c2105aa9bc16d034154d61dc8466aa6705b4a67553183ce1102a97c1e509d954b6207843eaa57061c0d45529876a1132a93c55d0899549602083aaa5c7066c97155238a8a1f142d255218a8a1f042d2551f81fa11a2a44d38507325222a8ec0fd02a54e4e18780d902aa02140489392aa371aac23452c9a592137aa8cc78b0af14e4e20580d927064b34220815103d61a140789393075d4fb606c93ecaa2f4b1c4458596aa2b0e4427084232a27216c43b54cf8af6533aa88c4e1258e222c2ca48558afe0e4442a84e0aa1f112c36487d98fb222fa9fec3b527f954360c98022aa17037ca84c3090295541e28792d4aa0b04f49f654cba9961002a81c5f7075954069f584dea9ff102c23254fd8abe1132a7dc5db2515533e2ca888b258e533aa7cc5952592138aa7bc19302c153d63bc87aca9e7) (ReplayFast.packedGroup 6 0x5df63a0977caf1b1284b29c389071a594abc5c553089d3ac62a08eb0af131de42c69787871a13540e68578af0b0e241c580990a960ff2bc1cf851f560abc7b85193871a0e2cb194ec79d363b1c89b825b232559461c4838b2ca15dbe142976eaf0314fc275577f8a9a13541c587392efb06442914fe581c63f92bbdd01d064240524e3c99d072226924dfc9bf13720e444e3485388f6513442986d081e303c42098466aef31ee4ae75777895a08542d5536d894e4db2273c4e7075d573631995cca743151c9de4a138b16162450993a117ea11f45f053a18902124c5ee4a138b1616245098a1108f228329b0d36103e9370e2aa856127410ec602385f3076136be2448c8a8d4b1a9434f85d09b2709241a64843843a210a684c58d0b121d8c3e34cf999ee1bc46e48dbd04b6343267bccf91b2636bc1318cf699f3370c67c825d1a11370e12d82691b85522e09d948aaeeb089c15485c700455dce10c8d90aee335846b682ab1ad15dbe2f7804511315db628d850903ce070a713d3952539386e1b68abe9bb735846c282b91ad934d66d48d298a2e146428d85091c4e34a268ecddb1a3a0acc69a4ddb85620af46ed4d979a32365c15a8db29bc337841588d3c9bcf379c15d8e1aaed70af4723576988f25c62bb2c5ef2ec95d9e0f281c4aecb0a2cbabc03f113109fe13f97569c4f0af4713576385221bcc188576188422f6abafd7491af15d762b485670d3e19babadc60d04a95d6659d839116695d262c6858f2e925d64ba38c4aaeb35d2460457578c1a018412a5477830651dabaad7551b82340412d8d9caeab5d5412c825f19ed5d5667c82651b2519ee32b867aaea711249545751807a028aba7c05300f55d3616c8350ae93163cba4974b86da0dac58d57498b1a30642c6858f06d22ccaba0c58d0b1e5d02ba3c36f16455cf602a973c90230154122465b90220a7c98b42a38cb60a8aba2c6c30bfe18a2ba1c0592e795d065bc8af92e7f0db45c4573d8c0a090ab9dc0b3021558d62939634ae73090cb9bc6292e6b220c40d573380ba042ab98c54726855cbe2a68770814b15242a680a48fcf00cc1c987e701995cb62a38217273d5cae1da84790899489e82e914f063e489ab92d725198611e466d5729a2a60c7c9144cbd891632f2b93c47508f6330265ec47f092232f2b92c473090a332ab91c53f0e3e4df2351c6a3077e1192342c40b09421a141d1843c87e70fcc2f68041075d532e2a494caae43084cacb412188ee0482b8fc51f07d20702b0cc5292c315c762f485f10ed15c6e29784790b295c66297859aae2f2b049c28ac2abf714d430f95faae2b237c470886726f6112c27a8594ae271a4c9d787312b4d5c462a0808f02f20702b87c1770a8213ac9c385f7290207aca4e80d3075a0264a5b81c0ae1b4c542cb544f808217b41f983aca20f198c2fa868a8f331cac3cc4eb182ee13aa74fd415111d3a6e74f826704c209ac74d4e9f9d3e09a412e8eb09d3f441c74f4b6f96da513c5b78c02ae1700f405250cba106426c12e90caae1304ac0a08466ae0f14c4245966eae0b25844b193d8807300d401c80311e355c0e2488485137953e629394f8ae031fe444a56ff893e1692973c72325ce4df2b7ed12922fe0abc89e56fb9eaa45fc15d913ca0f70c8483d56f9a27e3d5c15d9180adef43fc15a90b2adeb4c1433496f3818215e2b78c2b3204d441e1319106a4570a0c9835119a23248ac15982b11f3d48ae8a482b51e8944668de9119057a3dba8a0d141245647ac1559148a4570abc159912ca28346f48d482b92231414e9159053064a4502b77c5f504695bb629d9342add75bac246849715bd5bae4ee848b13ad5ba634187230f295b9e2a98594adcb058cb6556d186ce5b42b71c57d0b295b862be848b0b295b7e112822305315b7630c83c0adb7012402684eaaccf16fc324409181220a640228154ac870624397853106de59a4a70d6430b2d4c3e4429399261d4ee6298849129c24ee2947c53d270a4a3c38781632ccd0f7629c861f00ea06a4a1883dcadb314e40d256318a7258c2987c539261e52eab6bc55d08955b561c783dcad8722149dd530fa61e0692b33c72f2ccd4ec60849692832f5ab4b61929b039a07fc0bd819727615b4e260864508051e663a593dd0f315b4635487af0f5a143439f84eb270e17dc9c556cf8a3e065c233841300455b3623584690a3e15d410156cb8a7a4a3ab64c043008e13aa076d6ad01da1016b56820103fe065c20256c7a7b21ebab62c0ef01ea008ab61d29b2d5a0734287819703fe07ac27580b3008e008ab60c1d1039e02440428022ad7f0114b3e56bd85fa43029f4c4b527d14f7e3d593df0f595aee26590f6ad7314cc2cb56b78b6e0c62469c0fb02a2054c06b88d2ad6b026c0a943c18a1e147c20040f7878203dc23356b385724472b58c5c50e495a3604d968caa2f15eca8b547d81ae51f2b57c4c102a953de0e994f6ad5b064c94d56ab856e0af482656a98fc2228ab53c409089d0d263878348ad4b1a4c3cf4b21830e2c82a86c1972a195a8e03a81a0a75f121c20483b5275d5a8607c81feac2b03e4100482fac2a1d3a194c82f06515a7e34687a8ad3b12e42d5569b80de0ff2b4cc39121e14ffe9ff84dead2f17143455695839e5a4e20b8578ac3315fc1c89618ad231c540d35599876a)))) (q (q (ReplayFast.packedGroup 6 0x621e3be82a8b10b14ec9c395032f69620e33a82fd01963e3ac40c3bd25f95a5e2db9696b0ff4c142bc442b8cc60aa2213c4270aa610aabd7c2e92f5e0b9ac32c78d30de6192c3ec62117394f769ee93baa9df0faca77423f853e08fac3dc04902f902361de808d080161e6071844cb0ef017404f4af195e20e4456d4c3b8e5e30ea0cac347069e065418e5255a3ee49443619254b0eb5ca482f4345868a0d0c29158738e821eba284c5090af161c62c69305016e15e43c082a8b0df17c42f984f0b0db4b8c96680d303d533362958535199961ae0378152adc711ccb715869816e0372c33c5f9113160fe985983ea6a320249a85865a6160eb4278551f895e1aaca8f586398a618945c158618c4a15fc1c89500b0bf02f4176585d8d4a1beac27c5310afa613ac2dcc0b00ea286ac2cc72b2f81615e9719450b0ab0aac84a57c982da1c541fa44a7894e5f22c29c0df05d95f8625397e0a8c7574ca31585188e6328a61dc72b1875613e38a92c8a52b061c94a584d8a62165c4468885273255b2c25c211259650d2bebd7d71919612622b84cab08f1cbc3a5526f872249ba964c48507224b242ca40f18772514407892e2b08b11a423683b9099d610e0b1943eb0835a7c639583fa63a13c2c1ed7d1297129462428a50b0771c3c9eb58398e1e4c2a274c53d09d160de2be96b8b06b05dcc019833a6720702c18d415107960be30f9616b05b31dc62c982b8e2a5f62c14c36918315d2eba58b32ad3f5f042819336a67f150c252933e8d9b20ec41e8885282a1d2c36687272d3d609e1b688d909f24b82c12c8a905f22db2c11d1f3216d608618082fb16d9607e1b69347302f4bb49ab9816b03b0be41c2581b86da4bfc2b0934ab0334dac3d455fd8aaa57f299bc57f266d5a0e0b9817b00452366395836d0706203441b856111b11fce20480e303e2048c2ab96830fe5605e1b69815aa721584a3951f3a3e6168c8fe5813a4b2168c9255811a5da4d5c0fa85612a7151de29c874e917f14e4a3b485d90ba22fa5fdcb1917f6038c50c580f8f6e538ac06c6a906e60bb2611c72f0e56308ab44c5c3044e1724b44580b855216d4990580987161354291569580321364b4a58078cea1b32c02c58d09a61de405a54b58a8205c4a5a55018a565402164c2cd05921ec2c01ceb10a82540c9ba54b78a1e52dac00c28907d6013abf6c0f504a25fb2b7ecfdb06423e82941c2c305820d3a2a8c50d0a421d042a852158a0e14540e051f9adfa47e415c82ab23b547e690d82b32371475690a9283055e47528d7d1af05760ab48e651afa40e0ad48d74ffda3e63ff422491f8afff062c0b057fd8a0e14540e155ef8a1a57ba036c18f00d9092e07a83bd049550d62a58099286a57dabfdc57703d5547618684af2a395fe6b7782350bf21e525dacb9f176a5fde39593feafeb3c7c78782b91e295fce114822506995fc628984d7063a0d32a19c50b28655fbe92e906309ba491abf6c3bd00d95fae20183fd0bda20a2be7c5412f9d5fa602e803b01455f9e2a581c1038602741ae57e58a564f92bf1c54b1d6205dc1f681c094bb123c245847514b9532634988510d9e13d4a6488b6a85f5a9c3ec86ce90a31caca17408190a20f5a03fc07f000202023a4c74909ee1d42bf0c6ab2c095f7e39597dd8d261e7c9e496a6afb315fc29597d8afb71c5429583010c42505ea0b9600afb3187c1c89501aa021d42b88ceb126ea5c44a8157d78e5e4ffabeac191012e0d4c0e356dd871e5b72961c3730e8206441a994e88207040c96157d386d2286abe8c18f01160702be7ceb102ee4dd42fb81eb2d920eb29ffc5350afe0e4438a93feaf9b1e3c9ba55058a8e169c04780832a094dbe9a1850d26dd5ac62da96b0af9703f4a9ac4a92a695f263558d2aaf8f1de43d593df0a1a4b9abe2c2fb06f95f0e2a184a50b4d5f0629c816d2ce55efe07e86b508d55ef6186824925a15ad634984750d99205e26096b48e0b1c1440b8242af770be41be45858b0a4d5c43e85592a715d5625685a70a16143c233857503f513862bf84e0a5a3191404d84c12d1a0a6404892d099f333e4baa57058e825c12b87c2112e1d5a3e05e968ea67714a499d55d3840e574aaa2c5392a8921562948854a9bb14bca6e5763828e5d8aba3c36b2e8d5c9665e9724ae4f11fcb9354f98af653e2b8fc50b2e3d5ee629c9456af6f14e4a9557a58b1a5e92273c5f709cd522e13c948aa45700fc91555ad833256b2459c58d11655446293857b2a215ed629d84eaae63084cb9854098a7a50225b3c20716cd5ece34996d70f395ec639f873b27164d943d652fd89a64bf2bd7c4d32f5b15e4230c0bf08c15eae10a8eaca663081499857a980c60f8c1e248578812215abd3c4092e555e9626a838b0a9a1cd429156a1840e0734b50570787120e2c2e085b90a7a5c1a721c5330a5a270a705ce0b1b660c8472157a3812e1932bd0c389071a036425d843eaf3f14fc9be547587120e34a3a579d8a764df2bc2c38d071612b407e8466ae0f0fec1fe809b0c95533e25a9784a21f0e241c680d908853b1e29894ce9d6b12d421f4e9b85062262132c33b04c9224e2be970684cb3a6c7638893221e099475a579b87120e2c2a58400af331e6cbcbc50303e55e56321829aaf275e448e282b923555e4615582b323ed5e3e2c684d50716) (q (ReplayFast.packedGroup 6 0x2aec182861f304e2afa292c7c309565522225c80507ba20044e883dd2f560854a5998bb0ef21edc9de96ed0b561434292846f0f521a3455895890c3e636420483b50d92112c33888650f2a2214a1e58d9b0562b92ac4cae715da10241da857f0722112c42b88630ce24b1cac48794b1775eac1ee8ab107ba636455f872b277662ec55a48bf8e564d5cc0888bf0f3d6106420837e900320041ee89d090030f74c6c8215095a6104bd5841915622adc30f848710016366a598abab1af0f74557485f891e032c42f8428b1ab150c25285a4b1a7123cbeec0e32fb9604e0fb95713025218629a952910c21d2aa6fc4df10ee4b1c96c88c529bd63463108748b17b4b7c3a558af8cda105ac56c3050709621655b8ab5072254a4c5584deb0b72214ab5480187222002c20c215317960c60718122b02711dc226552989121024a9457c18a764e1a40fc38b103d55ce1b398c4a8e30bec1c253a58912049a1e6c3cd10fd217e09187f910bd4cfe3f88124a577123c071933e8fe714ecb6498848d9b5544605466191864eea1eec3dd28e2060cabc95732f56150c33087b70ef24ef42d281e508de129495d8305070a20dc97686cd060a060cc58969f2f82319c06586750fe51b3641d87b70b4a11bc3bc8539270e4c3c38797c10cea1b3295dc539274a282c9c3867505f61c3c36683848cc3060c5ec92bb01960bf433a981d091e20dc41d883d25da4e64a0a87f31dd61b443308c6eaae7060c1ee957928e214e43a395730f6e1de4c1898131452282c30f848705f622ee45d8384b0631edc10a90e12b3755441af557398b22f6430f84870cea0bec3689831070951c6a389427303e3204c58959aa8e351c4ab9559baaa23052ab9c1832af255ccacd9813830662c4be0981d10764e64775955130b55f06aa88bbaab371de43db93a511da23bc51998b10a765bb49738a1b03ca1d049c3871b26c955ce0c19573257555e6395981aaae731645ec8075303a507c7755471842a52ccc20853b303e4ef4640533f8d265a9c4358867101e237c0f885612a8d198630c806f267d0f764b5896d030614e42c487472b36312c3db8779315a289cb4f8c4309a614ecb76954925ce51c42378c4707ba62bc61e84a518821024abc80e3039655cc2bc874127b20d7c3309812ab3714e439597c1188614ecc658a2728e2311c24798d118821a4cabc80e32d4e1584acd58d1830614e429d98cb28e2311c513848f07ba30f4c67d7c3094a5524c66c78f2ab951c651394270f8630f4aa48489095651c2c65c72b2f560854a598c3d0b4e311c25693bb188262ee461942b275d62b63bc87b70a725eac10a98bb2eee225cb7685ab0a1a11bc3d4868d319662bcc6698ad3056321ac66cc89193e187c20486c8b19732acc568ca2b1930a3c1b258c78fca1f7ac62c83b0705630e3a083730f6158f63a083732c7963063fb8124a74b5a7c51746c38d86112a95dd81f146d10a624780cb0cea10a245fc0df0d1a4aea400d0ed274a43ca079c8bf01e6200275dc7bd0d4e12acb358ebb0b494d969b287bd0f5162fe3a087a8a7a31ef49e843dd87ba62fc1c7870f2f3962fe29c80750c3e3b5e0d48ed70e9151c60c18a27187a310403a80e3076a51c2c5ec4ad25b562ee3de93be8c9317a432458b98e7a1a92c5bc84300aa204ac5ac38f07225a3461358b38e464e1ac0ad2ed26ae6052402c805188a2ae460998b183060da4bd7c37f29771cbc29c8837107620c44429399065e52ec19181a491731de49bb87b528fe1e52402c1ed083220146228ab9303e31f43bc874106e656bc3d88c790d6a31a423a97af188a2ae4c0f8c7d100a56bc63c87410ef20dcc3d886b518d211d4357858d2d3e31c426984190e8e22e40e585792f5a105c061985706ca2e0c869923d060205248f8585784920c2417348b98e821de41b987b10d5e1ad4ad78c790b1a31140c1853903e62034404830127322e0c0d28163117108fe03f8055047e1f72bd7c2190996438aa87c09b08052016c5383670ef21d043d886b50d1a506455c81830a7231e4634840908ea5a7c63897af02c605ec40296d914621fec3ed942b119e534427f83b50e9e314c31094091706092418493212a1d5ebe1b398a7283231e43bc87410f621ad4634847508122ae462286af0d1a163429c97af11722e0c31086c90cea2f4abd7c4751306261462281ed083208645189857060a038c629861f285d22e61248c7918d211d420c83092f5e22e2a87c6190c3e0a6404d8c52917331e44c1898530ae13145e982fb21791b26364950f117213fcb0b58af8cea2f22c56c4090a725f0438a816d09fe0fd422598ab90ce21dac54c71b26d55ebe26981db2dea5ebac53cc4506da31f2c40c3691825615eb2e985703a24b34971d2e33101615eb2e853d09a607ac2bc80b530ae105ac52c61304a9628e2e085cb0e8a6022b44c2252d11104e1c68413268962860779344b13f59d4638589d8b76170c325589b8a56568a212c55d084948be18f922ea9d353a40b782492bdf0d3c1a3873d063953a60c895ef29d15abe04c96ae93b72a3c03b89daab930134ae4589987560ea498e80410bda0a72c4bc6d50f51625603a8e98b127029c74c542da85a0492c48c88526a2304ac47c6750da1623638a8c70b1170124b3e52558cea4952c44c15b063917262dd85c90d15) (ReplayFast.packedGroup 6 0x334e38a81f3060a20c426d938b19a660b29c5c36d2879334e225806d04265f0c96581f3060a20c42bf852b0a8e169c2378b8918de188442d960101c6540446584210fee048a0f9cc271466112c0368831184e334c38a852b19020db40f98c5499a7084c96587150a563204395836d317a0bfc5c24c27889601b43e1973091735f5c6104877991a61845ca485b860218849c5483180da112c3a8c7b72e611b0e2bf83910c3e309a1cfcb95194661842528c8c80db112c036870f27ae31c438a806d80da31141cf872f06d2314c29a88b8884b0da4a00439f9826112c21294df00da1b0c225825718a6618c244853530c201dc3a88cd318e1040e295857f09bd01b6225885b00da1b0c62282f917a501b622586c3188a0e7cc408877182650040c4872f084a62f41c1880d09ea20dc0e58983130a2e0c63893d125da20c404e965d02ee31a40fb8331065e0ee435a810301be08f4189806ca8031cbc29588b9986e1d2a036c06d2ffe008a43bc39f084a1b0c622844b05fe21dc38793d718e21c3cc408383107622142958c1328ae260c4c28621117231e243bc2ff31020e0c41d8885106e4bb443b8749182618840c48c7903ee037c071940118d14e2ea25875095af1cbcc5e439f889650bc1cf8b8318e205dc400439f8d86311417f942f084a1d04225854b2f1e06442c6898318e2134c75892fd28a20e7c1d983bb18d24e2c071847708121134435884107060d9c56b87b0a85f10943618c452946112a56bc2ff0d1a2b5c35486b518f250bc63454a3a946537e9618b82a947528ca5cc7793185528e34686a915ae5f6c63c542f8c42038ca17487785fe0e0ca51883b09f213d443b54a385fe0e0cc5e883b0a0613fc43bc88527a21d24310887695af11dc24788778d521ad4671442598fa112c42d8ad7188907ce244872b0afe0e4426f887310ee1094976935730224b64087879b07b2158428081f290b71c3c9eb988c884b21cc43b935710b610943cd543d8e56236427c98bca82f1d0ca5153d181c61024c0953758c420c0ca0b53658e565f944429350a5cf1e3caa74ce7a6720712669c8cb1d624b64b6a4ccd8a8205dcc0193390d9130dec2088ce8d871b0c5184c318be60ea2613c53529bd1b260c8835303891b0e36186c8973f08440bb94348ee7152c10881772cba5f4440246c388961d1c5cf82110d8650d40bb816301321064613852b0afe1c5427192c7118a1d2430c87731706580463c47738ef21dca613c44b173e1d1c10886c319a650d2361cc4508962e7c04c854b042210649658c27199a058c0ba8bb518e214ac2bf87152ce6138c39384ff0e5e21cc43d92c7186250ac42088c50e921024c409377186e11d4361837c999b112c6228b9f04224b2c6138747117e31c4c408ccd0e5e5f94467884117a65f1463c4ccd84224b2c6094c278a9608440bb965d2fa2260c402ceb1071220125cfcc2708962e7c0bb8ccd02c6339c2bf871509c64b1c46298630e914b3e179837c99cf112c5cf8cd382ee31c2613c41908962e7c0bb8175075633340b1821119a631c4b39872f184e1ed4c5a90f099a74b0c2254b9f8896084420c87470aa2334c67388bb18e21c545cf986118a52e7e5cf982b2b5e2eca676c487311d339e6389377184e1cbc9ff8c52984f309cc158c3699a73ac4c018389001a334a3b9c4c10f6a0ffc27987730d061e52669c7790a824dd4be692e70e3660625dac3b909525faa364cc450d9228c256bc36d0e56606c1bf84f92c1220ea400c191013a0d4c96746c98896106440086c918fa1cac1b68bb515ae1d1c3e380990a9608440f697d1286a612cafb81c113060de40c5906b130a0c5ca5c923103d60c7c9669165051201341e04bb58e8e22fc56bc163313d22fe10894350c8a2322364cc530896084420c88010d921cac9ff8c7091770d4caea46c98832339c669871507224ffcbec86c9187233b41a9830f31324352400c21103da3ac42a081770712629c400965d2fa2260c402d2cd2e1d20062a093750e3605dc75897cd306a5f3c98e819125d61492364c3c70afe0e445da86252a0114961bc923120d60c7c8b2444b900a112c29298d707ba1b243db88bb117e200455885431df6169423787b70e8e2aec55a830501c65544553835f06d247cc80382cf248522fe3db98d5156122ee1ee98d70a4a1b2445d8ebb0a6a2adc2bf8715310922ee55d982b156d1b2645d86c915ae509c55f872b06da22fc18298d307062b9441d88852fc922fe3958ae7117e2bb256bcadb15a22b4c395836d117f038cbf29811118522ee364880111762afc55b872b06da22fc46197e491772b6c5698ad70e560db4bf2830525bd2006a138ab08d932afcbfb8ab68a4b2004364852531ae0f7455893d10f6e5524237874715762ad44838909060a038caa897c706be608c167900690c314ecaae480187ba635c36485251562509c400872b06da2aecc698ab490030f7455f46c987ba149429d98cf1561149629d98d7021a0f7420c83c70a4a200426486c90f6e1692400c3dd31ae14941e387c310021de4b7488bb0e1e1c6c55a8907121221843939364900314941e38abf0e560db440088bb0e1e218455a48bb8f8614ecbce93870f2a05ecb0548018eea54e455a88df10ce54a2292c4890a6a149436487790f6e2004182861f117520062928aba8d93))) (q (ReplayFast.packedGroup 6 0x304452d8c66b13f1de4a04930b2d965c1c38d8c0d12e6528ac4cc7791312261c6308c7331624e14a048c1530fb1c6ca5158618a6222349cc943f112a2104c3098b102c661f4c42d47102da2f42c3ec77928124c2c969871b071251c45dd8947294561860b187791312261cc58816d182a31ccc6194092da362a498552d18ef21ed4870835f06ca1d0418792d106761eaa56acad518a5550606f985695ab2ac4b688ad525766184aa08c58b0c3060c40492ed273220dc44481a9306e166c037846f189a03640aa82f1070955060c18c5530c25ae4c1b859b0aae313423797d903e2102c06f9540b0c32254420947117955b4656a96d118a64a74446939929522ac2b68cad518a6314455892bb30c211bc2cd888d112a4e64420943f02c625c44b78c590f6a5b441bf5861a5763164c3087b50ef21a1c9e280d9282215d4222949d2902139ac30cc4d18b21ed43bc945921ee11cc627585b8f6a1de4a0856038306580a56ac5310a722b52452c0fd114961061da847107b160d696c944cb05b0644c1a46e58dca43fac12c86b101e07c2c11c293051e0552c0cc06d193120be29c872f105d543e28e850d0c8a543ac09c22d2109603639793b8afef1d1c32890fb2fc7187c3128b94afb35f64248847918d55f66627847f18a958de04b97d890f34dec43c859509be11bcb1b57dd8cc60302bedc30d02a95f661878154afaf5b140a557cf8ce25e0c15a82bb23555f1e2ba92cd074a10faa80c96b12da30fc5bc9501188d54a602e8022915322a4a9457c5ad1654e2b6ac0ef02955776aee843eabe710e4af956c186d20624406567389724b6ab38c249301958262dc8022aa0312eca80560383e206a406f986aabcf0e8c27855d598225b2c60595898922535aab5c1632cd9557625b85a6aa9f22a4c129529b042280aa80c0d9061e5274b6081549daf01e43128ed6a9bf037c0fa541fa83e0e1299cc311304242fa027c3a52672013a42dc39110b653221d0c3a126725b24027d6db009d532623895e6a9474dacc6154a184921d041b9834ea57714c41b6872b0306605c6e1888925764aaaa2bc6250e91512e1cc8eb0a85f15d4a50541dae1e15040bb8eb103a2073c1d2802327ce580aa00c5110af1021e1cc853d103e021c1fe52dfa5be1d229e8c3992d9654b49715375893e169a9b2c28704654b8eb2e92e32d054a86c2388c3119a4bb49bd92a12577155c2cb52998a6259ba669c83b110a1d22667c7150e911f6636787d908a1331e1478650987730349618b7c985763441808c27a83a233a5d1cba3090612545684ba393aa11ec4ec4a6189f255aa22dc45b0a45296e35a98c2943b140cb0b48c5891a20c245cc6b5099121de27c985a9063038cb5346c38e2a437a25fc2ff0705112e1ae93ee83e71cbcbf2406d889601b42a397312f9a111c0f98c42888f07cc225806d0a8e084c2d3846f2e62309c9d084472f9a12fc2568c7318ee21dc62844bf889601b42a382132e6207cc22397cd2742309c3614447889601b42a397312f9a112c03682132f863ab42a385a703e6111c9d08c2708de59c425f8831031231dc63392bb145d20c661a8c2f14420db4bee44bf99d230cc0c49578888f112c0368213274210642a38191088e60d461381f3097e5f54361cc7318a2187c36144bf889601b410993a10832151c0c88447306a309c0f985a708de31cc41884ad097e31dc43bd61d18cd12fe25f8cc7173a333c2048301299120c625f86c3945e0c14c138c76897f187cc3e44478896064461381f300da151c10985a708de3ab4be192cb2fc6111c25f8a0114b6109453044bf984e01b422582132f86151c2d381912fc607cc223836d0e5631ccc698c66888f112c0368213274207cc63b439f876a4f421b7c36f181107ce0f9839f184e111c43b88b8888f112c03682132f863ab44188c2703e60e7c61184470d86311c60484bf18811b0e9b28a1c897f0dbcc694447906207cc625439f83e6112c0368547097e632c25f872b089606440f9806d0a8e084c2d3973108321f0c36184c9088e59d40b181c306a60e7c43bd82b18790e7e38a839e8d8701b422582132e62151c2d381f3097e1f0c23797c32596311c6208a270d2614ac5bc871526e912fe0f98831089601b42a382130b4e1c543618a47097e5f542618c91305621da361c715106207cc2bf852b089601b42a382130b4e11bc5d18cb90d863244be192cb194e2e642049601118a21642148bc8974712f42558c91194e0e44a94885bb156040a212c40906021884a6441f38e2a07cc418852b089601b42a382130b4e11bc42d85a917461b0c212872b06da1d2c46192ed26ae1e6c2b09299181510962128c2a974714ac61d940090b707cc295806d0896084cbe1885b17461cac1b6874b11864bb49ab879f0f361a4c2b09299181d2e8e0f98831084a306242dc44b00da084cacb81f3084a30520f9c715089601b441885470426169c0f984c3097e5f54256852b08de334c361885b0e560db43a588c326ae1e7c3498c4e90b71b0c2958ba310b619d45f34cd38a56334c39594018e962314963810307223152669ccd530c22ee20f9c71519a607cc225806d0a8e084c2d3846f0d8628a466981f3089601b4418852b0a8e084c2d3846f25965f0ca00872b06da1d2c46193570f3e1a4c51654018a56281c42d86751431) (q (ReplayFast.packedGroup 6 0xba44c8899501ea035ca3792cd17b25dd49828ddb09b215e233ec7470f6a4384ad7835e888f06441bc430789d6540c9c34301888e0c04183823f0cfa2e0cb96806d16f919f633e9719111a22145c294dd0e1e4f5c38a8b808cfb12445c244478602111c3668b82888f111c18086830cfa2e22341d64316e119f63a39880888f0c0411f867d088e1b341e3880930c61a0c5d4d3152e311a0e2238479090a1a0c548d50f06fd1a0e5d886831755202629a8b8317722e22341c40b278919f61838301047e1d1c2c687790f6a1d04a2c87a90d4219f434190fa900f0ed4b8c8889285656f2341c191088e1b3429a90e10d0643dc25d837f107e4dec2cd806d17511a0e6c683d5079e3a6487881bd2f52148a33ec3c70d05111e1b3836d28322e22180c23f078e1d1c33e8651088e0c1c11f86250e8e43ec3e385912e5a01b463298270602318233ec809088e08fc0f6837930521ae431290eb21ca1b6437186ef0de243a487390e30cfa3b5c85c467d8cae189429a8bb9100e0bcc23c84850d32623433e48098d9a111c11f8625060e20245488ed7304e31f276bc6cd05e62f4a548c6250a6a2a44403c80731c60e0a667d60d107d2a460c883c705e62a4250ec37f25fe287441d4bb98e56236c3a785552c1d2a46c6b8bd9290a2f4246dc72b11b5202618381910d9a111c11f8625078e629c1b698d718ee4a74404888c8d2b012498346838f6a1de43414447847e18941e387470d2a194486c835d06e608fc31283c70e8e1a543288307152243641ae874103224e843bc8e9f0f621a345dc8447130a4cf462f8715283a31c25dcc49131a65c62548c23f0c4a0f1c3a3865121b20d743a0830727421de454896df06ce58a2548c987131231e41e397d92da65c64a0e888d18e620264428cce8d2b1de43da90fb0d074cbc32786830bd61e52183c30710122a12183c8090d2a1b34183823f17121cacc0b88c327762e12404c23f078e1d1c34a86cd0ca218941b290d8879b060c29a85870e56605c1b692ab11861feca3985590e9e3bac1e688088d2b0c1c11f83c70e8e1a543e3865121f6187c3128bb917664aec54846958e8e1a541b2830d31751a56183823f0e8e0d9434a872db03e2e2234ad0e103061ae429a862527ee51e476b90d90e5a1bc436c86e3216e437486d82f30cae177434a8679311b221c45743078e8e0d9411f90e10f6a0c1ab6fc37321c9577e25195deada71314b9290f2860f0f1c3a3865106ca436430f8625170908fe183823f1d5a5cb42c8806d18995abe04c86452dbe152c04c8817061e5abcb6980b3103d62063da93caadab0264a5a83a12daa008a125c0990495543e298950eb00b06241b481f6af8b4d7494e56d5b00a5b521d0c54b02f20e82a87c837107e50f69ab937b2f893a7e114822506a1092e0c7824a95af1884367444b89824ddc290950f089522fe16998c2860f08fc74f88bf060e629c03680991306317c63e877327d26234178943c860f22fc0368747047e3a7c04c898318be1dcc9f48c7105e214ac38a8307267a4b2c609988115ad4cf663c8c2b170522fe11f8e9f31be1d1c0f688bf0f8e4cf4c6dc37921d660a61b69828a67b22fc3a398db0a62612c9658163267a31dc5c08c7306021884c1348bf8e8e22fc18681e92d5d638e41f85572c19637e11f874731b61de418393cf31be4b2c6088c15253a225442098e1a8e22eeac6fc5310e8e50d40b1933d31bb14c45c08a5b18e6304423f98c30b361a34c69d8d3111d636e3a38b9f0ee64b2c9e78960a2031de406c87b5278a1a1c25d94110aea11142fb95e129391bf618687b50d521a1c25d86fc9d3f08fc74f9100b1af15040bb971130ab52742ba93c4a203314c4b8896f18b21cacb2193f9181631440c8941d0a825c4274fc23f0e8e1de41838c5318aa14c49e78c0b31ae630c31083010d1a1ad4bec859b10573a7c3674307833e043435c830d2b5e50643da86a926ee438486391010aa20d740d982571d3201fc3ee87e1053e20acb9e830721460b541389855216563661b68c58b1af302c9618b7ab1a75054c5546cd8f86130c2d5423f847e3ab4558823f1d5a1b3429c859100da313406c84b9101a0bc40a8815501be01bc95858cf86be4382c5ad3bd0a1a603a366c36906da1b3462c58438c8a1f1a968c28f080520360c1880d0706072c41d949d2732610a56ac25f2e7908fe11f8ad525a22ae2c4fc3010c424b7a968d2d1303e31f2968c06d18be1d1cc6583650a72060c968989f21a60dccc5a83832976304ac65c09b06124fa2c4fc36918be31e4c65989f283e50fac4fcc5f096a058c0b6989f18e1632e178830127d2026c5c158b5b04231e2c30d683261508fe56a9861021a1d1c9e78aa7316a386cc6587c721c243ac1b2833b04ae026c851823f1d31632e18697bd06ca62ee54290b705e62a62c5ac74725a22aec3bc853131861ad455a847f0b36225442098b1a8e22a6240bc30f102d62ae31083010d9d5efe1dc97beafdb066cbf6586195aa4aec3a3986131623064c5587c7190243841b28309218e0bec5ec58ab861a5ef41b28b89216e0bcc5ec58998092619ac30c74725a214c4c30859b08de5ae42ab929d306e1d1cc4c847f31621de40c18a5b313e058ca1f87fb27324bb441d81f101be51c4c558c0d257a303ac55c779318662a635a8bce94b7) (ReplayFast.packedGroup 6 0x36404890d7187a5fec30f880902c659b4446419b81222abc048819b07ba30fa0cdc09117561d1c35c87c71b2214e461f848b170a43dc4469399254e066ca1f8c3d02c65622042ced7012219f45578091010a1b3462340858122311404893f728b2310c62380d9061e12ec9e281550ace15cc042896b170119f61ef8ed7012219f462394cd01221d1c5be92a701360c3c260815501ae1914a049321053a5ef41af4b7d81222df4953cc3f2d3e310a5bec0911756060c298830f187e30f42be8b85090a2224445888d25264bb442c939900de2df4257942b18963104b21981529925e9c604836729d52df6a1f816302aa43dcb0180c70f1e157cad484f08cfb024495343df9dae19f41ef8b7d285e53360488aaea85f0f7cc65942ea9130e64a4483ff051e4382a17c0910ef20f7c2c68c4521af14e40c180d921ae11bc2cd8889111a4bb49cc943f0352058c037949d0396542c0f850d7a8b20364048942f1912187c24890f33046435aa2cc57b02da1c54c26542f8a72024406c94590b3643dc446879127321104a17943ea8b3124423f8999132e321c5c0840b01ed0f7e04883df0b22438e0368c3e8b93554460e43df81222abc0488bab28b20f7c298809121c605b4a6643df8b1a066ca79429584920a520cdc53108de166c4469399110a5024b2e853d03061ae40488747261e50fc0b1930b25a62f24990870f0e360e241ef874b0e4e4bf4a81819b1336172433a878f21fd540e0b1835f183a0c64870867530ca5ca20cdc19b30d953ce298809129e6122c61f54f38a7a166c87b888d2732555ca1f545981222eaca2c8091287a54cc62154cd8122310aa2cc091175614c4a1e859b111a4e64a1e8531287e058ca6b8c3ca87b12442458c84a7ef5e844d64b8189a60364be3949d170215e29c9c7792b5e630c64686b526a311e4651467d812219f4623533d989630f4621872b02da5a4298ac2f7311d4a9e2c886cd303143c656696431551438ea1f9399111a2e1494e8c94a1bb02446588b93175612ec34380d9278a11149828bc9046e08b47a39153056a446a76bc0910e8e0d945e48d751ae643843c3878f0f22437c86d8ed7203e07a40ef8f2d0af20ad498290a89daf0c8c19290c9210a334e98382351773002c2db831c975701b464b4ba9a99a21fa406c4ad29e519266c8857886034cbc11fc649254e1e52048cbab00da2ea4180880d012208fc3a381ed1772334cb9687c7314e4384875835306f1334e6328c5f0e56151c9dd97d5110a4d446064bb980da31e4b968c6097572ea4180880d01221d1c0f685910f8e43841a998da97532034048823f27422ea463c861f00da260c4c28c5f283a31c45e9871519a651c25d4c80d060208fc29a8ba927722024397888d110a537438793d70e2a4b0c6084ba9901a0c0404893cf258630525c2d83700d920364068091047e2e1455d861f157e2ec4c134b85860208fcc0f8c810c3e2e140368c7d18ca12e496d8c7717b205b4a38966d10752e16640861f0a6a1d1c2c888090f8e223487090fb110a59b41448749064a4252406c09106020c245d4806d170a2ea43a3880d06be438485b87b7175520365d4806d0ef20c0411f8535078e1d1c3a08bb9218e42dc3db8c5f18f20364406861f1e520d9c85f87b10512181c5e990810c92386e15e90c098731c5443a4bb9aaa22eae63c82fb17a52ea611f85350e8e2ea45dc835f157642dc5d593b90a0659825dcc77917620f1cc61868d0d6a2aecbec861f10565c625d8cabb05f62a625d4c23f0a6a1d1c0c18ba906be42dcb308bab86d2305417d8bba97531de4c61868d0d6a060c29a83c72fb25c64446889527322104a1f8eeb02c601bc5d4958931092ea61e397d92e322224a158c6b076a201c2288c6101be03640a54b8595722acc5bec7b72d392026248859a8aa3230ca1e88cc89cf17ec1d740918602024404b86cd047e14d40f684e71012629c036855118720de47478c7d16fa0f5487184bb18bd2df6c48874e9013139c36686fd0c7701b462f44e78602024411f81ed09ce18ec1bc9829012e3a3c40483d51751202629a88088c770244180855191760d4c04b830f02ea092414d82950c764c82273c301012e08fc1e387470ef21ed474c93770e4e15445be90f10096139cb05879496fb14d41e883d32e32585c4464091812219f43a381ed30520de407ac35f21a5024633e86cd012231f4c0f8ab8812308fc07a86190cfa0c0429a809115222df25c0c40f2d052df655f8b7183065982048c30f06ce0db470d81830492024423784bb095e5c646328c6f1112201c1da92ed28561a34c298e808123060c1b68535078e02440378eeb273222342cd983708f22dc2048c30f01220a640aa951d2cfa036463786fb18ca11e4346880681eb19f4180830f0d9a03d4c53806d18be12ec06c815102aa037c03792b1157103d633e8301047e14d41e380f521c2436437790d708f212144048b7186da26444ca8c6f2726319207ac67d06020c3c11f853501ea43ec85f880906da1e445ec90f9055e0ae415d90ad211a3cd450ec0b70dcb0114c0540f58cfa0c04187823f0a6a0a4c13e828901ea431c84a880906da54746378bd908f20ae437290f681eb0c04318863b0cfa0c3c11f85350dde1b64371815302aa03d4404c37f31c62872341c835103503d6059836706da))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3e205849d2c093ab6b4782e8984701d40924b9f80ea33525c0c68708161284a9849a790164bb443388892dce11324d0c16d29f11cfe4b6896b01c612043bc858d0b0e4da460485130e4e1cec39f947f03121e540ed81e70af2268461f857d0b2a2224976943903ed26864b6896b081a174439185f7188611142689635096622249ed8c3c92cb038cadf493f87325b2c0f1843e90f3102c25096328c6b15f4338867f0c6a102423985951116223442c93990846561ca1f4635933e26842e8444b9912092e0c19336810b021431a80910496112c0478083012e21e4b96893f03662e4c31283c70e8e43745e493070d7208b43289150927f5cb44d389a927d921e687980850c6a020c047844b049602444b28879127e025c0b18b812fc60f1c3a386510366020c04795df17924b2c75690d7268a103caee81471d8e2e4417b91f4927f0f1c25d86872786594c222840f075e16ec9a2487992ca43cc0428635012e020c047844b0496024443c97e3078e1d1c32895df293a2f2498392cb127e4b344d29101128124fe767893e90f32e7c9e1463581220214125972d188a21e40b190f30c6a308c225824b010a024406c817502de4b447568ec71346205a43cc63521e6095c225824b01220364a4e85752606310c29a857b0e2a21e446694dca607092c20c80912a014b462488c46a1e7092c04280911d620e244b5941ca1af3b1c65546359846112c1e3824b010a02443a386512fc618d41ae81bf21ae05d45e493072bbe4b2c879822d22a14b2e2489350a1af1d1c99e4635810a435c048844b184618d423790f31886440638a96352606515a879cb9517221c54b1a888d110a5372767c7470b7617344d187250e2a08b48bc4ead9d8e269231ac0850122112c61197e3078e1d1c328824b2e5a18d487984912725308e12584bb12ca5f6a0e4c1910a820e8c291873d0391259606c824a902f0c24beb43d78a6a32ac64f861f076a0f5c1c78ecf0d1a1a4ca5c8cae88970214125972d01223114611824b089612d404294cf0132259440b80910e8e4fa406c814d1d5a058c0ba98cb01321d1c1ae8b8127de03bca5b4ead8a960264afb943728664b42611c44b010a092cb9680911d5a269c6114ead810a112c04c854b032207040b192cb0496259440b80911702308e04c854b0322070425a94cf01b20534bf698a09703268c49f8b8113552eae23f8c8692cb2594042824b01320c349f44b9f8aea07aa4b2c091010a092cb968c8b102e32242bd85312202324439587152b46058cc2a4817810a092ca258085049602444cc89972839092e0428091102e092c29a8965192e151c9d086cd0b4e327464c846f095a1cac64983b50d2660bcab0424b902e02441258ead00da32124b2c81700d923261df8522902f024461f85910496024440b88bbb09e310a449c6250e9d205e0488c3f102e02142c8824b0a620244242857d0b2a223444288bb1846224a45dc5310afa164412584850b2a02140488817111a14c43a388d502ee14849bb9589188d224e9e993d6902f02142a0859104960f1cc16424b8122092c5d544f38d26569ca68424b849602442258c3f0afa1d1c0428893117613cc0488c23188e122c2988595111a2214a4444f3813213044b2830f2d1a205c322963711920ec427986fb0bf60b8c14c49658a960d74a1b81c70a3e5fac02583fc9177224c042854b013214c404881910382058c45d8c9d192a1cacb3d48bb9126021404c854b032207040b1809102ea2ed445d872b2cea310a45dccaf194e11cc7634893810a0244449899b0ee5224e0488893010a22ec2be8531188e122c2ca888d110a1dcc9eb8965170b1c3cc2348bb810a0e8404c94b511760c3cb5748bb810a1d1c5cf4893810a1d1c9658b9e8897024461e424b81222eac04280910e8e092c04b8099190a15f4225835d21c21ed49fb93ca88970244042824b013232142be8097132e020c04795af100a4f2a125c0850122224c642844b170a22ec60e872f04964fe464a424b9336267412583092da92e16048844b193202142a5899b0e8e2e34a1b816317021dcc64a4b818a6215ec38a93eb31a1112e042874717024b2c2254893810a02445c29315117650bc4498091188e122ca1e81631d8e310aa1ec5310afa122c2ca888d110a021404887472fce50f4397809129135f94621543d911a221444592c7183e1c5408196dd0e91224e60d8c8d19121cbc38a8892a85f02440428b85262a22ec9fb808502ee02142a08091270e1c3c62388930e5e25943b953f798363234397983b112522ee96597d5117632342a08163287a3b1c644533d86ba05dc0df5315970a15f4048933d262a4f2a56bccab15ae2e4298ac091188e14c42be848b0b2a223ca0a8747010a152ca1b81631d8e02445c88621262a2f229e5c53117163234644943d0e2a165498198d0a67b021486bc7470a8205dca1b4ed7891661425c2c08501221d1cad7844b18792e063da87472b5e4f2a5bec50d2b8919f620c93d32e2d066e3bc87b52dd2066a31ac3c70e8e1f1cbfb409b896a026c9c283990e360ffc31a95630c7d0f7e26e842283375ec43d540859dae02441ef808503362abc0488587030614e433e97ab09724b6c99e467d812219f4622809128b2310a33ec7470d721f1c0488c4501b2364433e84b5013652249f4467d8a72) (ReplayFast.packedGroup 6 0x26e0dc836d0e5614c40f6859104320fc42cb85550f36237444292bb01350fc639592bb0a622234442809b27722aea04dcabb15622424542890701350f2664093d318b1078e0f68591043206e439f81e3253a0f249e286870ada159c2058c7701b212ec22285310b2e15542ab929d2f424aec395836d122a2b9495595392ed205fc4708ad3264a0e6c0fa80df061a597c1f883f307c61becc5c8522879314c40f1859b03da164410c84bb01b206e49e28687081611141cc83c90c622bac23c8ada8c6314c42cb85570b36060c97f863131b10f2629885970aaa1cac1b6934a83c707b42c88219097603640dc888b258e078c3438445071e0f2455f83d7a8b231da1e4c53125762adc38a84de83c7225442081ed0b22086425d80d903724f14343840b088a0e641e483d7157e078c318c47918dd078e44a8841111a4e64444942b25da060c775838500de078c63743d7912a21040eb43c9b1b20dfa0f1c3b52b763a020ebc36d06fd07269668578837314c40dc859b253a075c0f1821103921a1c1e4944b07ad072623784450882102c31881c9073228e4271c481190d07260e48a3e83c706e4298859103da08640f184e30a62166c94e8cab101211fc64493a3193d138e2718809188d138e0f185310372166c61e93eb188211fc62341e383da164410c85310372166c94e81e5278a102c6208479187a5b2c62141d78a6206e42cd929d01b2078c0ec81d707925b2c1ebca3f092e32aa1e4c8931472125c64641d781b211bcb2981d7092618c44788a3f0b16102c351868509a655ba0ebc0d9155a322451f848127ee327a0e4c481193d06e639f85311112222c446888f28564b1ca36941503ae084427181b90ef2079c0ed95af112607241e498c30d6a1c541eb43c991260f1c298859107922e041c784df2bf632aa1e4c791079107260f28b8525865f8a0dcc4e3078e075c108888d110a222c96388890e7e14c43a385910392310c38a84df071e079c0ed81b90f8e224c1e48b818886111420584cc87931e2c3c98e4b250239349f141b99792310c38a945716f20e3ca1585310d0e4ad422184450ada159c2038573260a06e4a0886ef0dea47541e48c1e83730d4c1e381910e8e1e3c5c08c2f26021c1c00987250b660f1429181b90e920f4c76d4b818e4e1d2a380d12b23020ad47ab4631892611e451e41c992d6138c0eb8211111a221439f84d327ae15047588177074a1c3c1c4838f28ae2de461481e7259a1e24c6687931792072431888932bf6311a318c6c903222e0418586311a7a391c15d8dfe8c6315e4291842d2f5218c438041c98712134c28c851d0af210340e44c338dd2625a617c19106a6364a614c0890d91224e24984911485138e39f81d711262234442888b258e14c461e8c430af61c5427184df071e079c0b188010cfa1a1ca11467d8cfa311a612c687096610f260fca271882038c240844c9127307c758467dac022de20ebcc1b0cfa07b42c8821903ae1bf461041d7983619f444693990ef21cfc3a0858d110a14c42698aad02c6075c2bc838d081e224c9c292e30e1e55b448548938a6250fc560467d9896306c33e889318432abc9e98c46912707b42c882190e7e19f49e28407081e103420588890e562234442942b0a622abc6208893302a5cac1548b7906ce550233ec72b111a306c9cc88850cf9307e1cc8c3c970b51b444285412bfd2aa607e84a3143f102c234473f943e4f3c554821118361cfc2988a1f155208445c2859b08fe2024b2184d3155a075c60f93eb251e2b1260fcc91190e16343bc93fa970b22344429399301a2e1460dcc4328b22aba5c2c72f0cfb14c45568163287e19f2556d6cb18792aa639f853115524a742cd8809092e11fc51c8a3f27d628f2554c1ed0b22086450f8531111a22145c28c4314431c54c23473f8e7e311a50fc1e5143e084439f8aa90a6230545108aad111a2a9ca2c95d4944314c4b658a211012302a510c4db14422232554cc211552516460f96cb27a6306a556c531253a166c4048aad08de11fc61292bb185e5efc61a4a2383065b62510c5312ba9287e60481ed0b22086439f85311852288c5049471107e4dec94e88091442512c50f4c2998121cfc0f28bc30a6230a424b93950b3530a65e18531070a20fc9bd929d0b3630cc24996cb1851137e2bd84dea803102ca00846c97870c1417c8bc28e7f1cfc9e7873f0d0e533406c84bb278a111420693d91832616c2fb8c192e0a4ddaa66d4cd03da164410c86870a621d1c0f394d71832616c9bb870f0e4e1cec39285f7088a11bc986859aa9af134c75883a3183216343bc937703b615e42069704a99b1cfc9ecc36d152121e624098308e7f1a1c60496430e7e036425d93c52f4211142068c4b30b64ddc2fb896b27b11cfe5138c092c86312c9bb851d10f21ed4298873f18812e165c293d6a9130be417f8b6ca87b19141fd543988165902a17c58b27f5502eb728c58a7ef102cbf053eda8b231ca9f5c40b093a24fa9f4c49300ea536a9edc0e32b6d2a16a058a84809f036c0274349ad964e140b18348a7a714c430f880909222234ab594d6a797605460c53c382c6078cb099510a1bb437499e53938c520e4c9a8c84711414cf624095b4a62b038c879530385fa623a968c163261628a2880c2fd300d43ceada90dd8a02114286bc2fd0da1)) (q (ReplayFast.packedGroup 6 0xd9c606857d2e1903c6073809b01e2084407b8531061e15f42cb888f282a223444281030ef24b0cc6195af0d1a1ad46238ed707921c5433e43c9947e2e441818ad6861f040c64a929d0e2a223444292c32b5e2e34c688c46820706443bc93d70a821c8c38d978f0e820dcc74f94a281ef026c2988c3f0afa165c446888501ee310c5108c0881ef026c0788531187e15f42cb888d110a4f5c3879847181103c660d80e70ef2026c07b94090a7a040c078890d12160dccc6693de81e3039c04d877901ee040ca0480f1306e22349cc84e502c64c2c969871b071225aca5140f181ce026c07b81030e8214f4b2e84d303da164410c8531133a266c187859b08de56bc623847f01e2324a187c99b133a50243bc888d273213940b196d13185040e5578531187e15f42cb888d0a7a060c9878c0881ef2abc073809b01ee56bc62393d3187903de3a3835f187e15f461e8485155e14c42cb888d110a161c0c193d32526311c3da93771c421c9c5d440e78136040c2a880e704220c3c63283c90a6215f42cb888d110a222c963888928564bb42a58a3718ee4f3c24693f90e2a137c60c850309fe1d241c780f72aea18649b68c6e879314c42be8597111a2214444942b25da152c26993d70e1e4a843a58a6118321c9c27f8191146e5144246957518dd0c3e632830f18b2613c63b430f8a6231942be8597111a22149eb870f25421d2460c8ccd18b218945c441efa6ba166a073c5510206026c29885910b0e07b410c863918ca15f42cb88891116223444a8abf25da50ac42c8885273221040c18a231dd6058c03780291326263ca2c816518ee0dfc187930b0a7a4b4c387838f0e961d2427f84fb0e521864a4c8c6f08e61024a688e8101ca039c21181ef0fa6195c3bb8562861f14c42be859711122afca2c8c77285631641e487ff0e5a0c3c1b382490c620bb434686ab299231ba318c0df01fa5e9c6374551a7b2040a0dcc5310aa1040e04d85310372084431a854b0d4630fc2be85970c622224445888d25da50ac963888518861c541fa810302c60e3c4008b790e92188430c874b14c2311c27f872b26da1a12351c6350a9614c426993d70e1e30fc2be85970c622224446819125da50ac442874b14c21c9c27f872b28a21a165238ca7091a55d231ac635187e22ec61e46358a624f5c3878c3f0afa165c318888d199a22145bc87490c4a30f20dcc09b0a6216440f68219037230fc2be85971112222c446942b10b222149cc8aaf03064a9c27286350a7a058c0d48c4709d64e1c037848b071e1c3cb37874909fe1864a4c94ed188118d626085310afa165c4b6896b111a4e644428183254e1394a04853d02c606a49c3806f0e1e1c6c3a486192932100c1dd8635061a61720dcc1ed0b22086404d8c3d187e12142be81b90a62312c5578c1b0e56060cc1b8c2128f2223494c929316f222149cc870f00de0c3c124874f09ca18640b1983f053118e6c148531279e18e42be859711124f2c5534639985a4aec55546319896590c60443f18c720fc20dcc1b921e260dc4448c4b06de6052317c04530d11396298943e87e318bc2e843a386d20e0a0dccc9d2c86307204dc1e509ca1cfc0dc809b04221bf43bc832b0a620e8c1f8888d112a4e644208631070a51645d843a386e61d043bc87ab0f22443c3c781db31861ad437e858d0a62134cb6598cd09e215e4b7a97d90a1e0e8c1d2840f0b363a7c9b588950e1a210418a838500465b14178825105cd18c655b8c73310a288a272c73f0372026c0f685910432139494e85310b361de419595af2586630c35a97d928966372272c09b0e7e1de4c6186b50d1a1d041b987ab03da164410c92c32b5e06e419588951082223444287790f1e4f5cc6e871514c20e14454889510822224a1592ed303a4cf45e743f1a53a166c639847f14b50d2626a963e83c71a9ca1c40f79902125c38a8ec729ba63440b181e281370d2404d8211146e06e407b834918ee4a7444a8841303a2f621ebc2f902450d269ec81b883c731644008b8881ef026c10881b90a62512c0f180f718b20d242cd8809092629a21a4d44b27ae1c3c07b8c591d620e3c446889506922104534981d18090efe24b859a86931244afd41e3813608440dc853101ee078c2cd8349092628da1a4c0f7289631620f1c73f0372026c10880f70d0e3ac41c7838927ae17dc387944b02ee134c444888d25da50ac62c81e318de162c20584a10d4611040ec89912add078ea3688850a8214c423c83b5170a0f64312806f0d92281c530957481ef4f5c38785310e560db407b872b0a624c3207bc5970aaa523c3cd409b837216440f6821903c6026c07b8abf0a620d241df929d10122bb21dfc36d0e5622249ab879f0d1a2aec3498aa915690d261b6872b0a620d242cb929d0b36155c2aa8aed15a611fc3cd8ae511c2102ca9a932529bd0d261b6872b11124d5cc08879f01be2ac455d92bd09c903de0dc809b25760f5a04dc1e301362afc0f1809b01ee4f4c64040f78e7e07b42c882190e8e078c0c1809b0a6203dc2cd846f18b24fac49f9707069232042b3872708fe27049e840f7911a4e64a058a228137134c0f68591043206e429892bb0e560db41f885970b36155c2aa846f0f36238499281f501be026c4048479123a246c573858b2706102c07b83a3074a119c96683bf2add) (q (ReplayFast.packedGroup 6 0x21ae15485c506391c6601385d508421c4e1e983928d631a3442d46ad860a4e54b3144a1830e5eba1f9c36d0e25078e0f18a2110624a7461e944b18850e963bc87b30d6a573a171c1910e72224a0f1ca21074a1534447941503e225b44b582e303c6311c24b87350ef21eccae78bc90d1a1ab435882fd264e1b2a0f1c7350816078c45987b92bca037c61e849310d50b8e5108c4b12d625b41d2854d111e505444a87f9111207c4205858b0b22554c60481910e720d5c2508c47092e0b8c1f9945d0eda1c6438e8717069a4bac98084d90c1655ba171d2bd1d9e0b8c172834e87e725ec6218c470a9a102c3c7876f0c32125c5e490d70ce24f0c0f381c507e6110a38ccc3d188e0434129824916f2193403b83030d1217b409380c7170112861ab87390a9a102c25086ab2fc211a461e80df092621ac3218c2f061658b4118876e874b026c62441f183e228841d28481134e512c94e8c6683e3225442083a5138207c49bc83a5090228844d3944b18ce15ec29389c103e231043478c6f29c2303c39c871891270d5cbf9487986e6501a1d2c8bb144207c41d2963512f6319a1d2c8931176288462081f1074a1cd444a884110f124569b3985a91771f4c449c1f1271e0e9651083a5112658d4633944b1062313a449c8951082222451083a50d1e07c46208c6f2aa6303c39c88798e3231ac18283808e331efcaf284bf16fd1c4e9ab92ed11251a3e620836d18dd0e9651081f112f60e94b1a868e8d2312cc32086870ded1a3e63b88bb18850e9644480e706ce22543fc8bb101c607c4510854d021a106448a81910e720d5c1d2834f0a4e092438c83c7127e306c1b6973f131e264c64082ff0d221a3c43c8125004e01bc0e281632a22545c2f187131101306e6258693188d24fe3df93588e33222451080e70e3207c448a83570e720d9c0c8834f049224fa1d2c3a518ee0db46214bb1a8564bb498a493f9112039c07188950ff221acb9f891b85fe58e2435c8950ff221ac5bc4719b1b230f21d2c3570e720d9c0c8834f0696153475893d7289605dc1d28719063a0714009824901452456c14836f189523162cc859b0aa624fa3d7c0e325da50ac07383670f5e1a34879486b80ee049417a8bc883e32ec4510809b189231b424080e303e2039c444963518ea512c62b889b118a155c0fa41f18ef2038c2408369182e1d04c61868d12362454435942b0aae203c44481f109f2166a5d8c09b19063124636836d09021f4e07388890fa52eae3db936e975360a4ba54b8d841e5d52230c57508c12e16293968689c314a42704aed82525fa2573c54b2fa12b96a07940c95af0d249d341a78a6e069a556c4752c392aaeaf595f0955314e4ab64a8583265b3a52dc4970926332a51fc2fd0249231629788c483470e64b2e96cb0a7a54b40b18173103e5a6c0d148c58926038c4624a2183da164408682188cdf10343374a0187325c8a4e0c497090231aa4d3c4810926313a4bfc36d0d261ca23e9c0e309021f4c2cd85570aa613d40fa957130f124fe27c893e92f705dc27649738aae166249fc0e3304a113a48dc0e32f16245607184810fa616641b388890f624bb4a15868d21b923161da89a680830fcc02083af0bee1dba45dc48106da166c2cc84f909ee59a2454c48101cd224e0fa81f70ac213f2418c4932e311ffe17983848fa712042cc80e711111dde37786e308891d3e24080e30a5e226c1da8889134e50ac740473f8d525de2396c6430ee11ca697693570f3a1e7c2b097968b030db441b883f0b024d5c9bd86a3ad1613f2342c7370ee119f6010800f02f918e6500807517390a6e2f78ede849b093414d463782da4e7231ac74d2bce4c82318c38d0712110a2b1c4d909ae0c6a2a8c79f09fe5eca27dc70f117913962999390861f1fec9cc92ed111a0c3a26fd2bd05a63b3a211c42325963232211c49117550f269bd9325061f5ae42ab9472820714fc9c340f79bd615e2078c6370ed5039ea1592ed01c607dc0fa850129f903960c181f6813714c404d80e70ef203c4072821101ee56bc081857d0b2e2224447942b282a4b0cc61868d0d6a0c3c24598ab13f220c45bf430f946623146354103a79e3184c61868d0d6a040c24b847f14a9040e298859b111e5054c558c3a81ef4f3c3bc853102060c3c2be859711122254976942b1082286c60a848d060a0e0c1b380f70e4e140c27f87b12aea1ad460740f7a79e14c49fc80f6861f4f3c606416b86fe125c0f74103a79e14c49bb872727f203dc2cb857d181903de44688850e961c3c9eb8c1081cb03dc07881ed0b22086408693cf01ce1de404d8531318656bc35a868d061e0f242be8597111250ac0728abb156e2ad4245810281cb14c42be8597111a4e64444942b030651647758a2327da319cc6e897f12f605940b5848b100e5344b5380e504ae016c9c043c99566516462e430f81e2026c07380f70ef2630cad78531061e15f42cb889510820f24c588aba879303c404d80e701ee1de4c6195af0a620c3c2be8597112a210435a868d0e820dcc3d5842327a651c41e48bca884731ac239880718aa0f2629e98cc861f2acc35a853112e625d46308c5b27a611fc626859b281222349b593990e36288c0b1930a8207534427f93f881ef03c4073809b0a624f3c606857d0b2e225442080f731c2305207bc5312832) (ReplayFast.packedGroup 6 0x2092a05d5b32ba1500604d8084a7f703e486b48d3840e234a9fbc18d271e0b3ca5f52af82da4aba9f6c18311b14fae3338416a797025caeb835902ea05bc9ce8816a7934e64c6253c386ce5a829e0c36706f94e9e2f68768a747032c79b539d8a9a034c06b939d01064f9c9a2818b26c54e76a5b81c6985b03640e695d303d51dce616877330051c4e2ec8712a71f081496a53818e561e7a9b7c09b00d94d9e1cc843ca6b3162ca00533d86ee04243d885730aee11b428f8202a66b0624398981aa64b576c16d96ac820f063c0834ead849259c43548eaca62b51ac2cb530d8e2a626a460d3050cc65bca310c621118121462418850a5cb439c35d90e8a5c7187c96f52cb8afe626a95ac1cd2b5926be328828f052206fa4d5c40f2689268e0c681fa932f00344cb89af133626acc01982b13454aae0ba80d703d523ee17c88faa54f01b465b4b95aa9e2f2417ac2f5172a0bf44fd42f585ea0bdc521529393d601b451d528b9e52043c74547a38b1a1e8c05a84570af147561e987e6a2cf1634bbe50a1831e4cb284dc323216902ee05d81cd0215408e8119080a0730ad488b5023a14a0ac479444578cca115c20b50218e565f9280ec305218d3f762a382172fa939dea8783809c430a14989466b89062ec2015c02b102219ac9454d71850208d26a2cd4522de177c8b34d458bce17849364c338ef207342c78209277a1edc283850d0a1e1ea4bd692d495cf08542d34ad383220d2a128c739032215344e095e5069e0d2c9808ec504a2002c05181c4955751fc36b94d2949b333c1c0467b8ef2573ca90867b0e6a1514ad986af0f2a287eb8e868a93b712aca9148d18cf65482440c0df1c41209624f8a1e904715143e087cb84124d0a33dc7790e6a30ccaec464b918e1dfcbbc463986ee52fa304c5470b4d160657188888ac720dc2c088d126ae10ee27b955887c31efc55543618332090a19fc371207107be29981ef06fd09f61048baa84f70e1c4404221b0de13c49c3843b0a7a567a10dc21b0c7201e40398a4c8437276c569406988360f441c9405184fa18241109313043601441b0827b07c218343ae8767067e0c948678d8900d10cfe6b0833e80d30cd403443e187c2420c19a835c87c309ec306832506ca0d740c883351ae2433c2f583e10c9d0d86028909b23aa4a4c1b043e18a965c7c2914361a62641f46b18d65214219442f594c10e0e192c305853d0e490cfe0348335210509ee6b783350ac501469898d451a86405480e9017066a183403480510ece09ec813421b84fa1824110931315ce405480b821b204e0d8413d427f8d7a4ad210dc5e11a863514306833f05820b3480c90290566086c41287cb06c2350c6a292ab07c2408c810841b0cf501461658fdd1a863514306833f04fe5d6c0348e7705820b340288767203240a495582b32046045c224882295cf09f4110931315ce4a84953860d0bd6192c378831f21294ad62248498a5571bcc1f28650867f143c19f8068a54f1d74950c31f0646424a279c4f321292b9e13e8ae6a3ab1d8c8514ae7a6260c7c83e43618ec640b2110c27d21320d845738335044242d2573c60d0bde09540038898844317bc110889886c30d843b190c680d33b9c12a80690a450d8680d9081213209f41b08335063e42d21b0d01b0c1a09541b08ae70c9e17ac19290c48c1309f428685210eae18241a091d503820d82304c27d202e426494986090eae192c2f785eb20fa428619290a0a5271bc4851427d851e09f484c4daf9b5e2902947cc8b08fa3282934c0110012028a931d0c71fd6044479e51ff867a1d5c149835c8cf71af433d51d5868209fa8a8d87700ba52fc0854eb3837a0fe4053482381623acc07487ed104543a693190e90b4649a240fc5372781022e2a5881f0046022c1fe4087896a5974b6583992a5a05cc0439682a1e7043403a9892a1e3074c0fd50dda03e4dcc86450d7840e4b5281cc199021240d60e682029e971f0cb3544e1a66a138276bc5410ee6084461697109d8f0dc4a5f4e9fa0c60c7c91644f3a05a0c7c868401b8036003406e447588ea13ca710c4752fbd364e3498ae2999b123406588b319975c040914c958446582444c4c3b8a8205e4c194c358e0e0c62617c2152dd930b6108941c98531de43da8ee89847176442183931843211c40a44f989f214041ed4c1fb0be0aa260ec30525c107260df81c702ea145428d818f0391296e2408a5a981f163cbc34b8d8ac638325bfc65116de0c448ff4af18a62166a571d42b26ae113a078c7370e66174499380f08d4f1a9c3bc9778944315142d249c18a9a1db201cc03913823c3c01b8f4a938300bc0199038934f44bc8a882612215264e81a832322ad263e0e681fe92e7424c80a84dd21112596309961a86631cc419848c58d4a1be245dd42b25da2592459c57d091a166243fc7790f291e865788ae28abf124c611455b8e821ec2227c451089e13fcaaf455981f62e320fcc5590f362374470887f264a156c0fc45598ac2156497281f888a712045d8888912e623120fac1f703ea1404281855f0ac2114c9e487a08487082494d42218092406c85b8323218a17e4024901b02b2088402690bb008a3ca401f8e8b004a08d412b828904e242fc84c83d30bb2180402a824301930e1c40a8819108e1f343f08393019201ea449c00b0012)))) (q (q (ReplayFast.packedGroup 6 0x1f43e48167202e09bc83fcf23203307a480a50179e4a07a480b445d84ae09041578add2102426422e8273021a5d3c7454e9b84ae177c31486bb1d363c9e840909904e242da74dce871d1341f416690909d0f0a04137909c84f309e4743826f1d0909e613c828320f91c662ef88151d36206a31ac25709ce09041578add0bba17c4141828d1e6517c68408287216d17767428e8b05023a32273c60107a600b42ef8c23108619d4b9b4241a15217c485584e715ba41fc3388eed0c6a0a1c1408e8929f2177412094f28c6b42c42ef83c7260e08d40058049007e16dc2f790191d1242b40358845053e18d2035c03700d517c656e94e720fd139e56e907f09ce17c42738add20fe1c6471090ac8e332b7483f86952a463a2456e907f046e42ac80c82331e4e1c64422829f260e002c11d8235216216dc85486358646429c18d832b066a425c122c0550c02098c12244e795ba41fc33894f929e60114983867129f253cc0f48add20fe19c4a7c94f3008a548c74490190bba42ac98e863509cd177656e907f0ce253e4a798045214a1d3485885dd25ee212c4519531215154ce2f7931eaa63095c1388289212e42b430083d30d8e18a297bc02915ba41fc33894f929e601143a690b10bba01ac1e992f72159548e56e907f2a2e0a1c8545517807e4c1a8ffc6dd23fd544602f81af013d45461679150aa1f1b741f480510a4608f48ffd1ff05dd542e12e860100b25ce284dc1e10af12126424867695bb0acc56e909b2161532e3c48578a5e70a3c3ae8364a1371e3c8594add856619c415e8f2703d20c9456e4f33a10a0acc8544eed847617e498f8eed29f20a049794eeda9e60a047964e9b908e220c1c986750c5135a62c4858d0f8d2b76b789018905317b41d6c047075a4c2c41447dd851a06cc1b2424183d24062002c0050fba0ac41204005800a088456e922b1d2e0ad47444add800a08842fa8add0f223a6256ec03f1d351f7683f82b50fb91ba6c4492eb03d5001600286e9056a0ac43eed08f0f224252374c00520fe090615e90af0f2242ca002c2410fba35a411086e9000a17d46b887930f222136710876a800b0ad400285f91ae2436a002c2b5204e5724877806f21fa001426e85ef145e3ccc06594cb0782152414081c1174e01cc56e4241a15235a4ae490ab004e08841408d71260e16cc2f785f50bf21ba400390ad215e42c480c83d30842308c1919097214e0cd412047dd8442426c3ee85f51ae242a23eec221213617d46b495c90f261f746b890d48fbb088484d8d6931161f743c8902c8fbb17d40028d7121bd05963ee8071853e210a002c387015e087c013806f09ba28bc0658eed109a35c40df8add00e20594002509b844235a484d806f1c42542c2fd86e925e60a041b294370a963ccc15a9019216242b485584dd08420f4c65f4f33a1fa43bc799902709ba32fc0658a2eaa1735c4979d0db056a42a26b4cd690f26426e3c796f69e6743e41e990ee9ad30884c1f86e98dd2012476f85f5260e0a0486d46e980920ad498385f1850242a2110cd69044211747f185f50dd23b7c026803f0be20ab480c90ab1d12046c3c990b109ba60fc51745f1844235a42f887931e7517c6110845d1fc61ba401f8e53009a3cc46b485f51dbe3c3426e909b145e0be417e811f1e6617c4655509b8e1e17d476f983e9fc73f8c79382ab1e453f8e15b82ad20fd1ba6b3e8d688be31ba479e445d844235a48528f29056242042fa8edf03d6073cbfd901b0f225fe43c9932104ae60fc8628007009a00fc85d8e8b09ba28bc19180cb2516047485a8eed1fc642f418b884501761174124829f21865cf484c42219ad2426cbb8950b2a1e07a40f085f10cbe1a2c3c892f30f161e4c06e8ad70af2088401d8047218e0aac4b98e85145e045408f8fdf08b2422a2f8c5f12a1f35ac1558d5e8be307a4a8785f10b6e4bcc06e800b063a54441559500aa23424c1919082aa1f406c1559014aa17426c6b4907f03d240643c983252161426eb5f8d69a9f253cc84d8d691b0a360c85782ab211e07a402290272aaa03743a6801921fa4acca81c323219935a615c82af20fe35a46b3804503d20374aaa80190e9a4acc8539019064642c284dd4f929e6429486082b32102011406e801903d2406c022931f0e9a16dc862831d2135540685a94fd86464312a7cd4f905760ad485254f9a15e0ab486054f39e523cdc1578f26a9db025ca4746378a5a061c31b929c81e7060c29c861f092a01d4079881ea9d7085c04244f989f2207aa5dc1872975537e0c3930e91c74f240d0480b8a1e4f82394c36d0e5118261098608889f203c471880b10ce038c349844ea9bb152439c83552c4d536e27b81a8a9af550c050803b03d55336ad685772af952dea868522a5f71ce42a6945d25f61db2a51c2110121523e2a6948ea933569c22845818b0258d2a47c359038d509639a9424a8f314c423c94792e5650ac433888911be16542aa9538a8f314c4395855d0aa6595aa2bcaed03d551460c6820527c303e496a48d7a6ba22ca083d7310a8e5f32080c2050c12151c46b85a9031a4b54264810702024d14102818d25aa04042ac8547039a07049f081eaa873134c276871f2e461e54025894f2c3d508e3b4876d2b9a0d6aa0ec0a100055046ac29582a81b182c3264ccb99961662412c0df0d6a) (q (ReplayFast.packedGroup 6 0x237446f88851066219ca0a96a729a21b3cb5a98ab01be038428084f5076e186c33992d5131e06641b38a97308e0cc4382832e83ef1e949a685430b225eacbe185a726824ef45e68bcf179211bc505830503ee257c4ae8c0700da2c64aca8bc7030e5a7c600930f2ae6065a424c2d305a2263a0fbc1f710921cac39888a683ef060c071836d089e07da424c84b106e1a4c182889f11be219cb5380df10920e0a453cb172b2a2f1244fc79f06d62eec434d5951619212e349942b26ae25fc57194d101be13fc3cf884986ce263c58647a5ab2e4d342a18bc917da2a843d28849162a0734aca81eb182a058c0c3934118065b649cc883b28364ef45ec484990922a823d2caa1269a2fb43d29595162a21261ee8821a682300a3d2cbc915425eac77d934d17da150c2c48591182a061c9a08c0300da2c541af8d732d3e2ff4b2e930f01ba555446e80b30eea263c9aa87a518091f2634987988f4f066439c95648e331c3c96247138a6e4ea2388c37530e51c0e071847d076a060ca9f881e8db75b6c3a6423f8ef24cbc9a18efb0a1a534c36d823e8d3f2c5458b861f161d19764108964810314a41c88471076a02021a5d5e50c860c2c078867f0d3e1be2128d45d0c821ce44e0819106960944762821126551966762834c8c971cdc31687708c6b14fc38f93aa8c4f00b4389419d802e00840ce98088bf74f2440f4267a332099c8c845f18e6a192cb9745dd88c6080a2d8c03d02f906ae02583aa82cf2db4a4481ab02ce2a6c5ee8bdf0306039c29694b082cf059c54f80e301ce1fc448d41678306059c0718be917e613860b684e08727063410292d5039a515c0e043418a7e5c8c38f84ed281e1da42f6949102f65252152c533030e50ea13cc0e317624cfa120c4b72a91059e03a942d103d02e61bd935d2c6902c6058847917d502c65f0847317b501f61da850480c717641e786c107264d4431340618cba1b5c345405180c20144799406180a2018ca7390d480a3018c12082b5055e2b7402880611e6221a411b4061a63e08cc2fd92c080a301446af8d6121023c8c844804701720184845843901ba16c405a40618172011c6b08d5f00fa3a141469511016241f4030948b014606f41f1852306826292058c28d0bba3f7c18880470d8a175432c80b1114e227c0b383c724d2037420c867682cf01643008167048e206c41a975304f242420b3c6010c4e1d1c146832b06b902c67ef80b126220a9203ec6c50baa0f5403e8fdf02ce0b2c83e83ef05a642421f7c5ff0c5201c444f416784c6059a03ec06f01be02c4029811700f902e62ea810d027604ac0a08e851fbe422c05880530d8a01f603e909108924aa405c80e880fb3a147ef83d500fa0b3483e42798dbe425203ec60104c618a4b9a92ee80a301f413c8f23211a014484443ad8d7a181422480e90d2e02e641a87ee80a34204147865900a202e4188427b808e398caaa4051a1020a3c2f8908b00de04340958fdf0162014c13d86b90dba424422480e90fde20d434b860503d2014213dc3ad051e09ec0f4875d135e0fbca1b427b8bda09ea1d6c5ed25e609ee0f480d9075909e638190bb116a3ca2031c241056a0abc56e806304f209ec31a87031e5254cc85f4703850238841198f348c6b00b42ef865921023c8c846828f0be2422c0348845262202e4188812b1fbe02c4152427b84f63cca2f8c6f302820c422d8c787212909ee03190d904820ad433895331c4253ca13cc06304820ad4157827904f63a2c729976f1d2909eebb2922b217d09e656e8e8515ba018c8468241055e420415a8f23052204ec188806315ba423412082af210202e6378909480fb02e46af8d6121023c8c742908d051a00ec09d95111d660c442ee807d014e028c03091ff214101f632087dd2a1d018e12082b5055e2b7403e83c707a60f3c13c8063017302e41199307007e394a05cc281050e3a2a031cd5f1ac242047918e85211602e4146803b0622029c93480a315da544437081bd01ba0184031938f05de428421881e104f5139e2a0937c84f309e479943f7aaaa10c484d427980fa0f4c12082af216e48ac74640b982760504749407d84820ad41578add00fa02e484082331e5102e603e80b90466090403e80b90bbe0e1c15a8659043e19c4776930724563cec0248e531e1a01ac422884b053e228c4218f25059a3ce435d85ff0c4e1c442d840b980fa090415a8add1e4602e483e8279059a42441fb841b21160504188845d8dea42521fbc5df07261aec32c8848847b004c18e40b995ba02e4742815784c6139a05cc45d0c022b7412082b51e4601f430c9085027617747ef83110076544411e8d611abe177c32c81e103d24b5480a81570832106c06e908b017249a437083f707ce0bbc291827b867a1e9c1bc415780b202c411e8387043e09ec1c98703108a0a7c3e492ef048e055c0ac90cb06560c6a2eec03b027602cc57682d322a23b3c06e445d95ba090415a8f2304f300dc80c407d84820ad456e807d005a00dc83f8279055e0a0c2ee4279855e17c4745407d84820abc56e807d0c023c9c03e86011d0e2b7403e86010bfe3a2203ec241055e2b7431a8f270c6a3a1c56e807d0c6a3f7c0b3c2cb20f901f612b87190bbe0e1c12082b5055e087c56e80b125de3a6c44f88a11146211c3f083950726106422e827900a6) (ReplayFast.packedGroup 6 0x1cbc603423f82ce2eea03ecb0d00fa059c10a8a0b0426085411f8bbb15322f241b48591076601b4c0f84f5284e1f0c5ec8ebb26ee14344488be90e062f6a27ac7470b22237c60287b7256e2f8c03a8703256220945fb43b387661f0445343b3876613d42c28c03284e2f922c2cbd5284e25344a5867b266a2f9a27ad2b717c62f941e6c4b72a410ece0c483690747519c40f423f9792164435c823f00da0e8c5048a9717862efc07993ed177a2f1c3db92b68747164403687470d722f241d987b7074613d495b8301141a187c1af925287470da405d8305074652ecb2643b386d206241d9830507462364a5d8aa48767273cc0f8a18847f282c1828bbb03120da454c85fb070620dc9769553300a038c5eb9521047e62a4ae8423f97ce12945fd41f9a80e2c6203ec16701224d041e3807d0d9a0ecc58b8b0b162a1a7c39783cd16322f2411f93bb14de07e446143cda6821edc18090fa87674d040428bc507665a743db8bc9180e200caa9934687672f249a08bef01220ecc5518537178a06243668c0306d20f3460395532e2620dc3fd8bf9070606a425680fd05e261aa1e6d3410f6e633a1d9c6cd2682300c5e280912742151cb968bc9180e169c5f78803095a5c4c5fc423f830e1cbc9dd88c326ae50ac29a836b10ce13e42c2868d16260ecc40641f9a6ae50ac3668b1526822c5c04893a10a8e2c642d384f9095a2c4a03ec16700fa151c2d493a1268202440fc8a1713ca282450c8a250cc228520fcc5470b4e11bc2d48bc927424d042c881f9161630545e38bc50ce601b45e0849f177d07e62a385a917924e8404883c7268207e458b8b19162a1a7c29a836b183907e62a385a70b522f249d093410122200c5eb81890b0e164429a872f0176237c602849f17ee0ed407181f881771cbc18293bb25ba0e8a03ec16715320f3404883c7268214dc03a80bb162e2c2c0c397b72a8a1cbc3ed869f0f863d2c6c78d8b00fa2c4a05dc3cd012201d41e39341106643cc74c80bb047e300c870828d203a2f2211fc3cd106602442d593410e5a21a411f90fb0c3e2f52396c09126821cb2419d34101221f0c3db872d10d10f369a080910b22285c4f289cf09ea282429a889f0b561f0c3db8bc9142a21a41e688030c3e20ca44fc1830b0e4d0450b872f012212dc24f8a151422187c9dd83b5118620bcaa98d8b0f6e2862396c72d182a03cc5e2472d8306554c3964869980e2f1c50c8aa52c623012401c36906da2f1a329c50d26ed059e0b3865286031de41804653aaa22f6227cc3b508f61a4cb6b954684cb0424a8d41ab80ea187c24a93bb1196233496c880309f1059e0d58a9904ca059c9a08653010a2f5a419c56111b5194e5e481ab04ca059c05d93410ca502ee04883c7268207b435c87c329663d2cb32889f00ea43cc74c830b2a76498c02e80bb29ad059e13281ab17920db44198167303e2f5a0b3d42717920854a90855108de12dc2558a0b2a5e059a419c26517920854434952114160db40c18bd5089e0c145e78383094a20ec4198bca90d309945e482150ca72f545eb8a0b060a4fb219ec07509c109964348209161906ae1099595161a084c04883c70a8e16a49998bc903220db4481833d035609940e08015001a2564a7580a2867b084c04883c716de1824b988653179206442a381c7120a020c188954f23e909961098091078e4ccc2a385a916de2f241b681910356070413294eb0a6a553c9704265842602441e38b6f0c125cc43298bc912b6300ca8293388357084c04883c716de1824b98865308de06442a3858902c605dc0ba81b3260e0994a75972d03560cf2132cb6d17920c44aa7826516fd0cf65ff8bef07222154716925f07660cf42914905842602441e38b6f0322151c9fa81c3038e058c037975129d65cb46018bff26762fba481c547042606441a981c7038605bc1248fdd2fe2077c044821301220f1c2a385a90c124cccb9885890b221e1c1a485791206103c4a3934492071324209895900da254246fcc0300da2fb245ac57908625552453c7c31805227e2c889e509ea599450a45518e720d542a848818e72190c1aa877090cf1cac9ee9380909708540424661aaa61982419d399103d20860c3872f2f7253c4bdb47c586ee5a8217fc2ff07091e9639493528e5b1fec40f47058f7258f230dc0fb21ad15462a287c50e59113e241867286634d5ca15869309061542070c09d291d0246048934d01c216443a8833117e2186c3a89721180a4d342278bf0866303840488bc92f865eacb90934d0e0a1e941988751089d1e965e48bed141e2fa458883050d260634a5f92d5059e0b9486147058c1211bc3828bed141e19cc5f447058c1211bc2c8806d1042282c339934117f119ce1b681f48c3701b49a08c0689eb283c0368a16889f5f0c9a08bd917ae2c345e7818d297e4b541b38880876f06349c743318122565c5ea432f831a03e40fd4091979203842a380910b522f8a048c0e10c1211bc3a88be726822f944a5894d01222c3c0c6810702024b545ef849f01be2f74810869315c6230a048c0e10c1211bc3a88be726822f942c8809100da0db45068bdb093e2f740fac693089e038c0fa41f7910a4082070cbcb0f4a07dc9a6854317925eacbe18a9f139e0c142d3846f1206241454e859126824ef45518aa500da1cac3498a6f113e))) (q (ReplayFast.packedGroup 6 0x24a44bc898d03e202a4260897512e215f429796e3111a4e641869379132a53844b1830312125dfc1ab82111ae90c0e2978183035201bc03c893d04920d54bca42a5ae321ca4444412192ea25c429794c928562032054c1f1131a02a41528017003a042c477859112f20e241c58303098e1524320840100de24a41c49723090225d44c09635112a1fe409080cb12910c0e1c497230902594449480e3201225d44c0839112e10a964bc88ef054a038c49442a58b22132c00b801d021625e447784810b8e17044c490110f661adc8078693132902a64c681f1054a02a44b688ef12ea15f44bc848106062424a62888926ae265415287bf07125c8c4c0859108a2258c34c854912e2131c9374451a6aa1dd46074303932a0a943df858f11de16444bc854d031a5dfcc0489630e4e25b449d836b111222549ab88410f3e12fc346893d0c86200c18586fe854b25e447784810b220e24007838b002e132c4c48451123625c4447854907fa0feca0a86190c8e027c49e87a7060650144ca41f1931a12ec4bc8389071a13544778481120a262422889711236222444692ed28564e640f88909054a24a4071818327b658944ca896d0396155c2c683050af2332c063878b08850a96299854907120e2c34c8963054a24f4323840100de54aa0f8c979097623bc482898908a225c44018481123622242a485cb0b82008400e80170aa626543d3978f021624a418d896304aa038c45481f11fca0cb47f04553a8564bb49ed833110ce24a2228c591131225e447783c7099a24bc4848451111220c2228c3b5090250ac48184512e561a4c2a9899512da1d3c4904903a6ae50ac2a680e312521e9c34c899512c6240c4b6492f878e23bc240800f002e067c03a941c920b12ec477897912da2524497897107120be449c8163120a5e0448489810a9a15ec3a7892907274cc41ac8392927324ec29784810b0226042bd8939121215343a789290f4e52fc6078699132a0d9c3ba967f12c51d3e49d888901c61d3c1f9817f2f4a265249cc88928564bb41da84812aee24e40e689289277120448dc389123524e629784812b3224a4446889527321fe438996790abe05fca568962920b0e24482492f89665942490c7a71251246eb1a9723130112ee48d84bb121214ccbd0882512e25f64b8c888d273224840c19371125124861c481a5294a058cbc08980923712ec48485330712258cbd0882512e25f64b8c888d273259e4482c1632f0205b44c044bb92f225b4bd08989299e25c423c83891d622604b1a8895108222249ab942b25da084406c83b50976258c48189950f4e5e94494817f06d23a04a2280df2a1224f2481c36b2f6512eebd08989299e25c423c83891d622604b1a88890af6084406c854d09aa0e2c34c9167097623ae4bf899489770e241c6854d299e4ab4bea892f00de248429784792e3610fc44684bb28da24ec46fc6232899209606c882490d3163c0c694bf06ee628a427c53d26f912f61c4800f0716005c2a1884f097a21a23c1c7cb0f06303a3cdc4f70f35236e49c806d137523361059614905f061c41748c3a3023f5415891dc914f0dcc3a0830b1d59227e06f947890d3027c1fe486786ce52fa428d7b52c765e72427c3890716150c25e943c9067149c964469b8d36414c1908992904b0e241c68eb4901b2224b71480b83be15e2401c09d0c8e5e6a3fdc2d10f551f6e34990e88f4f0634bd2472d897a5942366c215273d130626096508d470d543d3469f87125c8c4e140a98e6a1ee4054469ba0a6418418f91568d331ce42c78199301119ce2b785690a45198612483108c373d1c7b882b31f5516be34c85af0d3517ee15e912e875b195c1d6406b8bae0f4c03545a9850e619a088c1111ca51616c338768889b0ed41c884093082213c226458187125c8a27ed6b711310d065ec816797924f0c0b3834109ea51445e68a99091607ba27ac07d17a50d0603e84f506822f4a27acc0f0f16443a1a0c1cd293a058c1a08a99039a52740c68c2d271e05dc30d80df12aa254c1d9c47f0d2616021a0c53306fe20dc41d883f26ae4e649bd86a3034908fe2aa84fc82cf059c5ea81cd293a12ec06c8687088a012c9e2840f2f424f844a3950c82cf08fc03e8bd3179a2f3ca288167153108fe5b381cd0c3603ec0c98949128e2f54a3e84af03d6053401e8a84841f1efc1a0416788e65a845e4836703dd02463c986f680fb01f411f816728b62f54048820f10164e7a048c20f268216a41d980910ab2516c5e4858509ea0dac60345858b0a2f622d4c20f175516169dd88c328564d5c27c8bce89eb301c6018bf92e262fba0b3c16700fa08fc27a820910461edc5e487c30b1202442c28547031a169cc5185a90bf6301c60294bf020e0c1430f836718021c5496f45fb97920dac2a385a708de063404883c70f6e0ecc3e1938f01be17ec60189590202127c5fc83b50d2652622fdcbc9031a4e3c06f81070a8e169c2378091078e1f0c2fd895717fa0404810849f11862fdca159357076a549c9aa45fb812214d4182861f10a204245e745a988de06341e383b311d6285c50c8a1502024e3c9dd849f01be230c6c98a108b0b208c04887b70f862a645e48585141513d60b3807d0412208c27a45858b0a0ecc0d58bd48b0b2a8c6018c07030e0c141b585fa89eb5154c6743b38e62) (q (ReplayFast.packedGroup 6 0x17bc76f85ef02b24c823e6c9e52e85056637886ef2eca053c16a86e30db201343bb815900063bc47708e75023210742248a55260a11a20acc159043b095c9894159809a0094507900d20de49b493d91a1015a0164ba18893070e087440a923502b21f32507c11b0c2a49c48cf900b15aa0154056844913cb20643f680e88c2b0f4420e89fd0c8a292212ac6f10db21b8c37782e105d6269c30685ef04ea226400382550676273a170c2db05c218544d385ef2eca27945088a25141e297c76f8f1e94bf0abc76f8f12944b39641578e66941f097c5074a119eb20abc7b24a0f8052269c50782af1eee3df456a8815108e01a4a738f74941f015401489a71f8a3f4408f8ad510321f8403d83d129ce3eea4f2c615134e5d9415d82ad23a23af48c591d900aa2b5412f88190fc221bc1e891af139e0a2411b461593ca3e3c90c920d232a1f6c89c97651d920154a739313235e095c1e8973d0c2a21ba4f2ca0f0fb60ad48db9117230e46c42f797651dbe3adc821802929ce4c4c4f291ae941f3e447b68f8b1eb60acc7a185ef2eca3b7c72d8f150052539c9898f8913cb095c0348c212e79273ebe79783055a47124d7d7cf23ed269e4d382b705760ab489249a793263d441558f7a93270abc15c8f4092ff0adc15d8db092f31084715496590ca15e24aec41f1c5d256e249849719852566269857892af469c94382631ded25561f9888892a7322c647809b166925464a8848f0916293a4a8ca49092e3302455c7d1115521be013811d00f50eb602c83ac84ff01a41e8930910de09fa1d6c0ad075925367f1902292970ea4b0893a6927b01d477148d187a60e522b1c36d0ac51ef63de88d092771ed45554939805a308a497c53727d102062bf808087b314dc1ec491591ba2452034c5df00d1209610892aa810f209404346918f7e1a42419c57d1065219626c886492430ccc18c491b8f6a5352482d785015111862b684608b5300fc2d440c3818662ba481d193015123aea3a80a891bb5e3405448cd81522b9242fc2fd10bd227e299929490fb0a4cc004217842e5412434c48f2201219e247930290c32184b7648658a2a5fc2410c57f2a2920262978808901b14cca1f436f86da0dba403c7370c1a5cba401c3052d820e0c2ab883f26f6598a3fcc253069d1f6e15e82b123691f4e0af93008f930ae415d8f228f4f0c7c19191848f3f588c9104775a26a0aec7a6474fa2a60aec7a3426784ce1d3c4d3426784ce442a3a7c25904ba47d2396c58f0af214540fe4729a0f640fa239c47314bd1c9e11a93070e0b16d400482a88dff14542bc46998a9602540e045539f9249fc15e917289df0c7c86444c1833257ba25fc5b7290d12f635a933c89771de43da87ac87b311f4acc41258a1a534a054c12501520f640428215010a026c4c243d992da0f6409280a912f223bc25d898509021f4c229836d06d21a344ca94b912c512ee477896d097624243818971097a262422787b7132912ee2a3859100da084c3a88975132a5574227898887b30f6409280a912f22614b98806d121225d495b89710e06212c47743d9824a02a4a0080a9024a026c09281ed12f2007400b810b11de038c7f541259252303c3bc8929024a261460783d90a1e1e1c3e543d9925204944c280a907b224244ca8c0f0eea090c1b3953911ba22141c485390e561d2c387979d204226021ecc929024a26143a885c101521d1c0c6858f0a8e60242e58745039a06341069590873f219446e84f8833b1cbc0c3887c824b24a4054853112f20e241c58125121206741ec806f0976165c446839f0e1e12fc4c0853d080213bc30c956a897f2424a2c80a8873f02a429889790976165c44688850b1e0e2cc2392a312c61c9c0cc92fd073d12ee2988389071a12ea1ecc53107120e341ec84bb8aaa15f42bd897513024e1461297890e1e26243e4899487b314c41c4931502c64b4c1cfd45913010676484897108f25c64446939928da22141da8531033a081c477807527d20f640d08a6109ba50444c0419d88f25c644469399110a22242988583071206744b18199256a4a6c96a899506ce227a0ced7b72f7220841e98d7a824b24a40548979031a52fc9c7836701be04944b894792f122652092c9290a96081405487472b2a21a2090c18d119902a6090892912da02a44c68979033a0e7c4ca81250e0a2622092c7bb0b125dfc4848545024a225c47741258e72038c24183050f5e1fc4092807300ea24f4a6e8970873f2634054819d073e1624bbf838912122624b919521079a1cb44c084c312ea25c419e88ee873f25e422788ef01524bd44c6419d833a258a0fac48303e906760548121131a25e40c48369033a0de4a90846f09760f3439684c312ea25c41cf88ee897726544bc85c70b82262435b87da833b15142c487350f765cc40ce445182160bb2181c051218107c60658fc48243263441180a9930a02a409081f10f8a26520f8c979131a07c4054812112ea0e244b683030d2626242608971040e5c8c3df969913010c0e239857d08125c54181879f06d6258c34c8549100e25c2181c4730afa13dc27f85952b865342090c1f112ea26340f8830312f211444c484730afa166444a88410e6a1634ae8940712da1a341b3837302421524a22819d100624f2228c98912f224a4239857d0b322224475896c8607) (ReplayFast.packedGroup 6 0x9c03f80cd0fbd01fe1d6807e81d70a3c3b1989d2d8900be2698137025e00bc067d31b046e0a14201402f859604cc0978cf1005e04cc09581370ada110416280ab015e106408682a301d6016c1e38d6300aa04cc09b810d1afe357c13f825b019d03ae01782c5015602bc20c800d01d6358c02a8d7f1abe09fc6c0825b07aa033e06798c710dd0a8e20c827f005e02bc06787e326220a8c6c346838a461a0c33b427f9abe0ac4162827e8d0704cc2b8812b026e04bcac584d32fd6016a33bc133026e148c33b8d7e8c2b098c30a46778a460c34331812b026e15b421f812f07fa04cc2d38cf11afa0f4420e8cc3198203f465e4663825604cc68946558e2e1c3230ac027316d180e0288f37215e0ac484745ed8a7e148a2f4c5ef050a19322f3c54907f9177e8e88fc5056245ba014c05510860f5401488128b5f1dfc3c0936b2d8d16b6127834e8a0b14fc28287210ed114260b6871520c112662878499282514162f685eb26f9126e00580a2893317ac3b8441fa7ce07021d5c19901f2080a1d4c3ab0e0a0ea2074c0e912f238d21d6cdc71b76096c68542e187da549214bcd591c8213747174267844e135c26a86632881047e289851505b20b741a74031852e099c5b6402f806200bc6a340e9883a2572055c11f1b2a03a4bb2811f1b2a03a401f827f1b9615b426b84d309b2375c1708dd10156346c1d68ddd1b9e09541438d4b113a13746ec844308422e9c13083231b7e373419a831a875b135c26985130a0e17e42d487250f1e1dc2074c11f1b2a373c074815985124c4a074cdd701d2047c6ca8cfb0a22141ca738dd108020f4c1d68793311637740ac8d4a875b374468d827f1b9615b46ec844305765d820acccfb023e36546e794e71ba20f4c13f8dcb04d6134c26e806b173a2114138815881d309fc6e58cfb04d6047c6ca8dcf008a03a411996bf03d24c843a694e704e237646a585d31bba37446df86c700d618049a8862886c705f40f281c684730a2411c427f823e365413f823b023e0d8c6ca42e1823e539c6ca427f823e36546ee827f05c20d8e1408dce85c3047c34a8d9484ff047c6ca8dcf04fe375c2f78d7084ff352c08f8d951b9e0a0411b8dd109ba09fc67d85110a2a141c30c83d308020b840e083630466346a1b1c4d317be15b40638363197e10fc22181490dda0c421b1c0cb042228ba170c5110a0e09fc30c840119f637441e9856d09a6086c6b3813f0292346c6e9843f083a32fa13fc11f24563652075c60701d503a626980e884ab134c26c8247836616c210ec3d3127105660388dbe823f047c6ee878f1bbd047e26b84d906420c746e640eb89ae13542f4962a81d30f1c1e983d51ba257cc6e9405380a6045403d40ab83ce359a034c4d709b20c7202dc56d09a657741d540598076135426c80b32a51015e283850880031bbc37186d90de20b8403480011f1e48649069003015a044c2248057240e016402d91390fb64c14220405baeca08dc764825704ea014c3e6919480b302b4a278ec900a603a43f587d100b244e411b8645263901663ed82d5232a096cba140578de21b6437186ef05c201a40009003241a48642248f8f022602b435c8367071e00cc20e877700ae5d9489c87db0bce0b548ca930500b211a40748c930fd61fbc9848871072e4c6424d40579f1e483420e900324321124089814f1d9229541e88d2b1491000603486f10db21b8c37782e1000240047c582b5057a46c489a93052eca0344234805b029e043c3bb92050842295439382891ff9000603486f10db21b8c37782e100023c0415a82bd1fee3fb49829765029e39c408e805b1ffe1ddc30a82570e4d000603486f10db21b8c37786b900023e4415a82bd236e44ec98297651d96015c904805b846e19143414057822602b420f85df07a21f9a000c0ab00023d6c16a8f6d05663d0c2f7976504ea08dc44c8e5b1f12009408b827e800311241b382bd083e047c08980ad083e112407480eb0002014c02d805702b2087406688ae843b107c32b86970b5e180c10e824710da03363f280cc848f126c2978498843b161c28287d5101e2384aad41599b325d9467e411f8cae1fa43f78887106a1a5c2d686768157112432b80590c0a0d8c34b88b10fa2091c19580ab0233044c1d640ab84ae39f47c240698de21b6437186ef05c2186435c825505aa056405582b900d21dd477e8f531e7e046432b844900b2181498283630d2e11a4179825f0e9e22c451e8e550ec61f440a88ca5048e06dcaa28ac480d31bbc0348fa705121c9a034d7650bde1bbc37186d9043a3bfc7278f071dbe097c02a8ad5023e3be49828815103200a442387e100d201ec78183c70d05087637886ef2eca053c36c8119043a3d9c734825f0caa0a247d6468388824c7232ac6d9046e1ddc7de841b13f9087608c8657043a195213fc41b04fd195622486f10dde5d940a786d90d720d8c982846913fe0a247af43638c0a5d0c341869681573f147e88f651e0a046422480590c0a0d8cbb28e6701562b521b1c60500b23d4412c97430157206440d87ed106a03a434b80ab0caa0aa20acc25505aa1bc436c86e30dde0b8435c82b7057605648888ff322de45f402c8605015a044c224930501d211a43f587ef0fa220d4ba182470b5e095c179874f06561e5c51e876306c60de4105815082b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55444f34bdf85f20bec534474b984e1d2a556caad165122de1b394e52fa51e363e187b716d11b3e29d8389015223ac9be878d2dfd13e634986cf116e50ac9ab84f8941f0dfc96e92a284b701d403b8a948057096c01544578ada115a4c9c73917bd24ee50782bb132523462ec88d08f730e2c49d41258f6e0492341c2070d051956399865487570dc41d544998a421262350c5411a9511862b384608d3b574434e86a10d4e02a4993425186ae0942064c027019119ee3db867a87df098c1f745f18f7217c26bfc52d255d35f6108939c9af71ee4a1243dd833e0f720cec5390339176e2ed950a985b08146164ccf844e4c9208ac16d26190446737928b022a0442601c6b518d52146a73885091bf092418482989193608446f82f31805022e34384b301164d9a20fd4f703a905c62c587431191022e20796cb073212cc0b8808a83ab063410581d5083d24ee2dc85cb199d240e49d86ed120535d65ad83b51695359e1c5838d17e516be2d793de86971efc1a5480386d2200a6b1c18325fd352e0bc804e9a930ee42f34d47892a4eda68dd3890ce513de9a5837f0a0613dca10432f84160cba233c4670151113629484710899344e1b58c169a1702a4b624cfd8d56307267dc36d166133c61b58c12999f1a941c696490151332e320854926d9330e98d844499831c3cb0c4cbf86aa1db2569c73915a5308e165835098430dac50d418f831e020c0e3439b888a11041cd9566983b127ca7f4bb7b18220f250bc2fb060a285a46fd821176d231e1c88b4a875b0eb4a448a1690d3127ca4944bda83e59e2100c37704025ab4054840484030ddc25e81090a4208023d8c7790f6121761ab80a90a9a1ee439a858d0c821d74463942509ae0c5c32ec0130316586a031c5ff00c50f961f2865c8e235c7438e87948ce71ad4054936a89f7058c27d45ddafb231e4bec8c532fb211ec634459f8a921da22bbc47b11bd10a6434885d08510e7e24a839f28da14e403a93fc88c70dd40cc87410b1a12c42cf95ad299a08042b8857708c63ba42ce85228b3f0dd40cc87410962168c2cf8ee90e2215dc2ee867289ff13fcac64c078a9602645da4c01831e071a10dc21b2cb52ffec2284ca947f125451f4bfd88fe166a0b5c53102d52fee1ab873913812f965f2966297f30264bd14bf7823642da5fac5ef0bf21dba5f9c46d01512fc61b5853306fe2fbe9a48555199d2fae10485aa97d30c1416790c697cf5b0c1cf4be5860a4d6a5f1c30527292f86002812297bf06441ab928286970d641a548cbb06a232a46fc53700f2237a106c547041a06340e04bdd890a5c625edc2b51db12f4e82d914d063e488a5d8d04b23f60c8c8f14bab8d361e3c4f2461b8a664c520d4c1a9238a186c1589152869302a42c58348974f42c484982ab21892e7619291ec96ff351c6cf83231b6d2d9e6d08d49064636e2576cf45225a0aec8a44ae5a2060c948164ad59fa60c8c7cf4a61944a29823e6c38d0f9918561e9861488cb0e2c1c68465015112be1c5838d015212bcace4aab8d4a1be2058c0b117ea2fa42428bdc8f9b0e2c3e680a88d4b1aac05486a484c32aac130825f1cc92aae72b826b1ec5281672d8f5b04c63e324ffc9ff20651c362e6873d00460c5438647cd895e119a325ca050f9903c62a6864b264e03c44e04aa5816e5dd2551c05121b51016aed84048f9b1f348974aa18086011434d42f7845a0bdc8974a9f8a821b6a438c19129d11f963f288709537014454e8a9b21812a7602890ae95370aac84747c995361f2484782b71e6d2a6e8408e1b1e51198e4d38662952f110c2624a85807e5d943a6876a8db7539c36d4a6f81fa1ada139c03f04e64c1a530d04520860aec7894a5fa3723dfc15d91da944b289415682b52099289678a82af1e3d273e76f85b7311126be4e789ae8db71b6c9be47e9ac421e4c3f44a1185560adc7c04899913244fa331c663141f283c15e9038941f3d0c1598f6c90e321c48984a05af26446c157915293ff1dfc157903c93fb0ae4c3a49e59d3e45624bcc2b91f5525766d982bb1b3924e63bd94c3310d231604e8647053922c6305864e915f621c2bc489da25e412c18f91e2913346ec1588f94910f487415e8f948eeb1dd47c34871a4020acc8d6486f9eae44fc156912a90db0aec6f2479980d21e623a7c74f225d20d692e880fa0c60c948ac47ef8b6a16dc3f6d4c305511fae0b695e28fd31c5c38e864311891f963f2915f055647223f2c2af2d651f8e8f89241057245323edd2592d7e3ec213ac27526251f5618c83170b8a006415445698ad21e523e8c2b320991f36bc891aa8f331f4c2bc477fa08a410c15c90308eef102441047759f660ae47a4472185e25be415c82b71fa9049609293428e0b409c81486bb20491b8e39a87aa8d2f023c0df4683839a520233bc5550f31198e4d39139236a0ac47c743ad85f20bcc5024393a1ba421419090de85470304c3f4285a9f253ca13fc27f050a447415a8f48850b0af41598f7284ff3ecc8af82b1239106a630d82b5057a446a095d7ad040503ae8fd912f0642478a067c54d07250336bce949b2f8101fea0f81a880b714dca369399295500be29186630cee0c340998523026e04ac09784d330121a0c20c82c50156033c017804b00b60f1c20193b5033e071c165812f021a13640758d0b015e) (ReplayFast.packedGroup 6 0xd4c34a8f909fdb0bec5d4837d1fda20ec58dc88516362cc40f98b2a9fdb0bec1be883710762214aa98c170e565f946084d138426151c2c48d13165e212c63f4d139a2606440e081c703d2077c1a98695172a3e461888db38cc64c142bc8d9b1bea0af468f4d13982a4cd459748df91be3e443c887870f8201f46e38db28e63305c68987312d4a31b26e3c1cd041216247a88d729b671f0c3e08c7f09ee085417d87b70f22320c67d815518c619d486d8dc7218113de17d87b70f821e1c3c8878f190633ec1c088371072209c42c8a35066236cc7f18c63091e032c33a82bf2bfa43f419284f69fc74dd4434840b03c2015a6d9c7c10f6e320c3c885a30b42079c17d8cfb070220dc51a81f1066236cc631433199f60cc46364f9191be1f0455e4155af561e4406c84b91f5a05540a68445075e0b3ca73827e91bf3e443e187910f0e01f47f18f6711bd3df629c97c89ee34c140d44f678e8e16247be48df8f863f8c3db87870f221e3c3a385890b22337cbd5884b1ee23fb47f986751fee3d9c269853b25b62144be0937d019a1fcc0bd94ef0b6a0a8c0d488df06c93d9e33a8f669ffb2d8cc158b4c9fef2ea41af83792481337e7f187b70f221e3c2c88cdf1fda3fcc036867513d2032c7b38f3703d25f027b3cf6721fa1c545b14ff385f631949f68b269fdb2acc0368a7099bf3f8c3c387910f1e162466f88512f8207a47f2c1df12b24c143014cdf8b222b7c3db8cdf00da3d9c3c64cdf94b2337c17c8f6c95bf29f40368ade9fc71edc2c885a1041263347b38c6500da2a047f0d69f16c507c6247867503e12aa638a8aa89f231edc7c84aa982da2aa27e8d4530a061d2a7e4c16d28a53e463e187910f0e01f47d68fa716671d1c7d687870f22162455f8fc91f222cca7e4c2152f56036425c8445075e539c3014b338a723eb451b82f9070a20ec9cc8b329f8f1c540b6848320e12cce59994a918ed30865178a2914661c5430f82fb25be4ecc6104fbd8e2a4b8a7d6c7870f1e162429d937d2f8263342d3842d03be25627d3c7470b123d9c7c8c2091efb07346b9959506bd35ce86d8d7330fe01427b9c9d10e560be455b87150e953d9e7b38f6d05f20bec5198f7190962cba7b6c5390e564fb43a5871516553d9e7b382f905f627444258a7c9ecf1cac5388ab706da14ac38a98bc9ec70db40b68d630ac213da7a9c19103811fce0f487f295cf2b9c28793fa9ea34ecc1af4c9d968201b464e4e2b9c5629ca5edcbdb1cbd3ae60f4860297b72f6c75c4f4b8412090c28785a69e870824a8385a680ff14e40c1807e9e83060c1b6838110764e64a6d981a9d0b3a5c74282bd1ca53a8e1b28ea31db20af472f4f39948a323c2448c9a9cab395473382b31cb1386e70d89ca9e670af47d34f27a2da49dc15e8fc29e0f3c9c15982b11fa13c167828f07023a403a794d1d91efa0af48934f27a2fa0ad47a94f05822e043c7e34f03ab960862780c47314c5234601688d0999311dc2468ca088e35c946688cdd08e2338a2cfc7350b3d05760ae8316997b32f46644eff832643c2233c38b071a119a77ec0112c9d3be600583168b0b00fc2c24ef18a2a0712776c00d003e05f2774d47f29a51616052858480bf017c9964a51807e619a3abc7570ece5444a248a50804f01540134ee18ace182a3fdc7350ff6573a765c2cf29e93ad6ae882d1280d0fbe2e5838d0ce60fba4a8c49512a13ace1db837905dd3ab696689588bdb134c2f64e9f815a043c7444e9b8b1e52da74cd50d25a9307660e8e958a165bfa026c045009a110a033c73906b50196085806500cd3a4e10a969c8f53144c2b787a891f723ec4d64027804e01ea5f9c545112d294605180a70a9a4282032c06502150fbe1c58bf280a70f4c02941d983b215e21eac3d507dd29260d9970a8dab1b54ad84053805a176402996a92e89256e52487e7891a256a239c47314b1107608e841d0fcd2926524848b14a13a262ea842123a9292652c849114913a1e395874a9d0314b4a544cc9ae4e33242438cd89cfb121c52b4cf199e231f273ac84908d939c60c1806d2af23192543c9d3158201dc5434e6f80f2278a1d1c187074539a655e806d156539965228c8f0e063292731c8e711ca19ea72bd4dd0621393e47f867a918f2d444638b609c6b2ce4c6a8b349c5b4dbc5154c99a54e3262715cac300da2b2a70dc9df00da275a6f2c9ed13ea187c4f943f582da14b41fa4b5396a62d8c1c88b4c9bbf3b942bc4ddd807655526ecc36d146d375e5978dd7190137466e88c649baf0db46234dd398ca2c9c6e8c36d187d10f615d901a875f4c1421e8441008e0ebc2da82a093ff406c80a82b9204d1f46624808516451dfe4ff877f05561f426e7d759166d37366248c47187a310417e84f89b970144813471380ea14dca3693990e25371e18483649b7f0aec7964db9aa2e4c1c02481be900f201c97d47f98e861fe26dbcf5106423e7a6d9d6ff0f2221a2521ca45147a28e45f38a429b632cfc59c8b3517ce2cf26d0c6750eed367e5c589fb00f228e25c5c07500e62e2a60dcc1b1881367620593668e2754f43894d9988be148a5f3c72b17cd365635a8c688b5b1d0c2d64d938e4661f2095c58f0255363e3da94e29b172da417d8b189b0f47bc18f913e9b0316dcb334aad964a2ab45934d4b88f613e630f84f8984f)) (q (ReplayFast.packedGroup 6 0x41c03e87910e56167442597ab0e8e2c9459593ff1f211676bd5821500ca036425c95ed088a0ebca4e94e7163a4e6cb85828d0cc5041e00d87910f0e1f0c03e8cdf1f5a3e9a00dc0650b1208240e686770c1252fc1db836702621f0c3c88787020e01f416d859d013a02549a683112a2e198c00d8059116916763958c2105f20df441d8885204231449dd8c7281a74ecc069819306be16720c9c5590152073410480d327f607ac0c985b08cef082402ec7910f0e3d9c03e4015839a005400b94d6802b0734a6b8efd000e005402e8e98822b14e439581150e2a19da1dec1470b6a0ef23a4c7c1167d1cc614683108e1b120c99445a191961d222bacdb11681115e4c781311e95100e01e9676877b0a8c331439b918e2d421b0c0051e6d08365398085159507d6161860280cb1edc032410f8412142408782f1058a0d8407f87e30485019639887c3188e1f0403240bf9e0e3ca2032c065017e1e443c3807d03ea07a41068dc683eb01f47a881cd041207ac60794bf076e05d40b78ccf10a9019639887c100ca08543e8412d993a32ea032c7c30e6202fc3c787910f0e1f0403e84570b12164409685a30b42084c0f381db03ca63341b28349144e0bf40f889ff0aea0a3c13b88530b1221a4220840f081a15b49828c4b144e2abc0328b3b167e3f1c59c4065944e2abc2228c4316b6100c1ce851d07760ef403286b70e1a0bbc1cd836703ea267a5adc1832a9639922bac57530fe198a4ffc36529ce0a2422283ff13fe38aa2bacdef19fe047468f412d8f861cc405f878f0f221e1c3e0807d08ae162409681e903c2289c2ba8365173e0a0413b8bf700a22d6a5fbd305058615e428a851300d20d425cfc2fd03c21624382c3031ad661fa2bac5471ea504b63e18731017e1e3c3c887870f8201f422b858917ee0d9409682810aea3f94be0457588ae2fdc1b28281144e15d40f581d116b61624028870505523b94361d2a1219e0c9484145758b220f2c9cd85750cea1b0c429cc9b21c62cda361d34d0c064c1415484430b6a57822bad3a3173e374c434810b10a504b603e87870f221e3c2c4812d2f8221440ef86c30cc504b63e180bf0f221e1c03e87310f82115c5fb8d4729ce289cb5e86751b6607ac0e58575088604b26d9c07d0f221cc43e080bf0f861e1c22b8bf71a8e4a441e582a90509351e3e4807c825b374c0964bf78b12151c0c8835303822e5418881df0d2a36ca22bc35f06f22d542a3821308ae1b34761867521cd115e1af860908de084c2a38b5506f20d742c48a2717ee07a40f09433242a02d445a827b0af2036c022930508ae1f94147827708023acc22c84c897ef2d541bc8bf7051e0a0413f82c725ca4392661cdf512fe34ca5fbc37916aa2fd685c8f2f02363a3a5cfd0e71d2e3cdc1678b9e96b7423c87e8325204d27fe6a38c8490a73a145cf8f3681a7034c06b8559041203e47a18e9902825a222cec07d0b1225644288f70817f02fc0e682090b121e443c38d7300f9043e7468f2d021e3f9a0aacbf5263d02fe05f837902aa01f43e087910f1e1cc42d185a1042608540f381e5319a2d6c17e89ff10a60b4416182cf17b606a47828e210d7a1aec924415580fa1f043c8878f06ce1cc45fb859d0c124b6c66181e916b6055476c459d8f221f0403e8bf70f1e1cc42ce9607198607a4be08b5b09723b6686d86751d87326c4258b36998701f43c887310652330a6bfd2931489330e4d782db0296289a5fbc2fd06c342dc194c2c3154504b659b8c5d1afe2b0a05fc3290412263c121851506c23d2c0e685890f1e1e443c3807d181e1cb40ae9305017e1f8c0968aa111691f8e0e681eb0352088c024950c8a133a345fb8f2c86531cc419485a1042607943c787c1319a1f8c65d8caf0a122b325adca45145e14244e947e398862abc3f18509167d2d561b78c4a93ff492c76c811d1f55214e76191f3023a3e12363c2c503510ca62c4878f0f221e1c03e83292f8221440f481df03521b0e982895886531f043c786c70e621f0c361832921a51b0e3618cba8653310c3e8836f062221c4a148aaf062605b43f18b3f20421c5419447e38306552c62446c78e62214c3c7879100fa1b1c3f189fe8d871b0c65747e380fa1e1c3c8878f0b12134c29d92db10a23eb49be97c10c96374c02594ef2dea4952363d1f10fc6490436382bb247e54cc7d149ff8d86310a429c7310f8231221b7c36f10a51c164ff8dcb1a860a3cb7a8704963b330c0d44405ad5a1012429d747163901e65aa8b450c3e214c03c83091605231e5ad88c7292d3e46593884b18c535d663580e7165d2fb61b689e8973f043c7f44a5994b20be45f64adf95be2bca556ca69173e2bd246fc48301cd1cc646f87c30f1e1e443c387c100fa1cc410694bf076e303c0ba81e902de0b6c42ad5db059e088c3314731a7ae1d443988c8110aa5cb4bd58c65155a344e7fe8b6a955b1d444258c8290ab4f5c39882130a8e21540c881c1038e07a41a9869506221f2242ac75119020bec5d4837d107622146418c1903e631da398d3d70c1211bc10987510a8e162468982fb1f225cb4bd584ad0e6206447ee81c102c63fb45828aad16c235d45a8885516953fb6bd5884b06da0df441b942b18da318c9d78c568e630bec5d4873129462ab2398d2f10e613e4617d8fed032207040e381e903be) (q (ReplayFast.packedGroup 6 0x1f142ac8ac5159a1cac23a87c31591007e066808f003601942c8801f0f761d44715890b04120734100803b2b49007e00f83bd0f82019400f8609019a0b8400d85890b221e443c387c3179204b44cb81011afe30fc0658193193201b433a8c8f195a0e447178ddd1f75064e0fb8b3c8203303c080412d80362f243e187870f22007c10980cd00ca16242c8809d012a5f0c17a831107da35fc0968c3f0326326433a98831bea55520c9cb3916762cf42bf81f4803f1f04066808f0036164400f8e2a819b023c00d80cd042a5cb436684b90a8a2b9c10640cd8f6e1f043e1808f00362abc2a3860904264dd4258846f1792312c6e68a42811f067c00d80650b121f0c047878f0f221e1c5e481f1042a5eac0c984d30a7603320c9c21500361f040c987d083ef1d2459a982b1675064e3db819300c907c600d8bc90f6e1f043c38791011e1f0c0cf80650b12164400f8d7f188e214c33a80cb03e2360c6ee8f3683e3168c0f381f083eb10243498428811f067c00d808f042a59cc3c8859d1791023e3e1819f0036019402e87910f0e1f043db8fad011e4d347f18c4703ea310c5ad8c4a83eb1d245a089eb16720e7c59a408f80362f243c880650b46079c2208445260a539c3318311051a06a2037cc1b04f10176104934d0029006e3e080650036023c037821500ba07d43048097028e04f43c8856100f907d63db8af710962a0202ec7b700ca023c098806f042a006c02e8af680df1f04037801b0f6e320a037c7b700ca006c3e1808f03ea01bc425819f2f562c9430f8b191b1651c4599883d18ca505467641f583ea1f043db8cee83eb212c3c6806f842a01bc0e6845706ce0dfc41d939903423bac0b1817f03d604a496a408f8f6e1f0c00d806500de164404785470c12084c2378273075a1e3c3c887c100fa4f5c5ef83f718ca07d42528d1300da320a0facc650cea2f7c237806f099202740fa81f7042d0fde9a6937507ee07dc6ec8a6b145e3ef452941f788d207dc0718c6e88d31a3c38687f7107a60721fbcb4d16ba2dac5b185350c3e1c542d043ad8f86006c6404273811e0eb4139830507d909ce04787c3003609cc60243ad811e1f0c00d8a1904e72f7c1f641f594320c44a8b81f5140d085e58c83112a2e2c240fac22d2271034e0f4932a811f1f0404787c3003601f464080d31666337a069c01b09ee2bda047c7c1003f082403280152f8602a43c78787003e1f8a00dc0650b121e5c00d81f501a61f0c48282730c12025c0478083028e04f43c887870f8201f467d88c92a2e198c234822706f2085c96681b30b4d09ce3e180d30036019403787c100fa31fc17d8b311e822af2069c1f500ca04c43e080d28263182409883b681a71e5c0fa85590152073403287910f0e1f0c06941f5803601942c487910f0e1f0c3e0807d0cee0eb42a3860904260fb4139831124560a34049808903ea07a40f097fd116907d667d81f504fe089c98282c5058e359c96685b084e733ec33b879707ee0de413981e10e0909ce33b8cfb07ee09cc0ef84250ac3545c3e44273869207ac0d985a70cc6088ca8b82730ac2027404488650992104c2bc45a7a60a0b544b243f79bd211a401d83f688d348047c38855057a0ad40e89131235a00fcc0543eda97e0edc16794bf076e0b6c3c38c0f039a18243c8878f00ca16241f6803b03d222d40348d4d1bc60c8c6fc43ed839a084c03e81eb0cc6088ca8b8561013a04021d6c01b0f861f0403e86770f0e1e440328589075a07940ef87050e6235ca00fc03d0b1200542a197c3269a169c1f683e726fa05f41e5801f09b25a5474d85bd0b8a4ecc3a243ad80361f0c3e0807d0cee1e1c3c880650b1217ec1d687e32f863f8c67d80a72a761fcc915828d0c060b0c86943ad80361f0c3e0807d0cee1e1c3c880650b12168c0f3820903b633ec32883ad10aa1dd498282db05ba11a242acde91f0e48042bc82b5260a46b22fdc01b0f861f0403e86770f0e1e4403285890bf61f8c67d87f306220a3419490d28fe71c140f090b70f920a1c1d647e38b12073400a81eb269a00ec059c0dd2aaa02cc28a92d48bf7006c3e187c100fa19dc3c3879100ca16242d181e70412076c67d85fb0ca30c44915828d03524c141618e110af117ee67d83ad0ca217ec3bac663050e26ba2fdd30505b60b742fd85788ca30eb4328828723e119de50b82f914cd17ee6f78c6d1a8211246fb43ad86ca0eb4a8b91f70bf63e12328c27f0eea4c142bc897f1bd116c66bb85788ac300f411195170ac202244d54561a9ce59f4221442583220d4c0e141f7860a041e5db8380803701942c487470036041c30483bd03ee5eac4258097011e020c2618147027a194458289050f221e1c03e95170cc6089c98292cd0af2330c69882bb1be10ef63c793d683ef041c00d80650b221f0c03e83bd084a1574036836d18ba07dc17d8a588abb1cac5928b2727fe2caa212c60908de084c2c8809d2f86553c212806d06da31740fbc37d03ee20ea212cb29164e2cbc2128af8877b01f43e187870f22041c304846f0426006c7f184b1077a15745148a2d17ce28ca2aec36d0e564d2c1bf85610aba20dc41d88bb1aea22149dd8c4e877b27a45928b29165e0be46a5410780ca162408382152f561e3c3c8878700fa16c4269853b1f5a033636d92db019a1fcc1de45b18036) (ReplayFast.packedGroup 6 0x7947ab97c10f261e247ea895905664c147c0401587ba5a7c0868b3b0f9608242a18015312a3222047c05b187d01fe38987f5017501be03f8abd00fe016c00d807d05f201bc63180cb190633ec1bd8837107a1fdc04780bb02622d2a05dc0752749023ea1398d5066231fa03fc05b003601fc03e85911cd229c4037c2f90f9601bc28787f7048620f49e0407f80fa0be429c805b003616242c88e71070a20e441e88590fee01bc03f95492dda14ec36d846f03ce076c0f297c12f6a1c3c3c4838f1d0e2564632930501963e047ab82b3084d01fe02d820d1fc23192037c10d17d61f2c104846f0a1e090c96a80df05b62f82032c19107ca0d3202dc01b2e62006c749805a80bb0db461b902080b7016c513805b13a2006c02e8545268607943e583cd00b613b403e8a2f0a5a28cc17d8065280e0d9c0fa801b0a8a1f2c47480ba80cb28bc51b8f6313d1017602d89d100b628d402d805d0ef207c451784d100de019400d92b700fe023c45b8c38811f27b44f78de50b060ed44178c2680ff1de40f88a2f0a5a01f400d92b7096e5994448868730b6079c28684450e1e603c98d83670e42283c2818fc880df09f402ec05b00ba28d451b981f13d1017602d801b256e16245f587cb0412073425b85070a1e07f496a805d025a0b6c167807d05f60c0a02ec01b0f9614ec5348a671842285202dc05d00b62aba02ec05b00364adc03f806f17460174411808f019a040448980ba8203501c1b38735060a006c3d793c6819b208c47f80bb8a8a1cd400d87790e2257449a081db144201bc0548589281619cc3ca84d70259023e0808a7080bb01fc00d92b700b601bc5d186b9011e0c0402e80cd15622ad405d8abc819b1ae4754959b24a5023e03f801b256e016c0378ba3060a041c04780cd0203040455a40cd819a29e2083c07d00fe0c1400d858917d61f2c10481cd0a0e143c0fe812d25aa0b6c16783028203113c55f408f811e2b4205dc0bb0c3e0c141da80e30fb21a34abd8aa6819b2a0427c8a7e811f2b6c2278a7480ff01fc02d8abb0036080202ec77900de02a403e801b0b122fac3e581cd00ba118c283805706be04b4218810e80ff016c00d807f00fa023c1e68aba811f2aec1208abd157e14d47b9407f80364adc558406f80361624083405b811e016c03f801b256e0334510854508de127c9a181e509da2f2417e8c3d00de04043818c4082031cd403a80a9167224ac59d816d28160402037c0751646310435c806e819b006c2c480cd020f127c20596ff0b56141c0f381db2a3221a2066c07f00b62f2417e808f0d72006c95b80cd020e0c0462480750c3e3bbc90b80a7051a494a083c4950d72041c6e68192820f2cfc59c839f1681033600d92b71879023e00d87cb0a1e073410481fd03f6017402d807f011e01d45e482cf0229023e00d87cb0a1e073410481fd0a8a14ec5f5849f00b601fc95b8c8f190e322404783771921016e08380cd00fe06ac00d854526860794510846f083213b403e827300ea14dc182981d042e20ec41e850103020614a36939900b61fdc1ed81a1070e00dc51f81270c3a05b405683971266592a0d5c01b020e1514510849f015211bc066807f060a4adc0d587350ef25744a03868d06ce0e0441b883d282a1b2c13c87af189d09e6496940a8357006c510849f256e3164592844f189d041e0d580cd00fe007c08382172aa22c82083c01f092a01d400d8107190509ce0c1821780ea14dca3498ac820f0c1467d8381020e20dc06f83311d2a4b5a00fc0750a6e007a0d5c1ab019a01fc00d92b7315a20ec44293990ef207c410b8c5718a214e4a54421796962aa45a241f180361624aa496ed0a76076c0f28959085a13aa0d5c0cd00fe0c1400d92b7164a04c662c93ed18ad033603f801b0f96143c0e6820903fa2fa40fd407f80364adc09880cd042e01fc6468b3d03e2019600d806480ff085c098807f0036288424f92b718aa2cbc3818c6a80ff006c2c481ab00fe5bb429d81db03ca13acbe0842d0f12256203fc131042e006c95b8c7f00fa0be41c2883b110a4e6462a8075103e01fc28197e516bd06ae10b80cd0262006c95b85a52a92143462a807518fe603c03e836705f201fc0d5421780360334100c653112106ae5a48b5f00ea05b447140cd80360334510849f08de0f3409892b71bae06ac6468b3d03e31c0c65141ab9aea4d1a066c131019a006c95b81ab19de2da465c8aad00fe2f7c60241ab82620334623807d18fe0be49f68b2e819b006c06692b703e206ac00d92b7096e59940f395490d0e01f422283af05f2539c58e889906160d920f8c1f1003659940f384b72a924adc343807d088a22b41d794e70f2a198caf4830b2ad2367c75141f180364adc25b966503ce0334aa48201041a1a1c03e844529ce07c4636420d9eda0be403e4201964a607c62b41ab835632420fbcba916a907d69e494a883e311f42a941ab9682064e3818ca68263006c1048beb0f96143c0e681fb03fa141c2c4807d05b6014487f812d885e546208ac2fd1d99040629b87690c325134a1881a0819b006cb7f850b19f9023e349811480cb1ad460e401f892a62b40d5861f09fe20ea00dc7c1003e5eac06680650036023c0808609095a130c09887510aea212c62441018f825eac5608ac3042a16447158acb08ae15641b38ac5076a)))) (q (q (ReplayFast.packedGroup 6 0x20434686190c4a3ba437c830b139902ee00f807d002a1de400d973100b602ec0798a212682501cae8846f03b60d9c1a48101021e039c35a89130cf5043e6198e4e8203244433d40f3802a016c619801b2e6216440798ab30202041e53f8a7b14ea60ac53e40f380fa005402d8c3300365cc42c88efb03ce2acc06580f3020301b455e40f394fe29ec53e87150cea3f6c3c98fd48177007c03e801500b6006cb988ebb284e4de45598ab1156e1224065852907222af455a80798e2a4b1200fc07d002a016c3bc801b003e03cc096810700f22fcc9a081db069202ec08740798036016c00a807d025a041c2c88079020201b463a410183064cdc0808c56817704c4517407980360054096830100b601f40838c33017628bc5b08b4516be5ddc29c861f05f619d403c92168177006c02d8015186601f4096810702da14b43bc85890176085444b97770b5662d4092850708de0d9c34696f500a2060441c87fd10c60dec0d282fb0a0253445ac41818afe21649638f7d0735041e6198c6114560bec5f98106825b005402d8c33003652cc75d8a2f14564de43bc812d02630404514412d89a227d44f789ed0e2a3df42c183b510b621cc0ce868d317e279a079c01f00fa005402d8c330ef2006c2c897ab0a86509cc6a8a2f0b4a02a451982fb01e61cd4a0395d10e220d9c36a87950e1e21d4087cc3311d219ea079ca2f020e02ec0368a3481775a7c4fa401f80fa005402d801b021a043c00f8a212ba24de445c401f85f230cc0968107003e060c0c98c5118e603cc63a401f817604c45b0801f168904b617c8ebb025a06040c1819318a21c0c6334193867a4cdc62b41819d7604b45958131867a2d2c99b8f7d030e21ec58f884127825392096cc5d164e05b462683d918b5043e03e80150ef2016c00d8543284e63542d2846f021e1cd4a0395d10e220d9cad887950e1e04b409880e710ea319a098d40706ce02a403e82f918660dec41c92c707ea24d433d412da80e0d9c62e8875015230cc498867a821f01f402d801b2e62005461982f9020e032c77d81e72b363ec2083cc5d0a5a041c0c18fc8820f14b45a8871502da3f4205dcb49067a2d7a03bc28d0ee101be1c8857f020d005600a85450036225c00a8545003601bc9a097310f96076c0f281e700fa13b403b8131159a291c65780cb02da02ec1bc8b551e3102ee03e8a47019600542768caf159a04b465c80bb0aa2029c0874131946e00549a081e509da01f40f3854500361f2cb9880cb18ee04c45d483791e3205b455f4131802a4d0400d97310a8a1f2c0f284ed00fa31dc06581e703b6548402d8131002a1ce403e80cb00365cc4237854500b616240c08af50cea061418894dd06aa2b6c660876c8303005439c807d05f2032c2a2801b00b6060418894dd06aa252c62c877100ea0e44bb18e608303032c0b68f1482631ce4a908545284e12ac2a8894b18b2096c0538e610f422d4c1c8870319c101de00a934103ca079c0ed854500361f2cb98806f00ee289c00a84ed145e15fc03e952108de151402d801b0b122fb40988a330cea0bec1c08839107a2164a0a86d10c3206041bc8e2920d6499c3c9951924d6101c1ef41818e721da43b8879306aa0c4490e413197da13b4517807d284e06041bc813113a22fb40b68a2907224192098cc3102610606a13855113a228a427081011cdd01de03e80152682079c0f281db0a8a006c3e5973100de016c065807703021ae433a812d06de0de478c8fb30f265a5c7da831906463e62096c07d0cea1ae4065854500b6006c2c48739025a061617e86b90196620c68f865f143d060606584ed03020dbc1bc8f19188605b45574181819613b4a9085450e7202ec4a58181191a32ac564839102da3c6a0c0c4ab0aa2029c0c08ac71676322408a8c9e83032abc087c16d1716394203bc07d00de032c00a934103ca079c2a2801b0f965cc403b8ba9021d04c6ae483a904fd01de03e82f9019600542a2805b00361ce403b86b90cea3e54096cfd506221e4c65f407780fa032c2769521025a01dc6398551043501de2a2873912960be4065807715760cf462a40778e7211bc2a284ab0aa2029c0988ab10a520e447c48e610de601dc3b48719151904c60b6833d1ca201cc5bd412d80fa0be406584ed284e53741888f1518e605b455d41279c6639142108d3a81cf038c07387f101960f5a080c5370201045603a80e3089a310a087c3791f6d01be02d801b00de5cc4559406f802a4d042a2805b00361f2c0f284ed18ba319461f8f63164d005600d805b00de5cc400a97ab277e5ddc10a8c2f0b5611bc03e810f18ca2bdc6758ce519ae33bc0b68da0821f31d463197ab0afe04545798ae9021e2b6208acc6302da31fc33a8115104210246364115af56315a087c3910d2619d4083c3b510ad005600a806f146904062bf816d072251eca54406f802a016c00d806f02025eac9df8c2f109615746328d1316d10406b9885911c360404b768e2d13d104065178a3702da1c5439592cb145501be00d87cb0412073428781fb01f201ba066c2fb218d01be00d87cb0a86016c29d9731002a28dc3958a2f145601bc9ff89d480df6164517401580365cc40378c4900de005455740bba84e311a047c543284e1f2c655824b16790056037801b0b12023c5e480cb002a5bb442881e703b6) (q (ReplayFast.packedGroup 6 0x1bdc770844082e31d0c0c883a0828b0d4c3a18191049e0d342df854131121094109802b0a8216fc1a987430322093c1a6988927aa109427685ad059e0b4418594a10062134c0b884cd0f26079c3e3924f233a49647d8925b0232401a018c1910b86170476b402ba7ae064426985410e8600ac29183c30c1e184c305941700620d4c1e8801502e2170c006878f0f261be40a2913f243e465c90b921d04ba1aec5d98baf174211e440284cd242105160c884d30a821d0c01585230c1e1e3c018860b0f260d4c2e185c11dae1be45ca402b80620d4c1e885fd065605143c78793030a00ac3038e471bfe36f46e48e490bc21afc32b82b904b219e445593168057391c6ff8dbd1b9238fc2ea82b9005634340db8d90830b18443068184828b00c41a983d106ae4f5411781b3028a1e446c841458bfa0cac1298d611aca33cc6c48ddb0bca00aa018c2530a82134c0c881710e8616fc2de800d069a622418e93d5038a4fcc00c8793060e163c2b3976d028a5ccc54f82a908520bac3038030828b150404c8145080d0c1e3a181910b7e0d34c4493d50f121e3c2a084eb09a616f400694170c161e64183843509a62a7c151812300610e86129834c830b145c3a1948c82f32cdc04d8c9a816314c43a5400d82f24f543c987890f1e00540c284ed0742134c0c8854107be0d4c05888b10e3630ec350800f001a002476b81db12b210bc2e886670822131c37b821b06222e5490840b182f24f542a096db2d920e8435084310b7a1e3c3c9858b0ad6162400488250552131c21480b11c7110c60c883df06a605e40c284ed0742193c00693d50e36003c2e8858b0ad616242a096db2d921a843c78793104a131c21886690dee0c445ca8dfe88635d742148b6f1c7d10be2de8171082d10a668e8d96884f37846de441d9b7a5dac69e4005800a3c8a204c3212109101e220830687ef10f478643df8a820f7a1fac2b523750fbe1cc84b307f90fb684a90ff057a3cf21f2d18525120af47ed43df82f2339a1eec7390322201c32c8bfa87b711bc469821a87b303f468543d787124e0c05443d5842e256c5278e7d14c50936319824c87a3150411b96db30ce139a1e6c49d1b39085e3f3821719a2122466e43bd8c661a121dace4b1c6613746ad40898112300217ac54d05ea1dac3b6976516f90b86170940c875f15f42bd8c5c875b05b430d43a988a631b21d3cc7b0c762cb21cfcef909f90e6e8d1826324f10e5e9018edd02363eda1c3cef71dc61374741437b90ee22321bbc0a901fa0c021b7cec526020cc40e243498e262232198c01309350c062dc83ee85eb626452881be83eb153434e87350d4e500c0fa876884f30d5c39c893e83ab082c13c81d485c31d4ca24427d8b261244311882a84f306342c781d329ee07ec18c80fb0b7e1c240d5427389523522135c0a912e23b3c4ba425b8d820f52125c7b51dd1090e1e8841c81172374045424186b2231210dccbd08e1085e086895080a709ac02941858e460612106c35715a508262e787b884031dec32a41f58c5a21720f8c7bf0fd1022e350808a8357136432e41a786a621c2078c7bf01e106961308a048053098c014419d821202a4aed41938a7a537a0c2c3a709e1043e1b6810e8303121451c410786da041a098d51d2a3e229407e86ab012e4c1477382ea825b2d0404d8cba824b1c8444396f882472264508886e822b3e0415e912a821f0e04083c8370ac64bb49ab85570aaa5e62080cab525722ac2079c3852f8a28ba073c57b17c902ee88691a1057a3d82047c1e70cc5020629f876880ff01d4a08407d85f2293203cc493091a321202dc70f27ae31c200fc05121fd006e7d891fd0576496200ac01b2e6200542c4877900fa02ec00f807d002a1de400d805b00f201fc9a081db03ce0d240408bf311e219ea040c07d00fe3ad43bc85450e6a0d242c48081030a311a040c99b0cf501fe619973100fe2b0c5398acb15922b1c38a808113a60854bd59777024a2b043588ac4810319d4b9880cb091e586456098d501e62b1203fcc3300fe023c040818301ce0f745228cad191e32dcbbb816d090e19d43bb8ca481cf5eac5179337148902064f58b3d167e2cecbd597770e2a2cd459c861f0101023e6198a3b166e326c62e97ab0b0e060c0b68715190a069c39785c880ff30cc0868c3f0196039c04783dd195a323c79c8cb702da0e4417e807e811f150cc6a85a508de023c65280f3196d023e2a185a508de63540c1808f01e64cdc64f40f385fa032c07184090246217c3f885571175039e0658b3d167e2cec24786750a7205b438a95132c32102471a4079803e01f400a805b1866006cb98859129663aeca13937901ce2b0c4e98acb15822b1456380cb0a5612241c8807881cf35fc07380cb01e604046528115191d04060c1844b266e1c0c64f40f381ce2ce459a8b3f1676373c23b853700f1039e59b8c850e06324a00fc07d002a1de400d97310b12007c05dd6ed0a76218436d81db03ce1e4c38f8959260a5544037c35f0351007e03e801500365cc402d801f0176039c0378bf31cc501be61997310b2203cc0808107042a5eacbbb85ab024a11bc3468adf0cea01b45778ad900de2ba2083c06d13bd04064e597ab020d03ce5708a771096275a073d73129663aeca138a2f13aa239c4eb88e513b21ef44ef871510b6) (ReplayFast.packedGroup 6 0xe3426a866305bf076ca8c4253830e02a400785c70b72119c23282df05a61aac03f93210d16198a0c3c0a90b165dfc2e580210636061c46e818704a602a426a81e10f1250ba129c00f002e008455281e703d216e4007932100fe1a6c1ac8311172a094a12cd12d227a0c8c8194253974e42d4191901a849f23ec17e82fb11e507e6b2289808337003c01085cf033a0eda0c3c01d001e03720c2c3af0b31051647b8a2f11f2578c47a412b8d561192076ceb5069101fe03f8bc8810f0844a76407f81da01fc5ec8bbb010e21e45eb408781da2eec27a812b17a24a7444a8841010e4c641c2836704a652fca008b0c825703b4043807f1d620e244bd8bd9128e2eec0c88ed70676282a076c08709ea03b4293853117a225ec5eb40ed8656021c03f84f5272203b45e8929d263222341b38885297e07e40c240ed89ea4e441958087153e4f5c0bb8b0d186a08140b8408780fe13d41a58bc9153204ac0a28341049e021c5ec894717ae51642508bd106ce066c0768186810f093c5e48a99025605141a0834b00fe13d45e38bc5128a51645e88087112a21041bf838506ce066c0768bc31411021e27a8a9902560d2c5e2945917a2134c03f8bc70ef2251412781cd0a66165c2cd857d177e50bc5e0848108f228240438bbc849f2f2454c812b161a051627a84e5177504ae27a8a990a66096418a87410256282c1df937717a904ae12c84f5153214cc2cd83150ef204ac3a0858d0b2e15f494e8bd10696051458883071236093a0a2c14509e90c1e23784f5060e11e4589412b8b1a13d494e8bd109a60734614937f256a0dd40cc957d12b20794095840b2d96296c50a880914190c5603f8bd884b301fc5ec8bc9112a21041bf83670ef21d043d587b517aa2f2444a884106fe0d9c1c2834b09ea60841c7814526fe1d043bc87ab0f1e156c2c68a99069613d458b892328b22f44269825927a65bd43398b0f30ae4e2418a965d07b10e3e5e48895108262b4505434b979201fc5ec87b309ea16343bc8735280e57441b3931917a2134c38f84ed2e4614fc282879502f6077c3b49519086656c4320960a81db081c076434987b2052a1a0c07f12be5e2449240998422152c04c983c86772f5c3bc8bc9067656bc5ea433b89ea14c424b83bf02d6223c1b394150ab61a34961862116d90c1e491892516224f44587425989ea4f4ca048b0e84a7282c03f8bd929120c144538bd4830f061c27a8a0b17aa2f5c497929728b22f2c446819317a1093e27a8923162a021c4048b0e83af061ca52407f80fe13d45e481b9820e075a0b8c78f09e5059e2998075092620c4446888528da4e64a08962e80ff01fc5864145a8022f5a03fc07f040e059a03fc07f039a163c0a28bd1153208142a093d702ee05c203fc4f50a6605145e88bc903721cac129836706d6282c4a489471776066419f9035179e041407f84810b362234442946d27324a8c03f870f049d094e0dc8bc9152213d2127d861179506e65eb814517a213d4b91871f09da0e3c0b18a0b0372093c5e58b6d073201cc5e6857d0c35093e27a8bcb1a0e0e645dd889f179906e62498349106103b634180ec82e31e24ad54145828a05c427a8b0d039a094c1278bd7028a2c340e6817109ea149ca5e836703720c1a127c4f5028a05c458681cd049e094e54c86372b262eea127c145161a07344a3894909ea149c2bd8597112a21040b88bc90f2e52f41b383411416039c5ea83e104a505160b884f50a4e15ec2cb94e1111a4e641278bbb04b21efc0a28a99265613ec5fd425997aa096427a8bc90af6251c29394e11776093c3d2868d0b2e22241f980df1ace22349cc836d028a039c54c8a0b06ae35f212cc4f51792149c2bd85971112093c1f980df111a4e64083836d02e20e045f282f13042282c0a2814b012e2a62127c4f50a4e15ec2cb888d110a0c1c5eb4171979213d4293857b0b2e2224127817104b20cec04d836d0f4a0fcc3468bd701be359c27a821106ae0b8c2a693ab1416039c5ea433b849e081458643078e564f9212cc24f040a2c3427a85270af6165c44592c70e1e2e140b1824f02e20644108888917920db43d283f30d1a037c6b3825906ae0b8c2a681c51416039c5ea82790f7e0d2c542836f13c9096627a809b17ad06160c28b0a82e3093c10284f50a4e15ec0b88bba849f2a6412784f50c6e2eea127c4f5049e149c2bd8597111a4e645868e811531093e103824f1531094ea448382849f13d4293857b0b2e22349cc816d290a22f40d08bd714161c3c03a96552c8d08be0b696a283e7149c2bd8597111a4e64740418583e62c5a0b8d4e116190516740880d288e2f42018c4810a662b8ca6c402b82e2051401883bb0b7e17042de85c307e200ac3a185b3045e0614370948c845f1d0c36b948c830b1a9437b41718b7e00ac01883bb028a17042de85c307e21d0c36f948c828b00c401585c30b8200340bb877310020c42018c171028a00c401585bf001a0c441298eb1063a582c19894b503ce06120b8c1910e864d3c0a280310056003418881712c163ac20b8c02b00620b0c006854102e205dc75893d703c2600c0f3878f0f1210e4ad5801f142638e20b8c171067606162e185bf0b6600ac0a2803106221a943a185c1001a06442a084d31d624f5cc01878f0f120614379842d0c2e145c1e18eac830b))) (q (ReplayFast.packedGroup 6 0x8a41ba819906a104ae331807e81f7048c03f40ed8f4e1ca2054c0151305028641d9399106e4d5c9769473087650fa00bc211002d01d62c6877909a61c7c43f94390cbe13a2036c211001e4f2a010c00f0a9a35f40c781bf26be07aa00bc54d10f2005c00ec00f2ba21cd43d9877926e6502c10087952e3a19ca00bc00f2ba2501c39a87b30ef21534aeb81f50ff6502c17286b30f2a1da4b8e8bf925f2597c369400f92da04dc00b800f130a1b3c00e897500da24a200ec017071214ec3c1979c801f00742c881370142171c2dc88ef07ae50044949789040e0824007401d826e005c0548389071a0074387802100ea25c49698163309a15f44ba826b2cb20f3424e92bd13120b4c21f8305033501d609b883106f624ba010c01707123ac4484401d802e0e247588909002e0e242788163109e25c4418807528d5005e054801d002e12ac0954017825e26544b68021003a164400b80a101522634477898900da0c144ba93ed093e1824484402181f624a200ec0fb125204bc4ca896d002e04bc054838906da008400e9659131201fc17d810f1309007607d801d01d9008605080a9071a0e2c237846708ca5a1435582d30f8e480c127807e803b25b44c081850f4a222434681a107e5005e1eb80fb0142005c10a80ed131a5004494401781520e34a8f83d7025e02842e385b9120a003e3e3868b001e008400e801700fe5dd400f40fb814202a4007838d00420e2c00e85b9002e05141eb80fb040e11b43e683b72b1e05fc03f97752b620d7c990864a82ff02a41c6838b021239d20a2cc0f028a1e1c00e800f01ba0734054858b071a1354a8c801700420074007977500fe303c2e585b90f120c7499091190e020c841f24145981e02a40a288eb093e1e145f54145825e0e240549659028a005c010801d001e5dd403f81cd0142162c1c684d50f8e54640f3801e828b02a40e6858b071a1354a8c8630825f173c1bb80152f121de409787b50b9e26140a28301117e24a44b6898911de200c4b14145825e1ed403f824f002e008400e800f2eea1de40a280a90b1613541c694a6828b1e44181412f8ef202a42c584d5071a15e41c4812f2cb24e0c03f824f028a076c86341458152173c35a8ecb060104be097813781422632097d78912520054bc480ed0a620ebc3bc80a90b1613541c685790396173c35a830108ca53d406f846f06ce4d842ca40ed8142236c4e440a187125c8c09b80ed025e02841eb814518ba27144d9852f04a504be0c380a101520e241c6838b095254d409785e681db03b409bc17f130903b626d81f9045e1a34050818705e20f5c0a2857b01da26c44de827d0612250a076c52709b607e40ec838d01420e2c05481872e120bc41eb8145001e00842e78253136e5c0c5ee83912bc62254420813708ce05240a3816d123a0df41db80ed1bad04de0c380a1071204dc09990ec83f3061c05083d70152003c1c681f884a708bc346818705e25b84245825283b308bc346818705e202841eb817f028a26b44d4899d0916076448685332dc2094e4479415300e01fa117c1870142119409b8d6683f31524a9a812f176907662e5817f0b7202841eb899d135202a40c3858b0712003c010977f1d620c6c60389a51332271caf18833064a0c8c8a28d712449061e05083d702fe02a42c58389001e172c010801d002e061c4d4899d03b22434bbf82111d620c6c60389a51332271caf1883302c60c9419195d7192a45120ecc17f030e02841eb899d135202a41c4838d2f965c8c4cc87eb1349061e0c380a107ae051400785c7004200742dc801700fe1a2c99097751535061e2e7800f014200841ec846708de02a41c5838d08da1a341bb97cb040e08440bf81871232240448782a5123d061e0bf8985125207e44ca417f920a02820a2c4af014305fc46e817f05be02840c389b5028a26ec0ec833d0d3d061e0bf89db01510516050817f0152276c47c40a182fe02a40a280a10d4e23f2050c14502fe23740c3800f002e0b7c05081d901520e24b9186a70f7e26fc49e89b8828b05fc05483892cb20e24b91859102fe0b7c0ec822f028a28ba117c1d90a660ebc2cb888d273205fc16f8253136208bc62e425384a605fc1838209126d0c1e0ec8591030e003c00b817f05be02841c4830700ea0e44748820904310c1e0bf897105bf02a41c48cca84a707644b681f98a660db41e48dc311c21e7434684651ace11bc06f89550b3507660c389088343037c6b3414582da05120bfc581030e003c2e580210b720054990867d02fe23cc48689ad134a26a4721849702da58d44d0888d0e1e4e640eb9655063a259c4a083550d3505fe00a858100fe093c0c380a90b1613541c581f903b224644e18e4302da12f41c2945312d220ec0bf87392732148c0d0854900ea26d20ecc581030e01fc1278253123a07644e24253830e01fc127858103f2094c48b857b0d59094e0c3807f049e16040fc8be3252d07e600a8a2f11ce23e40ecc57b0a5a4e542cb419b8152162c1c684d5092e42f4908878503b1061e0cd80a90b165dfc0c3934107125c8c1d2899512c624a40fc8984830f08140c382530c6202a42c5838d09aa0b7a129c1870152162cbbf8253001e171c010801d0b72005c03f93212eea0c1c75a81f706f209fc376868a860f005c010801d001e5dd403f80a90b16) (q (ReplayFast.packedGroup 6 0x5d941a58e57024910ce63c897b075e00c43c98c8117f63054639852729c22cbc1098160838701fc5fd8793038510c69b98ec517f506161068185058622720e1c73906ae06445fd932b01c23b140f4963b041a0d3433082d50cc505862a6858f039a0634a5e832f076e03fc082838f0386033c0e081eb06b21a6402c80230eae05843b4873312410f767dc83d31f850b6e46082ee83bb307c17440e18a9a06441ab932b2faa03820cec19d084903869f783dc81672cf40318639165d0256191914080c702545b48205002a018c3e3409583ba1e5c00a87c7165e018e2a687470b1e0734a5f818d076e514407f82db020a0b941678031071e033c99881eb0f0e070407080950f221e3c3b1823300b201fc0598b9504f61dfc8fc88b508320c9489d9137226644d401b806283bb1e5c108820513e6077444a884100fe375cbdd4213840a2cba0eec797042608145b287c7253a25ec5af407191a201c442240438086077421b9554885f39b47e08f6b043a3f3a1bbc2372dde08cc1bb442d80a2423a126c69b1b4a532a0c2c69b0f2606a20bfc18502fd0266126814f09461ada007c00f01310f6e00783da883f003c20f41d5801e0752125c00f049510960078e988847003c6c940f1801e03c2203c00f272d07c600781f0880b003c2d743f3801e51921f8c00f0c69083e007820e87cb003c2f843e3801e30b21f0c00f2a190f7e0078d7c87af003c6bd43d1801e518a0e4c00f03910f360078ed68793003c40b43c3801e5c3a1e0c00f0c7d0efe00795d28777003ca0543ab801e0f821d0c00f27550e4e007946e8723003c9f3438f801e4d121c6c00f264d0e2e00792cc8713003c952437b801e1742011c00f004504564618701056604520e3c5070a2a071a1bbd5812ff1059e0b396fa86eb108c6458ca108f632c21a5c4cf07aa493a1a4d01f21be0c948424341a03e13bc842433d9b4638741908e00867715343b7432d9bd64eb46a643159b7a34f415b8dfe860f3f6c7e084dd1e410c160558dfd055a34ea180d18505623f6a171ce2104ea0ba216fc0691bbd0a96375915884fb36fc85b426b9cda0aec7664253a0be48a41919256849f47ac7cf82ad237908be16b814a84530f8c2f64227ad565fd2112cde71a4d059e0b382bd24360adc0b342158ad607aa104c80b0403257468c41f983f240c20ecc1d9225107e681e82b51e1d07668bf82b51ea906860f287c8832f065c0f4819b23ee0af47c2419b856e25e20cbc9fd1139064e6cd897f1a2d061615b82bd24360c848f5417f82ce36dc19082b91f05059e7e982b91f2504be98280b703c222ba07cc12f01f2059c23b848119b9059e780812f94ba04bc23f848314ad04be52e8a55092e336207ccce308e6123466d40dba30e0aec7ac40cda35e3dd205fd195240e087490940bb855e0ad47c5406fa38e496415a8fb0808f003ca5f8031039a042407f858f2b2a5ab4202929b032e0c5c28785150a4204bc0378201008e02ec32f8793019902eeb569595062e011c00f807e808f003c2c780ff021203e40e694bf2b2a00c4202819725361454097806f0e8e147c287807f002a1efc3c8878f02ce0d6c3b18257008e07ac024803d009609fc88c866307820b2c42484cd170202fc5258d45000602ecb9e832d0c0a206c60a88831e4e1aeca4f862a808f036c023803b09961004525817e82cf2a840b3417f80a243d20b3c1eb0092180a037c07f06be01bc0b38791154501be03f96b10f26105c06d806e82cf15cc03f87950cbe471c20b84370d1207ac7d88edf05624562097d29b0a42145428794bf00fe07342c7872d2a321df43bd87890f0e03341af806f00864974916832320c501be0f5804900dd03360078031284502c698282db310e1cb2018c03112d502a6859909505623cf2018c0a9032605fc018898b25765214395892712fa01fc0c281e5040e23b40b382f912de60e4058403182fe064c0cf8031132256bc1af812f019905fe0c980a9033e00c411182290f7e05fc776897d02da416481f83211179064e0c98927033602a448394bf12f60d9c98c897c8337262c0c980310336517c493419b8152064c4938907132204a439593f912f9064e054819302fe088c114890713164f5c0bb809b02e1064e05485cd044616ec11481930e4a25f44c58715279a026c95090ce8327241c4be82e30a4e4e444b0417f80621efc38f84ed03ca05fa0c3c19106a106161138051030a1e4c3c7801e830b088c114817f0f2243f48478321219905fe111822902d742548688321220503361118229175500c601880cd015226440dc89268063261c06680a9132200c44b08bf1120e0edc09480df021225f41d98976806303344c881cd130e02a40188ec7120d00c60cc83ab06e20cfc476903512ee037c3498030828b2f8c1df4129840a0edc0e6818d0b1e134c2a08eb127ae05dc0f58789038204a413d412f8446058c0f290e10f1e0e4a066c145015203343bc8797130e05fc493812f02d61f14476416b8e5e14c40b583bf06ce4ee444694bf12de064c483417fa80223b40b5880306ce25842ad868d0d6a114c4bb4145819a261c3cb80a912fa15ec0a289272b8e04ba0a2d4010d5a23b2066c0cd131501d63d984ed03be01d2066c7b30ef21fec113822300fe048c0f380cd130d04de1318e9c825f26444b08741044a) (ReplayFast.packedGroup 6 0x31e438a989f21be0d4c5c1405d802a01fc03a8c7d014231eca518a3105f2016e02e805b2715028600a807501c6304c99581e9255a0d5c39c807f014231e40e1878f0f220cecbb280e517060cbc0d340e586ae0bdc4c981a881434cac0f481df06ae153403f80310f7e2204078825105ea19fc3be8e250b4e045203ac11701c607b4018801501ea2ae46098c7900fe0beca38883b107a4e64a0a8e8118e201d41b398a7280e1de4c61842318f60e9c34686b5270a314c2ee93f080eb005463c807f28e220ec9cc8e8118e251b441b82fb0306038c6098d63039601d463e88d90142511c63d4075a5da039406f8c7903da16343bc807512b231ec1d393050816288c634816311be5b2c5188c5306e615dcc2b8b8281eb045c0f980f500fe2aec17d8381107e041c9bd8abf253a2adc03a832883e7045c1b38241280e07cc55d8329957a14c4a00814513a107ce1b38241280e045c3bc80e300fe0ca4a0081f3182a28ccc61868d0d6a114c63541f3a80201fc0f981830a661de40718031028a0bec5178a1b28a64f4c21192d0865314cc60b8c7f318651c435a883f18da4dec5fe424186da045c6408abf00fe14cc0c181f305f6051463b9453146e058ca0084ed1905045e08b824106520db455f807f0a66060c0f98c77041e320ca008a3705f224bcc0e945318b220fc0b196cb26f622cc6e843298482045c07a81b9157d090608b801518fa2ae4c53981f06fe31ec050820f031305b46384117a832038c00a83672b5e304c55380f58a662dc2071c07f01ea045c0c481970e6a4ddc03a80e306d24c642728ab6832f00c400b418981ea038c0c483690062139497f81b926322afc0e583c318ed045e07a80e3279e06241b4803109ca4bfc98c8abd03960f0c63a40f581c64f3c1b4819707065b0441b883f0aae4bb49bd980501be045c3bc80f517ca22a444d82410e6a1eccae893691805090663f8c57094e31b207ac0f501c60da49e79319145e25ec51a411781c6065c1b48383020e28dc07a80e306d2065c1c1883725da601406f883f26f65b042ab810717ca22a444d8c6f00c6129ca8d88b3198903d60718369032e0e0c41b92ed300a037c41f937b10764e64b608557020e03d419482411152226c08b8aeb094e2b6a194c0e306d2065cb60855707122f942728aba81eb038c1b48197070620dc9769805107e4dec41d93992d82155c19581ed074a2f9407a8abb022f14cca6281172a5503d63bc801504321cfc1af80f5216e00c44818328874b1de407193cf0712139439f89de8713038c1b48197070620fc9bd96c10aae4f3c1c4859309ca4c642cc89d513be28bc50096ea871313944ee419781c60be40cb84e513a1090627281b913c1065e0cb82f905e60bc407193cf06d24e440dc93190a5e29ac5038a2f14a62a7c120419785f60be417980e3279e00c40cb8a67140615341ac821b8776510a0cbc77905f2038c9e7873f1469057e98381a881c74cd400a8c7d0ef2065c1b4801502be28c417c83832d8220dc0e592ed300a037c071845718d1057e0af819706d2005437e8c7905f60e0c63d8085042252ec55c415f832e0da41958031002a086c63c82fb08c616343bc83bb0f6657441d280750f2a1acc34483891a36135c18b937302be10dc0f58383106e20ec6348c712732237c74084131461086e99a81970062005448a8c7c832f4cd400a821b05f631e40cb937918f9065e00a821b05f631e417c82f1065600c4231858d0ef21aa49bb87b504961ea437c850d0a421cec3ca85eb06321c9436d819706be235451841978c96065c097874e8437086c0f68015074d118e99a801518f9086e99a832b002a31f401880150ef24de41dd87b32ba23ad41d287950d5e1a2cb4b86d30bea0c642cf84c50436479c89a8321241d115e35a93588827084455c41f18a9a5d9c9564131861607c2041c30d2a3a547c0418413265604c2226c38f03d50fc611d884c87cb1aa41f2408f811e2a6a107c07f006214fc107897b09da0fc436d87390e661cdc0f281e906b60fcc18587c888970794aca404f82f6013a21fc1912e9910ee2ea860104c618a221cc669055110d610381ea8867297c90d82b51f25093e8d4824f056a3e0a0a7c045007e053a1f1c5ef0df50f3e2ec83cf0bfe4e4a1edcfa11e420c8c7ed437da0a247bc19192208697473c7e082b122d50c3e0f680631bae0d2c6238c8115764aec1878c7f288e20321a5cc7303e62aea031c063188d04a60428cb680c7005409487c712f6018c63c81ed1bae0dfc98c810719d10cbe0f281e90c060b0c3e44129ae6231e41098129040a2cbc04d81b919dd04a6b988c79042601fc018834b165e0734a5e812906ce0cbc6778ce90a6215ec03e8a6907c60f44632984f19a90cbe0e694bd06ce00c463985270af601f41be832f14cd0df62bd872b20421c5494c88cf10820df451982f107c60f441ed434bae6231e40f68dd706fe43848759319020e0de4674833302ee4f5c54f8170842731e4109834b03871ce4a2e835703222fec2a6807f0f26070c0f381e5038a5d94092928302290d2e018897b182a311c6398c810a4e15ec1b594e1165e0f8c03f807d1465084e63c8433069630544bd83af190231cc630852729c22cbc10981cd076e0cbc5198109091a5aea1a5c54d03220d5ca2e807f038608440f381e5038a))))) (q (q (q (ReplayFast.packedGroup 6 0x110cb3e96ef007e100434083c0890b046c30a44839b7636f42bc447f9b4a368c2bc440d9e763c8c1908f2a8443079c110440b83d20e0e0f3834881ab03540114089871e153404440f988de03e469583d4813f017c04f436b86d62fbc1c143d78f7e1be21ccc399270a3094a04871b081a0dea1e8cc53261631c21e7c78108150efe36083ce804300c401043a180620e820ebc52d03ad0e9622b8a8484170ce494641f58ef21ed4371869d07ae1cd43b49403066607d41d241d587a20efc998818d04164a6c20f833303a911f61498756884b00c40e689a30796109223dc233046e5bbc22244679b3e2a1a1f1d3212cfa0f8a135c8431036220c40c87e10c0201542ec83d3043a18a4c41807a817f3b249039195242602fc065861480371e3c3c993230e9a00fc11d801b04e20a24135921d08f64c8c3a6803f04761e4c00d827105121e3c13594e7242e119c905447ba6461d3401f823b0f26006c13882890f1e3b34135c47b04d63bd223dd4e708f63f5408d91a5250a185493a447b85763f3c7e082bb08ef055c7b544759c7a38ec2bc4473908e2342238cd0119fe15e207bcded01ed11a66f88df30af1119e0ab919688cb3e041578fd480371e3c99187930035118e692886d1c31116e2838ef0819b0abc06d80cd1ef2055c72c4457850e545a227cc49188a026c591444dafba4c14a8c443783ca520a21ace1f06423692211c3bb06f1104ec4c8a510389102e2c686652b9d0cee1ac833a881306640ae43a586b6190c1af4285874a278a12cc259050a4124190904e850b0c7c5ce4279850a09e21f7c7930f2203b21e6d17b20ea0c9494343c3a256411c19291e083fb530438387d3124207f21d4d13f20a20c9491043a78d865dec815437f86fe2e321d2c05b13f50e260348e0d06ff36ec1908e4a86eb005410c834886df073421a4021842200821b6c06906790da686f840921910d062c5845a865f383c6de83211c990ca69138c3506050ba619a833305d10c0e8a7905d064a493217cc1f706f24994833832522b50bde6c3905085eb07dc292416b81da07940b541d38e820d42076c0ed2296074c91d42eb83ee0de49359165064248c2142c28522c60c8c8a14285864a48ba13cd055206e0c848344251a4d64594192906a84832b9484a421ba2e64a04192907283a70c9482c419d8b1e01a418b801903a64ec477f4173839a086a027c0310a7a013c1cc96cb2a5a07940b9819c84370edc102810501fe11320c0cdaf091a06020dcc0150436016c0dc849708fe27ba10dc21b1942120c520421b892e11fc51e41b983e2120c0dc41f3802a0dd402d81f318f22d2423c8b5883e700540f981f108f62d1a0f9c49108fe2d0a0f8c01516ae016c65041ed802a2d3c02d8c96838701fc0288185058608cc0e181cb825e01a46af8d43063e35ba0e1cd611af208b4ba041b9802a27c402d8a40830b06e403f8051058e0b0c0e1818506aa57440fb8d791aee04ba0c2c07f00a22874160818483870b0c05b81e10396070c3728340839702dc00a8069310e4c14c38857906161f1c6c841c3851a0a04163830b03861de42ad87b12bea0d7a0e1c0150f8e13ca0dcc07f00a2065e16282c3131d0656889902f06464422058ce791d41011e4c780ff0162011a0c2c07f00a20d241a087070faa01a416181950a3204ba0c1c18322460af47bc418385660ad47a74131a386494415a8fa8822f0864142410f83ce2a8a083d1bf0642478207ac1e7022903c66b08d6d056e3452073c1e521c103963c9883481c7092418482ea81a700c41aa813081730d5c0c881f08143079c0694087929a07a41a440858dd61b9ca2e4075854a06a202ed29d26ba1ffa02dc07501c6016c02e808500fe1de40438c170a62528c04d8a1b05f260740a2883f182a4dec3da9369253a22cc41890e1218e143428e8c11181a302c1ae828d07dd021e071808500ba016c03a803112f6501c3d9819703ea30441b38a1b01ce3052042c075010a0d5c2a6805d0062086a042c05d010a021c3a0858d00ea1de403f92c326ee630caa6954f06221abc3c88d6b05460c0a043c05b013601743bc8085010e28d2045c7930229021ec61868d0d6a0ea2042c075042201d40c8805d00b600c4042807f079a31d494e889510824b0c3ff8b8680bb01fc02e807501c6022c10880a11832320c0c88357010e2e246dc9812814306e402d408b80b6022c0dc8a368117016c17c810f00ba016c03a80e31832320c4bd8c770a4e0d5c2a681910062051403182790f7e22041d08c5906de124c10683670171017602d8075006214c49ec807f294628dc0a2981d00c620fc9bd929d116620c463b8c650116316202dc075002a01fc02e821114620be40508c7d01ca016c63d40e5802a01fc03a805d042228c417c81e703ca038c6098191006215341ab81c501ca09e43df888107420dbc542818481cb038c00a8c1300ea0d5c0c8805d03ca15340e287390142629c63e807f042228c417c81db03ce31e42278381038631a441e87870f1e50543b786192eca219c0c28c5f00d250ba050c0e3002a304c3bc807500ba084403f80a118f251c441b98c314621a343358d948143038c00a95af1825017600a80e3182601d40f6805d10f231ec1d392e727ae616c0508c7118f20d9c38a8c2b034e2e0a050c01510f231ec9eb985b18e2) (ReplayFast.packedGroup 6 0x4562082c16300fa01fc11682a481ff4fdc03e807f039a058c186830b06b6564ca578371067e079c16282cb020a03fc1b2835b0e7206641a881cd0b1e1efc034808b0f7e08b4a4888cd15ae029c3b3878b038e05a40c182b5026e44120c4d3f7063a0d6c1b28199295e0dc439c8c2282c70c2c03f8101046e08ec34a84f1008e01f4186815f80ba28bc62e88d705fd04061bb86f508f5011e00a805b008e2cb2042c07f06160d5c4c9808501420fc40d44047861a517c02380df802a0164532404780fa01fc0e6830b02be067c039804706b60d940cc94af06e21ce416583510626067c1b2822d002a083c06f87fd2a6e31c206fc015105a06241934047861601fc03e815f00e608b4178804706ce0b0c1678371259e20e441d8827103a4e6413696550c32058c08080df1545040617886712dde1bb415f8fef02260ca2023c07f00fa517c0e6822d002a0c2c02381e7034633c40cc94af0ff20b14165810083474534a8b8ed482bf4fdc00a8ab882130734a5782cb058a564c0f3837103320c2c3fc810183320d3c39e803109820fcc005815e81bf079c038407d861601f400a8b8280fb01f41678101297e01f416782d3061a0c2c06f80590976281a06fc30b00fa040408480df00fe0bc4666981d26ba20c494e81a30b362bc42998a93041e2a3a0d1c46f09022e945cd804f1759040603e80df00b60c3403f830b05e20a146668aff020229b42998385107a20fc3fb937b0abe166c57e848109be2c02080c05b03de2254420981c80fb016c186807f061601f4080805903462be20f7c8b3253a20c457f8b0328962bf20d1c1cd076e07fca5781e5303a20fc9bd88b3253a20c40d18bf116ee2dd4b658b7283472a3c54496cb1515040603e805b02020c2ca0c8b08820301f418581cd040614846c78b8880fb0c2c03e92bf00b60c2c57c407d85a20d9c185807f061a016c178879700b207bc1c0846f092612042468e77107e4dec94e8223076e01f4299810080fb0d9c1c0883f26f64a7441d9399106e4d5c018836b00fa08fc0d142239606083c58341a3876e0dc45418b7716ea068c5b941ef86ce0bc40f78381106e20fc9ab937b0b32166c2aa879a83df0d9c185805b16120edc0f78a948443460c8ef82b11fb1087e354877931861cfc1ae41c7a22245d41318eaa82d33d3c79f82631ca904b60968cb48263448415a8f4c80e306a409889af00e248ac5ed407180e205a44d781a9038e087c15a918905963a7c7fc421f9ebe09bc11d8695046a4c1c7d78f170b6e002c191831d1f2d071e038815702d306a40b482b529ce47020b4c1a929ce3e92064c81b1106205442383d30c4e19d421d4071935e06a48e28fab043e48aca738bdb248a0f4c2ec807124ae08ecb1d825704de417c8cd805510862054064884702d22342038d4e7248a176438780710d2a08d49838bb904a501c61e9825704de466c30081c10c561c5403841c187a6228445188470fc2189c065802682e717642eb85d524e505b605b82c3310e1eb2093c2230bf2101203bc29100ed03a6bb285a90ee1034e01883ba819f1e3c1f64059824e274406980e90062033c4f4818d040a52fc1db805906ce037c51a8173021207a451697e728f228a2067c05b144d016609389d10a9a03a401887970b1e063410294bf076e037c4bd8a2f02e6042417282cf01fe07a451680cf26c607041d9869900b211f4031968107ad049e0698a1b01d22fc451340d381d2289c02d89e902da01fc0938a2f1c4e0bec1798a3301a627e20b6ca2700b627a451a816d1d8e27420b6c0e9144e01fc395853100b627a40e6819f27f228bcaca833f295e0794516810502da223444a888510824a8ca3b87ff070a1c3c30c89f905e213c4985824929ce55fc14c416d8b365b8c23c8a2b2d9628a2093c44b09d903a600a8a3081ab134c26c987a811b48ac04681e7011a011406a84d309b2071c0be80d5011a0a5c1108e18811b0054269808d263605b414b83050ada110c62e80e90aca144428985150a0e133c262802f08da049c30385e8824f141c289808d09a64c6c14b816d0ada110c62e80d5024e56e414b816d09a615b4046931b08863174182851101d2131428385130a2a1594267802f08da5684093c08d09a64c6c093430589a615b42218c5d01d21bd409340e981d234b4699841b1a5d0a5e06a87911c4505b60b682970f26134c046931b0f220ed214bd88b02db035470c80d509a6136428a850702da0124915836282db48ac14b856d09a6023498d844301aa116c269808d263638847098d251a06354470b842107a605b4567429783d20114269808d263608843a68296844308cc0c2c1e703090356140823305025bbc03f823b0d2a135c26c831d0e4e121c24482b501550236a7380d50442023401f807f2cfa115c231408d8a0e144420085ef07fa0f0411080d5011a01fc990931310fa191423191070f220c12244cd0f1a6e0c8c69044879ab239041918e0887f738c46ab83231c0d0f06111856f0ada134c26c85110a0e01240be83c1080208e40f281c887831364269804902fa027434a42218a22141c9158e2108010356288850701aa5dbc915840081ab144428380d52a66100206ac08d0a22141cbb283fb027a01fc3178220811b088c26c850707820114119931f0bde023406a43c1844615b426b85110a0e)) (q (ReplayFast.packedGroup 6 0x79c0f280e50351024603f81090009013e9fb830d008e01f402c801506160d6c027833f01b901d6021800527ee003403f81cd06161bb4048835b2b2652bc0f3807481231bb4021800527ee003403f81cd01360244ac994af03ce1b1a04dc047061a0c2c05384671db502463768005001a01fca3084b3010a065c5514085839a163c0f381e503520b0c16280c30faa080c34d8515299501e6021800527ee0c34023830b0006493c027d3f7039a0c2c1ad8365295e1ce42a482d301221da2021c30b000a4fdc37a804f0dd6003403f80430f7e0d92021d24b00e6079c0214073a29e3ccc9254003814e119c001404f800a0c34023807d00b20054042804f01ba099403c404f861a011c03e8059010a123424086f5000a4fdc1859461171e2b146498073009e327c2bd83ac810b1bd400293f7001a0c34023807d00b2005403f830b172608b404294611992325c0278ca90f7e1e3c1b28cb30e2a455a042c30d008e01f402c801501ba06041328c96801b001403f8e2106165bbc119800d058a01c40e682350b6e4c1c0058188801b08ccb778e210e4e0734a578071076e0d6a002c30d008e01f402c801500fe0c2c002868d0dae0b1c16682d30dbe1b8435586dd001a08b4042809b022633240af82372a2e08cc217409ba2e60e6ca8b80d0810b404c7fa8ffb056a08cc785400d802a2e4c57d8453171d001603e8047002a01fc185800d000a02141168b93172e2e64a428b90810b0404006800501fe0c3403e804700b2032c00a807f02be1bac042811901363112065c047195a032c04281e703d21e4c08e40cb802a011c6598b3f061a01f402c807f0196326c34381e30231032e065848d1e9903fe0028101061a011c03e8059002a01fc37686f5010a03fc59f8cb31eae032c64d81e307d903fe002800d020201f4023801501fe117404dc12d01361cac9fc8b3a810b079c04240ff808e00546224085a11e010e0f481c2800b00340238015000a32a403f830b061a01f408080ff16f208b402c81790e1e02148458493091a32243488c5c800b01fc185830d008e01f4080800d01fe2de411681790e1e02148428d611abe1efc082844d0d0e1e2c0028043023b0ec44b940858f7e0c34023807d00b2005410c81e703ca153404282f907420de40fb81b71e92047475241798f7e01fc185830d008e01f408080ff16f208b400a81ad043202141bc81f7229a05e48b141ad8f7e421484981798eba02420afc01522e6456484a821903ce06dc7ab811d1d5d03fe37a86f30dda040403e8015061a01fc07f822d02be1e240bc945d043242520bcc1f706f2369c6d4908703ce076cc3f827e82ef45ec88a82631d5d057e03f822d0dea1bcc376807d008e0c34185876b020b1e542b4856f0ef604140fb83790632421c0f28278820b00541ab87390432524421680a708ce04bc742400d841e0032033c76900ce1daa06ed28f0926138a006c04700fe0c2c006822d16f10036185807f008e01f4080800d01ba0a9408240dd89a60b0c160930516f208b46d2914d03ee0d1c49c80cf85be0a8a015c793019d0036185836527ae0c2c03f800d06ca0d74269830d0062037475885f700561e4c3c4878f0e360decbae866f2aaa045206ec30b06ca05dc16082c3061601fc00683650a820d74269830d008e00c4c59802b0f261e243c7871b06f60a9c33680dd02be14644ac812f02d3076c1f640dd8e3600c41b2854131660d74015837b0cda1e2418e92eb0f3205a40f5943701ba0e64198416986ca06dc67c8b78801b0d94006835c820305a4185807f061a05e411996ef020201441b0417982d201fc18582350b6e4c1c005823304761a54a8b82371c4208ac186804700fa016418e810102f206b40c34179802a1bd43df83ff12a6071c0bc81ec838f0ffc0c080cb07ba3a9a0d6c30b00fe08d42db930700160c7411996ef04761a540d1c3db056a4a240ccd239064641e20c3d1bf208e0c8c8f0416986161c9a0b1cad51e3d016602c8a4682bf0d740c38364826f086486c90d5213a055c746407d808e0c34185821f00fa4ddc28685210a3a04dc71082372a2e1a541198401038a119c72f413780fe03fc116807d0616087c09b8f46820b04dc0d440ff808e0c2c5bc407d818e1aa403f87790616087c018824b0f6a12ec16197f9035101d6162811480bb01644fb4047820a03fc0b1804700fa01fc116805b061a0c2c03a815f02d21b7c37a87bf00ba0d9408c81bb319a2caa0b4c07f061a01f4023816301fe08b4082815f02d21b7437981a3033204663018f23211e424484582c505823f7c08c907c83471e2484a81db022a4c14241416980fe0c3403e804702c603fc0b4822d020a01d40af8015212a08640d681b703b606643c4811505860b0498281a319ee25642bc96b11b4e0d5c0fb41a3845a0b0c160930519ee1e641518513033f369c1a881f6833301fc186807d008e058c07f810502be045403f830d00fa011c0b180ff02be1e540f2893901d9057e11686eb0d0e1e4c84a8015043207949ea815e80eb42140f281db00ea368c982847f127209320b4c10502c600c403f830b0d52087c12584bb058606a209bc1e7210904160b1807f00fa08b40f481e70386423c375909481ff01f403f8163045a03fc0829153210a079c0d48f47058e0b048aa910b058a3fbc08c914f0dea) (q (ReplayFast.packedGroup 6 0x1a42c687d52dea0ccc2ad409982ce04bc8fc40878de20a3c1884041800201fc3bc858d0082079c0ed80871c421e440348f710af1021e0f3807f0002021c3c887cf135d010608680410021021e3bc858d00d21e4432580218faa5bd4c614011800201fc3bc858d0f1e0d2400880210de20c44961937280430d240f480870f92040c13388c080231e3c1a481e900fe00042c68011010e1f243ea8021023e1132008c07f00021e449b98779256a004416398c2808317bcbb28e21263e1422010c15b2566630a003c7b30003005400086f10f8e1d4c3b1878700d2001c3ea93052506146c067400780020054378807f0f8e1d8c3b0820f0f22001c1488309002202e49b9819e8023005410c8aa2800f000400a86f11c421f1c3b1878f000e16dcc448010800f1e4400086f1002a1f1c03f87871c4201f400387630f1e00461c1801500021bc43e3879100fe38843b181a8800f001c034878f0062056cc4481e903be07942df85c5085219344058011004259dc1e5804b03fe09cc25a841680435e7c0bd83eb07b20532008d29f0805001e03487630ec200c401083df04224dcc21492ad03220b82000c011008200043a98761041e1e4400a807f0f7e192c0aa85ef2eca1f5c9908275262602e400586330c8e045c18e85c5000e0b8c53782e6800f002c18e85c502aa00543eb80b9022e001c4e7806902ba029c0a780e301320d0426240a781fa0f140f98345042a04d46ea80bb1c6d00063c880150f8e01fc37786d90c960f8c171804500010106008820f0f2200543b187c700fe1b640ac82e903ee0de43f2401180223b94060401180fe00440818791041e1f3c98287870f1e01a400a8579008207bc08580b70402026c11682250336029a085c01500fe040c3c8820f0f9e004402081ef0f0e01a498285790b161f543c782a908721714c44820103ce042c70f8da5064a354a085c76303360cd41b2943508a10046008801310d5040e2de85bf0fd901063c3806900fe4c142bc858b0a32015c3f787d50f1e1f3c1078791002a042c11387c71a1207cc3268295008207a41124041802a040c1818041027a2a5a113c5190a3601fc3c786ef0f7e193c1248227069e102c0004227852610dc6ed81e70403059c10081dd864a089a085c58b00fe1fbc3ea878f0f9e083c11c86d90f7e193c124823f0336077417682a7021508fe28c851b069e00040f4976d06e908e62c580151a1207cc2668e14841f163c0e6820f047201a4111c78730fd083e11187630ea61d843ac81cd0b1e1bc43c380690812182c29193fb00d238842c783110d46191c9b98317041e004c1e2423984461d8c3ac87910472102c095423980fe17bc11187630f2208da111c1cd0b1e1e4400a87c700fe1e1c37880690af24c14111864b0bde08de98f89ae8447163c0e680690af24c140ac808e843f44cc8b482af223d02c60588e791da60c9473d420f802a15e4a17845507aa0c0a104c18d088d07fe22285e70a2e0ee4b4941ef8c8e610a0f1c6b70b1636642bc415d868605720e9c25303020aec5d84197832e22720c0c1811e2d071e21a8e0283830b240e941bb8ec60a3c1ae41b58ec663220d6c6f10ec6331a0cfc1c50d9205720cec049047202043b481b502f906661788721033211947ea801b29ce067c0ce8fc1264217bc7e78fb108ae09c423b8e6c83330bc415d82ad23ba006c94481ad0092224c0cc41ad8576539c93a9321260e17bc942925908ae09c477a848523490676024819c833f4c1c34a819d91260f6a0cdc33306f1065e0cd874e83132bb419197f5057640f20c2ca25208506067d783231f2d05e67cd8f5d02ae3972029d4e71f263f4c7df8faf08ae39ac0ac8fcd02ae3da416c82d71fae014c784415fa3ca463c760815723d104c690d904d064647aa096c32b04890466a73801b0226046451282af15aa3eec01b89af08ae399c08e8f6504be09ac0ac8fca823b0cd4138839e8233006c08994e71ef6297c78983231ede26bc22b811926260e7c19a80cc82330a2413880cc82270ab415d80fe822315e424183251ab5043e0d1818681a3177c06882bd026103d615e80f4821303d415891db064a4112082c3d30c02070431540ffa3b603fc82281e5153903fea7391cd064647148de84571d7a03fc989839f23a60cac19a806b23160406422860104c60a7c40840ff8066095c14482710502474c135918a81eb03941928f1f05663c4a072cf7f05663f4a06ec603002a04ac184805b134e08641ac8353037604541c2883b319a2c6a068cf4d1f8a0acc7bb40cb8b125dca015c07f2c7607940f4802a818714540cf40a7ae8234a204dc1e903260822048c003155502160a5811100bb016402d805c80fb000c188407983d2061203ac54d06b20ef2039c2fd05f60162027c75516f9011e18091e080873f3c7ab825d1ed50036290976716f9001607a801e80070014186804700fa016400a830b27ee010c379800d06b60d9419f864101ba000a006c0430de61b74373800d000a0c34023807d00b201fc048804f021e06a2027c1cd0062005416182c5032e080cb6681e7010a01cc222844101ba0e7420783e080870034002804300ea01e40278091014e079404d87d513c9029e002804300ea01e40278091001a212437b87930d0e1e2c33f819d06d1026e002804300ea01e4027800d00fe) (ReplayFast.packedGroup 6 0x1e3c000821103ca081c1ad83650f7e1ecc04c800f0212009ca739307046a002c2db85d3063a058c05880bb01fe02bc121906f246a0c8c93e4027a2ea011419a8028801f0d94276802708f603d40074027804e19d462e81ed253a22544208385187d009e00a8c791bae2aec299830f075e293459e400f81a207e40c1804106461b1488c8dd7066609fa003c0270066001c017800f06120d6c1b2809900a1003e00380330612003c0728791000201c43939084805f04f4003802f001e00cc07287870f1e00c400082c5076e013c0f5821503a2073c0608095072216d418482c1037e35c405380ce809f001c982802f0f0e202c02780031ad1013e0178787260a202c28c858d03be015c00382c5076e003c01987910f1e0004027876f01321a54ba483791a69012e1408694800f009c028878f004e003c00380010f221e1c072802f042a012c08f82bb03d60744c05803f006601eca7387cf02be53f41fb404b927603f404a82bb04b1001e00780e5004e1e443c3804b000e24ea025c1df001e00cc3c887870d2a01240258457012e042c4d7404b8092003c019814b027a02f4c05402f801e00cc0728791006213642b881eb005e064c06a86950092035c1e4402f801e15c40f5856509a6136428885130a2a141c019810d01ca009c000808d005e345c6d68da303f634fc15a8247015a02ac67a814d1d120b1c37a8dab1b6a012c35d817d00c602cc3d9805b0251035e04b951681370464219824f06460612007c0c70066039401387870f1e014404d80b701ae602c0074033804e1e3c019810500a202dc0f486e5074d041601980e5004e1e1c04dc0510f9e0a846b0930505bd00ce0138787000200cc04d810500fa0a0491581bf04de539c00a81eb039a04da082c0510f9e01f4140808d25220a8c16194292ebd026e07280270f0e1e3c0288d5f1ac2025404d83a680671e443e4803300021e3c3c38791004e039409a94e70d2a095c79a8f3104fa115c1388e53020a3c9209ec051004d00ce000878f0f0e1e4401380e5026a04f434a825729ce0aec85f90bb006609f422b82711d1609ac84c413d8f221f2209ac1350f920aec02887cf2a0210f209ac0fd00a21f3c79d8f2b06463c3208fc7cf0302115ca73872703d6095c138805303a2602c012811706463c747888f1b04d6394208bc1791f3903f67aa8d19032624ec7878323012a3d12072c78f0f22009c15e80fd15ba08ac07281eb01823b9420640e58f1e1e4401380fd15ba0af407280691a2a026a072c78f01ca045a07ec2b3023e2a7415c806903d2070c07e411f857208ac0f481c304b1045e04d8d390642348a07ec1e9025e353c1928dfa81cb34841908d3680f70b04117404f812e013c19d4045808a01ec91b831f20ed01ee192832120ad01168bf903d06464522013c0270f221e3c87e8d851b06423c192902701363ae2013c7910f0e1e3c00094e701ca095c87c90fd1b0a360c877817321b60a0414382711d2e427c0138045005a0434aaa8419043900b602a83d3005a059403d40279d2e3cdc07e802682174c14c0580570db60f2a082c02d04d5009e1e98105004e1c5423987de820700b41e980551026091207ed0c11e6e046c74b40e5846a16dc11986950e4e1ba43c8878f1b96540c87e40bba4e641b4191923280533aac8b79111005240f2058cef31cfe0c8c76840998f221e1c3d987bf06aa1d54000807f05820c4416182c5058e0264058846b0e4e5a8405d80e3845a033e5bc805b15f102ee05d8dd7019e45d48b686bd22ed033e06786c50d8245f2067d16f0d7645c205dd15b22ba45847f8844924c207c41878b5881631d543c3807f0f7e0d5416082c301320c443c88765000205040a4814701620d443e780690a4634d467b974081630d543ad85150a360cdc04d8727074d029e058819504c645e481d8323228d026628f85110a2e0d4404ad305019d021e2a6818d082500860fb837917a50006000807e802308440ba8696801f0e9c0f4840c80031e3c007953303ce07a4000869b0ec60044043828f035a50d40da4011801e54cc00081e904b2008433882b916fe2d9c0f480108043003ca9981e900021e447058487002304bc04c80950efd003e000800f02b2388400d829b03022ec415d879104a5003e3c8878f0042003c000869b002205fc0b3818904b10086000801502561bc40d48763036a06ec3e3819106e61d043c381c0801f0004007801100421d6419e81c70137077c111402180221bc40ef8d690f1e1e1c1b6987e80231bc400080150ec606d40dd87c706e61d0421f87b0801f00043c7817f0f0e001e982809a800300043bc858d00d2008400087b5000e1e3c0078e21017607a40f38011014e0d22008ce21010e004205dc07f001e38843c880bb010e06a205dc07f001e38843c880010f6a001c0d480a7851e06b40da81bb097e6224c25404183b2039415882bd23b5003e03f8791001e17bc0ac8236801f000403f87b50f2201a40208779000e16343c780150c9604ac04c81e103d2079c05a85790efe0c9405380d9105213c40078741066e0ccc2ad93eb08c21e8c22f81530a4606f41fc854e801f00c41af8319001e3602053c77f025609ec278821f09ba28ba020c0010ef204340208159010e02ec0f380a70f2204aa05dc07f021a0104043815900021de43c88a9b014f)))) (q (q (ReplayFast.packedGroup 6 0xb0c00082c70f5a4c1416282c10f265f74016844d0002393424183251ab9008e00080270f2a24e40b58001004e15a43ca856f025e006416294e70e4e0a0c71082810045009e00c82c5058e4c140188001002a1e2401782310476009c13785f906120a0400182c317fe03e42028029068e07dc91e402f8f12006416282c7260a000401782c302da07a40f381e1058200b432440298b1e0734014402f8002107400c802b00020b1c16194f5260a0b14160802d0f1205a42bc402d8a2a144c0348351206a07dc0618d55063e381200cc00100321e4c00d802d024900660168001260a00bcbee842b0f160024b3e8033003200dc18a8578806f01a45bf8489056e0962019c78b0002163422685130f520b743d54019805a4c1401797dd085602f4004967d006e079400c878b00660db40788578806f1e2c02b938712b20794078403383ca091c2128084805f00043ca9887017a002449c802d005e4c842f794e7000206647ca921d23fa401490b920b08ae3a7c766402f8002059c0bf8aed0646068481f402d800202dcc43802d1ce61e52016c1e903ce39cc00d8ddb03ce006c0e540298dfe080a013d30529ce013422180b73015008e929924724b2401c7d88e9f1db5005e0008fa11eae0c7c790401180160004033400d866603b2005c023001600343c487930a9a005c0c883570826004403f80a100d204ac11280948047002c006801700221c1c05080b900fa050c3744017802230d40064011801a002c11d807f002e0034008875d001600c400087930e3a1c5c01381b10122008a013c00d0f26002c00b807d0f9200340f48170804701f40008b9505ed005e006871d001608d42a6800d00220d5c00b80230002048401582f4804700c41bc802b083d005e069800c80230044018801700450046011854d00620754000801103ee0de4921401180460044018854d0422063c1c583df00021ce4070945d041a4cac0c8834d01060e3c00180ef05aa03140a8856d0ace0192011c0230006009c2a68001001a002c0148233010e104c528805d032207dc1bc8396805300044f2807f03d2079400687930f91009e011803107c9008e005800100fa2e548fe402180020f340bb8957064a09a4741401da22a0c948d3400d801600340008bfb0e4e0e7c03f800f84660004b778695021d0036006800b00022fec1bf807f001e007421881e9065e04942268122803b000407683190e161f542db85c50f2a1a2c1d4812301b22e52007c00b0a9a00c403e81d51d6a003a006c0310a9a07d4005800117f601fc00681f706f2003cb77872704660e7c34a81a32395003e0008bfb06f207dc175843104a100360008031040a0582005c54d00020d64006800b0ed6504c0e2828b1069002e00780b9001a572c0c58d05000215341ac81bf03b6116c998807500620e3421183cf00160082007c3590a9a00349988001002a025c04e800f0a32162caf284cd03e638e2007c001074a00341ac854d2662003c148807728ba1cd400e400f800201fc1d2800d2bf200c4049838b013a01d41ac838d0f261e2438b800f113a5ffcc3a819700460abc55280ab0169007661a8020801f153418c831d0f321ce420881aa801b0d642a68031000207940f48027001e02e4a4795c1282601fc00e820900360032007c02700620d640f2808902de077c00080750a9a003c3b680e903d200c41c68793054e04aa007c097000201d41ac8031002a1ccc39c8735063601fc1d58213074a01cc00780ea804f00c41ac81e50112077c00080750a9a009c14880770ed6003e38e800e804f00c41ac81e50112000403a854d291e1264a098393071a10540e4400f8a32144c018840707264ba2006c359000200c414e863d080a01b4007400b86b2002c006400f83ee2fd402e400ba97e002a006c3590a9a00044e0876b05160032005c0010016049c0fb400b8002490a003c05f08062924114937c800301fc3c8878f0002001c005800f03ca079c0478a6101361f5c038832b29ce115c08e8027005200bc15a91af01b646cc75b8263005900be7ad81a51f1a3e2472d802d80aa0324a63402985760332013d4e7004e044c1308fcb1f76399c7b2803704d5009e05f8f8e801f001c0f2800b000e1e443c3878f0002003ca7387cf09e24c1439381e703b6110c12b81d308ae09c40138579005204c405d8163016211d46e2811b005900a60e9845729ce00a415d8053022e0c8c688402988d211c407b81571b81009e243848907f60aec210832d18b9003e00580070f221e1c3c7930503ce076c10081670af207740348b7e8017000c0079305000e076c0f28787002a002c915808d0e4e15e4184858f0a363c0c6b4400b800e076c3c3800f260a015c0f2800b0f1e00041b6869b012a1f549c68d68801f001c0f3800b0f220004038400b801e002c14080070f221e1c00a8003061208640ed83591ad21f1c0139305058e0b0c2bc85130f61009e00a821906b2079c06e844e801f001c1028003039a1e1c0078eb506be22fca57400f800e081c0f2800b05e21e3c00a87c706aa13b400780df188a0054c0e883b27322ae400a8cf1182600541d181d707a1003e0078027157630542998c471c4e0dac6744027804e310c557929d111a4e640eb8c08804f05142998527156d003e07980588017001c03e8143027e052408682f10f22) (q (ReplayFast.packedGroup 5 0xfbc3c58123000e01f401b821106de04cc0068335066e0ce41b294e3019e008400182ef0ece181c0f140118e1e002400880170502003e669800e8023002400081e70021005e014815929ce1c3c00380090002005c01387d719a60474012832b04ae00ac016802f0066178c00c91d7055a485a019c0070012000475f82ad1d9900661e98103048a006440a8847072900be0048001231a0ab48cb402d801200048e782ad241500ae7368f211f823f3c7b5810100d500a60f480490096009a011c0792511007e0f38240803b000400e4017801200040114013800e00047578e83064a3bda008d6bf003d001e00080070022079c8704011805e001c016400b801200048f09289055e4882003c011000e04e409d936500fe002400090b300524252003c01103ce00040058013000e36346c8803b00560ce400b83650ebe027a00bc017002100ae0098c35000d00a615590c6800f00440f3800126ca001c279400b8022079c0099365000e000400581fd09e5002e005802906ba06bc0de801103ce4d9401d8007000242542798d8d1b220cd419c805f2146148c05183c707d20ee41f390fb2e7643dc7f581b90bb500a600881e7002f4d940048001051a42cc8639095055601fa009c01103ce0004003801126ca0902008c007005e00040208013007e5d9401485a90b6e0f6c008801706c90046008823d0149005e01780010055004e017800700023c840048f57064a3f6c045802f000e005c0008f211eae0c947ed80350082004c015c1b71e79004e00980011eae0d6c979832b066a3f3c7b580430c02196ca7d40138012000407d40078366001c0f4804106c9001e0f4802f006600ac0d9800100820d6c39c80072dfa3d5cbb2858500260672003c7390366095401e83372cee14fc003404180120004146828701f500ce00081e91a7900be017807e806300240008046805f00040178009018e04540918041006601f41468793006220d415881e521290106019802f018e0024000807f02460a4403e403786b6002c1ae4033805e031c004800100fe048c0a180a880630024000912b020e0f0c0ad91c7048e1f741058080805f48ac063803f00fe009eb3e8026805b00047d84029850e5d5a013c0090002066490e83f51f29008e0c383db055a0df200cc79f070e046c1834009801201fa006c001001a20d2004c01900460b1416180010f261e2c160842b058e0024b3e802707120b6a013c02703ca008c21580092cfa00643c582c300024c1416280290f2600b4184832f0196069c3ea402d804610ac004967d00321e2c1618001260a0b1401497dd01c6120a013c02308560024b3e80190f16) (ReplayFast.packedGroup 3 0x4b2008c0030002039a006c0090002471a001c07f0e1e0004008800303d2007a001c0010e1e00441c48009002a048c0548115084e07940ed878b07de004c088800304ae09dc14783cd0bae005c00682210032086c00e8419129e08741a5401d8002002408a81230dae001c00a80612d2e17cc18c834b07fe0cac10b810280331b5c0a493e3309100360f280010012048c0018277002e0a3c1e68257002604541f7878b03b6109c1c480150d1a003412d821b0dda0524265969708b2248416d401780020074820400d800200242138115071210649f1894f04360d2c01c83be800700040048427022a0e240ed865f03ca))) (q (ReplayFast.packedGroup 2 0x8ccb5f8023001500163c98004800f01fc0048001238e000c92e879324b201bc159932322b1000e000800300fe0034008880f000e47f415682af0fb5001e000880f000e3884004800100e2496403c8232800f00044078e2129ce1c3c00396ef04de3b6c8ce9063248e5fbc929832311a248b442287d7053e) (q (ReplayFast.packedGroup 1 0xc003800b001200040028003000e002c000803103ce440a005c009001635c414085f9001d002e00580090002006c91091e1055a3f6a005c0012646) (ReplayFast.packedGroup 0 0xfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36889 : (runProg 6 (evenMask 217) (s36889,get4 s36889 0) p36889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h64 h78 h87 h90 h94 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,Z7112,(R u1 Z3 1)⟩,⟨Z775,Z4793,Z7663,Z775⟩,⟨Z1887,(R Z5498 u86 86),Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z6494 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z167,Z3722,(R Z7295 u16 16),Z167⟩,⟨Z1026,Z4936,(R Z7842 u64 64),Z1026⟩,⟨Z2058,(R (R Z5749 u29 29) u93 93),Z2058,Z2058⟩,⟨(R u126 Z2768 126),Z6762,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z341,Z4056,(R (R Z7396 u16 16) u64 64),Z341⟩,⟨Z1219,Z5201,Z1219,Z1219⟩,⟨(R u43 Z2223 43),Z5984,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2892,Z6889,Z2892,Z2892⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4532 u29 29) u93 93),(R Z7485 u64 64),(R u43 Z516 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5367 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6274 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R Z6970 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7181 u16 16),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4843,(R Z7687 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1962,(R Z5668 u96 96),Z1962,Z1962⟩,⟨Z2646,(R (R Z6565 u28 28) u64 64),Z2646,Z2646⟩⟩,⟨⟨Z189,Z3794,(R Z7318 u16 16),Z189⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4962 u86 86),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2078,(R Z5769 u96 96),Z2078,Z2078⟩,⟨Z2818,Z6782,Z2818,Z2818⟩⟩,⟨⟨(R Z375 u16 16),Z4192,Z7417,(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),Z5255,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2240 107),Z6058,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,(R Z6916 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4564 u96 96),Z7553,(R (R Z586 u16 16) u28 28)⟩,⟨Z1772,Z5386,Z1772,Z1772⟩,⟨Z2480,Z6308,Z2480,Z2480⟩,⟨Z3237,(R Z6991 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7214 u64 64),(R u65 Z65 65)⟩,⟨(R Z958 u23 23),(R Z4863 u96 96),(R Z7744 u28 28),(R Z958 u23 23)⟩,⟨(R Z1993 u110 110),(R (R (R Z5710 u29 29) u93 93) u96 96),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2671,Z6694,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7339 u16 16),(R u65 Z237 65)⟩,⟨(R u87 Z1175 87),(R Z5012 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2094,Z5791,Z2094,Z2094⟩,⟨Z2846,Z6818,Z2846,Z2846⟩⟩,⟨⟨Z395,(R Z4276 u96 96),(R Z7434 u28 28),Z395⟩,⟨Z1395,(R Z5276 u96 96),Z1395,Z1395⟩,⟨(R u107 Z2272 107),Z6122,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z6933,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z613,Z4670,(R Z7590 u28 28),Z613⟩,⟨(R u107 Z1828 107),(R Z5447 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),Z6356,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u126 Z3302 126),(R Z7021 u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R Z7255 u28 28),(R u65 Z117 65)⟩,⟨Z996,Z4890,Z7804,Z996⟩,⟨Z2038,(R (R Z5728 u29 29) u93 93),Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z307,Z3885,(R (R (R Z7361 u16 16) u28 28) u64 64),Z307⟩,⟨(R u87 Z1191 87),Z5033,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨Z2876,Z6865,Z2876,Z2876⟩⟩,⟨⟨Z455,(R (R Z4470 u29 29) u93 93),Z7465,Z455⟩,⟨(R Z1463 u90 90),Z5300,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2311 45),(R Z6236 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3095,Z6953,Z3095,Z3095⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4750,(R Z7632 u64 64),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1866,(R Z5476 u86 86),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z6448 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z7054 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7152,(R u65 Z20 65)⟩,⟨(R u78 Z807 78),(R Z4801 u86 86),Z7670,(R u78 Z807 78)⟩,⟨(R u45 Z1892 45),(R (R (R Z5653 u29 29) u93 93) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z175,Z3758,(R Z7300 u16 16),Z175⟩,⟨Z1030,Z4943,(R Z7851 u64 64),Z1030⟩,⟨Z2062,(R Z5755 u96 96),Z2062,Z2062⟩,⟨(R u126 Z2777 126),(R Z6766 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4080 u29 29) u93 93),Z7400,(R u87 Z346 87)⟩,⟨(R u87 Z1233 87),Z5207,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2227 107),Z6012,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z6899,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4540 u29 29) u93 93),(R Z7491 u28 28),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5372 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z6975,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R Z7185 u16 16),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4850 u29 29) u93 93),(R Z7693 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,Z5676,Z1967,Z1967⟩,⟨Z2651,(R Z6626 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z193,Z3811,(R (R Z7322 u16 16) u28 28),Z193⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4992 u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2082,(R Z5774 u96 96),Z2082,Z2082⟩,⟨(R u87 Z2822 87),Z6788,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z380,(R (R Z4212 u29 29) u93 93),Z7421,Z380⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z5261 u29 29) u93 93),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u43 Z2244 43),Z6070,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3002 43),(R Z6920 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4572 u96 96),Z7567,(R (R Z590 u16 16) u28 28)⟩,⟨Z1778,Z5392,Z1778,Z1778⟩,⟨(R Z2484 u110 110),Z6320,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3258,(R Z6996 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7227,(R u65 Z69 65)⟩,⟨(R u87 Z967 87),Z4868,(R Z7754 u28 28),(R u87 Z967 87)⟩,⟨Z2006,(R (R (R Z5714 u29 29) u93 93) u96 96),Z2006,Z2006⟩,⟨Z2675,(R Z6708 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z251,Z3861,(R (R Z7343 u16 16) u28 28),Z251⟩,⟨(R u87 Z1179 87),(R Z5017 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2098,Z5797,Z2098,Z2098⟩,⟨(R Z2861 u64 64),Z6825,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z399,(R (R (R Z4328 u29 29) u86 86) u93 93),Z7440,Z399⟩,⟨Z1408,Z5281,Z1408,Z1408⟩,⟨(R u107 Z2276 107),Z6176,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6938,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z617,Z4700,Z7608,Z617⟩,⟨Z1840,(R (R (R (R Z5454 u29 29) u86 86) u93 93) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,(R Z7026 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7270,(R u65 Z128 65)⟩,⟨Z1005,Z4900,(R Z7816 u64 64),Z1005⟩,⟨Z2046,(R (R Z5733 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u113 Z2720 113),Z6728,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3982,(R Z7374 u16 16),(R Z323 u23 23)⟩,⟨(R u87 Z1196 87),Z5039,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2202 u110 110),Z5859,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2880,Z6871,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z469 26),Z4496,Z7470,(R u26 Z469 26)⟩,⟨Z1578,Z5309,Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z6244 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3099,Z6957,Z3099,Z3099⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z4773 u29 29) u93 93),Z7638,(R u94 (R u78 Z714 78) 94)⟩,⟨Z1873,(R Z5481 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2549 113),Z6462,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z7064 u16 16),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7162 u64 64),(R u65 Z24 65)⟩,⟨(R u78 Z814 78),(R Z4806 u86 86),(R Z7677 u64 64),(R u78 Z814 78)⟩,⟨(R u109 Z1930 109),(R (R Z5657 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R Z6538 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z179,Z3762,(R Z7304 u16 16),Z179⟩,⟨Z1034,Z4948,Z1034,Z1034⟩,⟨Z2066,(R Z5760 u96 96),Z2066,Z2066⟩,⟨Z2793,(R Z6772 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z356,Z4090,Z7407,Z356⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5214 u86 86),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2232 107),Z6036,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2950 26),Z6903,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4550 u29 29) u93 93),(R Z7502 u28 28),(R u107 Z548 107)⟩,⟨Z1742,(R Z5376 u96 96),Z1742,Z1742⟩,⟨Z2435,(R (R Z6292 u16 16) u64 64),Z2435,Z2435⟩,⟨(R u126 (R u94 Z3199 94) 126),Z6979,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7189,(R u1 Z41 1)⟩,⟨Z925,(R (R Z4854 u29 29) u93 93),(R Z7711 u64 64),Z925⟩,⟨Z1973,Z5688,Z1973,Z1973⟩,⟨Z2661,Z6646,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),Z3821,(R Z7330 u16 16),(R u1 Z206 1)⟩,⟨Z1101,(R (R Z5003 u29 29) u93 93),Z1101,Z1101⟩,⟨Z2086,(R Z5779 u96 96),Z2086,Z2086⟩,⟨Z2830,Z6794,Z2830,Z2830⟩⟩,⟨⟨Z386,Z4222,Z7426,Z386⟩,⟨(R Z1385 u28 28),(R (R Z5265 u29 29) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2248 43),Z6082,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R Z6925 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z603,Z4592,Z7572,Z603⟩,⟨Z1782,Z5402,Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6334,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R (R Z7000 u28 28) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R Z7237 u64 64),Z88⟩,⟨(R u87 Z979 87),Z4872,(R Z7759 u28 28),(R u87 Z979 87)⟩,⟨Z2021,(R (R Z5719 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2679,Z6714,Z2679,Z2679⟩⟩,⟨⟨(R Z272 u14 14),Z3866,(R (R Z7352 u16 16) u64 64),(R Z272 u14 14)⟩,⟨(R u87 Z1183 87),Z5022,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5807,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),Z6835,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z403,(R Z4338 u86 86),(R Z7448 u28 28),Z403⟩,⟨Z1412,Z5289,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R Z6194 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6942,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4740 u29 29) u93 93),Z7619,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1850,(R (R (R Z5458 u29 29) u86 86) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6422,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,Z7031,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3696,Z7281,Z146⟩,⟨Z1017,(R (R Z4926 u29 29) u93 93),Z7827,Z1017⟩,⟨Z2050,(R (R Z5738 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2734,Z6736,Z2734,Z2734⟩⟩,⟨⟨Z330,(R Z4010 u96 96),(R (R Z7382 u16 16) u64 64),Z330⟩,⟨Z1201,Z5046,Z1201,Z1201⟩,⟨(R Z2206 u110 110),(R Z5966 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2884,Z6878,Z2884,Z2884⟩⟩,⟨⟨Z489,(R (R Z4520 u29 29) u93 93),Z7476,Z489⟩,⟨(R u87 Z1615 87),(R (R Z5352 u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2324 109),(R Z6252 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3103,(R Z6961 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R Z746 u16 16),Z4779,(R Z7644 u28 28),(R Z746 u16 16)⟩,⟨Z1878,(R Z5487 u86 86),Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3392,Z7074,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7175 u16 16),(R u65 Z28 65)⟩,⟨(R Z828 u96 96),(R Z4812 u86 86),Z7682,(R Z828 u96 96)⟩,⟨Z1943,(R (R Z5662 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2628,(R Z6554 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z185,Z3767,(R Z7308 u16 16),Z185⟩,⟨Z1038,(R (R (R Z4955 u29 29) u86 86) u93 93),Z1038,Z1038⟩,⟨Z2072,(R Z5764 u96 96),Z2072,Z2072⟩,⟨(R Z2811 u23 23),(R (R Z6778 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z363,Z4104,Z7412,Z363⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5221 u86 86),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2236 107),Z6044,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,Z6909,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z557 107),(R Z4556 u96 96),(R Z7526 u28 28),(R u107 Z557 107)⟩,⟨Z1768,(R Z5381 u96 96),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z6301,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),Z6984,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7195,(R u1 Z45 1)⟩,⟨(R Z933 u90 90),(R Z4859 u96 96),(R Z7729 u64 64),(R Z933 u90 90)⟩,⟨Z1982,Z5701,Z1982,Z1982⟩,⟨Z2666,(R Z6672 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R Z7335 u16 16),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5007 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2090,(R Z5785 u96 96),Z2090,Z2090⟩,⟨Z2840,(R Z6808 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z390,Z4236,Z7430,Z390⟩,⟨Z1390,(R Z5270 u96 96),Z1390,Z1390⟩,⟨(R u43 Z2252 43),Z6096,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z6929 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,Z4620,Z7576,Z609⟩,⟨(R u107 Z1815 107),Z5414,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z6344,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3295,Z7016,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7247 u64 64),(R u1 Z100 1)⟩,⟨Z990,Z4879,(R (R Z7765 u28 28) u64 64),Z990⟩,⟨Z2026,(R (R Z5724 u29 29) u93 93),Z2026,Z2026⟩,⟨(R u49 Z2688 49),Z6718,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3880,(R (R Z7357 u16 16) u28 28),(R u78 Z288 78)⟩,⟨(R u87 Z1187 87),Z5026,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5818,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,(R Z6844 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4358 u86 86),(R (R Z7452 u28 28) u64 64),(R u1 Z414 1)⟩,⟨Z1459,Z5294,Z1459,Z1459⟩,⟨(R u45 Z2307 45),Z6218,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3089,Z6946,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z699 78),Z4744,Z7627,(R u78 Z699 78)⟩,⟨Z1859,(R (R (R Z5463 u29 29) u86 86) u93 93),Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R Z7035 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R Z7289 u64 64),Z161⟩,⟨Z1021,Z4930,(R Z7836 u64 64),Z1021⟩,⟨Z2054,(R (R Z5743 u29 29) u93 93),Z2054,Z2054⟩,⟨(R Z2756 u62 62),Z6749,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z334 87),Z4032,(R Z7388 u16 16),(R u87 Z334 87)⟩,⟨Z1215,(R (R Z5197 u29 29) u93 93),Z1215,Z1215⟩,⟨(R u43 Z2214 43),Z5976,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨Z500,(R (R Z4528 u29 29) u93 93),Z7481,Z500⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (R Z5363 u29 29) u93 93) u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6264 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6966,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z750,(R (R Z4788 u29 29) u93 93),(R Z7649 u28 28),Z750⟩,⟨Z1883,(R Z5491 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2557 113),Z6486,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3399,(R Z7097 u28 28),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z7114,(R u1 Z8 1)⟩,⟨Z776,Z4795,(R Z7666 u64 64),Z776⟩,⟨Z1888,(R Z5503 u86 86),Z1888,Z1888⟩,⟨(R u49 Z2586 49),(R Z6496 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,Z3724,(R Z7296 u16 16),Z172⟩,⟨Z1027,Z4940,Z7844,Z1027⟩,⟨Z2059,(R (R Z5751 u29 29) u93 93),Z2059,Z2059⟩,⟨(R u126 Z2771 126),(R Z6763 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4061 u86 86),(R (R Z7397 u16 16) u64 64),(R u87 Z342 87)⟩,⟨Z1220,Z5202,Z1220,Z1220⟩,⟨(R u43 Z2224 43),(R Z5990 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,Z6894,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4534 u29 29) u93 93),(R Z7487 u64 64),(R u43 Z519 43)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5368 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3185 126),Z6971,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7182 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4845,(R Z7689 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1964,(R Z5671 u96 96),Z1964,Z1964⟩,⟨Z2647,(R (R Z6566 u28 28) u64 64),Z2647,Z2647⟩⟩,⟨⟨Z190,Z3799,(R (R Z7319 u16 16) u64 64),Z190⟩,⟨(R Z1065 u23 23),(R Z4963 u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2079,(R Z5770 u96 96),Z2079,Z2079⟩,⟨Z2819,(R Z6783 u28 28),Z2819,Z2819⟩⟩,⟨⟨(R Z377 u16 16),(R Z4194 u86 86),Z7418,(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),(R (R (R Z5258 u29 29) u93 93) u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2241 107),Z6060,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2989 126),(R Z6917 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4566 u96 96),(R Z7556 u64 64),(R Z587 u16 16)⟩,⟨Z1774,Z5389,Z1774,Z1774⟩,⟨Z2481,(R Z6310 u28 28),Z2481,Z2481⟩,⟨Z3239,(R Z6993 u28 28),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7215,(R u65 Z66 65)⟩,⟨(R Z959 u23 23),(R Z4864 u96 96),(R (R Z7747 u28 28) u64 64),(R Z959 u23 23)⟩,⟨(R Z1994 u110 110),(R (R (R Z5711 u29 29) u93 93) u96 96),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2672,Z6696,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7340 u16 16),(R u65 Z239 65)⟩,⟨(R u87 Z1176 87),(R Z5013 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2095,Z5792,Z2095,Z2095⟩,⟨Z2847,(R Z6819 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z396,Z4284,Z7436,Z396⟩,⟨Z1398,Z5278,Z1398,Z1398⟩,⟨(R u107 Z2273 107),(R Z6170 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3045 107),Z6934,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z614,Z4676,(R Z7592 u28 28),Z614⟩,⟨(R u107 Z1830 107),(R Z5450 u86 86),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),Z6384,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u126 Z3304 126),Z7022,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R (R Z7256 u28 28) u64 64),(R u65 Z118 65)⟩,⟨Z999,Z4894,Z7805,Z999⟩,⟨Z2041,(R (R Z5729 u29 29) u93 93),Z2041,Z2041⟩,⟨(R u113 Z2714 113),Z6725,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,Z3886,(R Z7371 u16 16),Z309⟩,⟨(R u87 Z1193 87),Z5035,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,Z5843,Z2178,Z2178⟩,⟨Z2877,(R Z6868 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z459,(R (R Z4472 u29 29) u93 93),Z7466,Z459⟩,⟨(R Z1464 u96 96),Z5302,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2312 45),(R Z6238 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3096,Z6954,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z708 78),Z4768,(R Z7633 u28 28),(R u78 Z708 78)⟩,⟨Z1867,(R Z5477 u86 86),Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6450,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3372,(R Z7056 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7154,(R u65 Z21 65)⟩,⟨Z808,(R (R (R Z4802 u29 29) u86 86) u93 93),(R Z7672 u64 64),Z808⟩,⟨(R u109 Z1918 109),(R (R Z5654 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z6520,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z3759,(R Z7301 u16 16),Z176⟩,⟨Z1031,Z4944,Z1031,Z1031⟩,⟨Z2063,(R Z5756 u96 96),Z2063,Z2063⟩,⟨(R Z2783 u86 86),(R Z6767 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z348,(R Z4082 u96 96),(R Z7401 u28 28),Z348⟩,⟨(R u87 Z1234 87),(R Z5210 u86 86),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),(R Z6026 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z6900 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4542 u29 29) u93 93),Z7497,(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z6976,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R Z7186 u16 16),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4851 u29 29) u93 93),(R Z7695 u28 28),Z883⟩,⟨Z1969,Z5679,Z1969,Z1969⟩,⟨Z2652,Z6630,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3813,(R Z7325 u16 16),Z194⟩,⟨Z1096,Z4994,Z1096,Z1096⟩,⟨Z2083,(R Z5775 u96 96),Z2083,Z2083⟩,⟨(R u87 Z2823 87),Z6789,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z382,(R Z4214 u96 96),(R Z7422 u64 64),Z382⟩,⟨Z1360,(R (R Z5262 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z6072,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R Z6921 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4574 u96 96),(R Z7568 u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1779,Z5396,Z1779,Z1779⟩,⟨(R Z2485 u110 110),Z6322,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3260,(R Z6997 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7228 u28 28),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),Z4869,(R Z7755 u28 28),(R u87 Z968 87)⟩,⟨Z2017,(R (R (R Z5716 u29 29) u93 93) u96 96),Z2017,Z2017⟩,⟨Z2676,(R Z6710 u64 64),Z2676,Z2676⟩⟩,⟨⟨Z263,Z3862,(R Z7348 u16 16),Z263⟩,⟨(R u87 Z1180 87),(R Z5018 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2099,Z5798,Z2099,Z2099⟩,⟨Z2863,Z6826,Z2863,Z2863⟩⟩,⟨⟨Z400,(R Z4334 u86 86),(R Z7443 u64 64),Z400⟩,⟨Z1409,Z5282,Z1409,Z1409⟩,⟨(R u107 Z2277 107),Z6182,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6939,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z618,Z4734,(R Z7611 u64 64),Z618⟩,⟨Z1841,(R (R (R Z5455 u29 29) u86 86) u93 93),Z1841,Z1841⟩,⟨(R u113 Z2518 113),Z6402,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7027,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7271 u64 64),(R u65 Z130 65)⟩,⟨Z1008,Z4902,(R Z7817 u64 64),Z1008⟩,⟨Z2047,(R (R Z5734 u29 29) u93 93),Z2047,Z2047⟩,⟨(R u113 Z2725 113),Z6729,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z324 u23 23),(R Z3990 u86 86),(R (R Z7376 u16 16) u64 64),(R Z324 u23 23)⟩,⟨(R u87 Z1197 87),Z5041,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2203 u110 110),Z5861,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2881,Z6872,Z2881,Z2881⟩⟩,⟨⟨(R u26 Z473 26),(R (R (R Z4514 u29 29) u93 93) u96 96),(R Z7473 u64 64),(R u26 Z473 26)⟩,⟨Z1579,Z5311,Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z6246 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3100,(R Z6958 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4774 u96 96),Z7639,(R (R u78 Z719 78) u110 110)⟩,⟨Z1875,(R Z5483 u86 86),Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z6466,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R (R Z7067 u16 16) u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7169 u64 64),(R u65 Z25 65)⟩,⟨(R u78 Z816 78),(R Z4808 u86 86),Z7678,(R u78 Z816 78)⟩,⟨(R u109 Z1931 109),(R (R Z5658 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R Z6542 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z3763,(R Z7305 u16 16),Z181⟩,⟨Z1035,Z4949,Z1035,Z1035⟩,⟨Z2067,(R Z5761 u96 96),Z2067,Z2067⟩,⟨Z2795,(R Z6773 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z357,Z4094,Z7409,Z357⟩,⟨Z1254,(R Z5215 u86 86),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6038 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2956 26),Z6904,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4551 u29 29) u93 93),Z7507,(R u107 Z551 107)⟩,⟨Z1754,(R Z5377 u96 96),Z1754,Z1754⟩,⟨(R Z2456 u64 64),Z6296,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z6980,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7190,(R u1 Z42 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R (R Z4855 u29 29) u93 93),Z7714,(R (R Z930 u86 86) u90 90)⟩,⟨Z1975,Z5694,Z1975,Z1975⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R Z7331 u16 16) u64 64),(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5004 u29 29) u93 93),Z1102,Z1102⟩,⟨Z2087,(R Z5780 u96 96),Z2087,Z2087⟩,⟨(R u87 Z2831 87),Z6800,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z387,Z4229,Z7427,Z387⟩,⟨Z1387,(R (R Z5267 u29 29) u93 93),Z1387,Z1387⟩,⟨(R u43 Z2249 43),Z6086,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),(R Z6926 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z605,Z4600,Z7573,Z605⟩,⟨Z1784,Z5408,Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z6336,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 Z3291 126),Z7012,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R Z7238 u28 28),(R u1 Z89 1)⟩,⟨(R u87 Z980 87),Z4875,(R (R Z7762 u28 28) u64 64),(R u87 Z980 87)⟩,⟨Z2022,(R (R Z5720 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2680,(R Z6715 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z275 78),Z3868,(R (R Z7354 u16 16) u28 28),(R u78 Z275 78)⟩,⟨(R u87 Z1184 87),Z5023,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5810,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z6837,Z2867,Z2867⟩⟩,⟨⟨Z404,(R Z4342 u86 86),(R Z7449 u28 28),Z404⟩,⟨Z1447,Z5291,Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R Z6196 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3083,Z6943,Z3083,Z3083⟩⟩,⟨⟨(R u109 Z657 109),(R Z4741 u96 96),Z7623,(R u109 Z657 109)⟩,⟨Z1853,(R (R (R Z5459 u29 29) u86 86) u93 93),Z1853,Z1853⟩,⟨Z2522,Z6426,Z2522,Z2522⟩,⟨Z3323,Z7032,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3707,(R Z7282 u64 64),Z158⟩,⟨Z1018,(R Z4927 u96 96),Z7828,Z1018⟩,⟨Z2051,(R (R Z5739 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2737,Z6742,Z2737,Z2737⟩⟩,⟨⟨Z331,(R Z4012 u96 96),(R Z7383 u16 16),Z331⟩,⟨Z1212,Z5051,Z1212,Z1212⟩,⟨(R u43 Z2211 43),(R Z5968 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2885,Z6879,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4522 u29 29) u93 93),(R Z7478 u64 64),(R u78 Z492 78)⟩,⟨(R u87 Z1616 87),Z5354,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2325 109),(R (R Z6254 u16 16) u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3104,Z6963,Z3104,Z3104⟩⟩,⟨⟨(R Z747 u16 16),Z4780,(R Z7646 u28 28),(R Z747 u16 16)⟩,⟨Z1879,(R Z5488 u86 86),Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6476,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3393,Z7078,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7176 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4838 u29 29) u93 93),Z7683,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1955,(R Z5663 u96 96),Z1955,Z1955⟩,⟨Z2639,(R Z6556 u28 28),Z2639,Z2639⟩⟩,⟨⟨Z186,Z3773,(R Z7309 u16 16),Z186⟩,⟨Z1040,(R Z4957 u86 86),Z1040,Z1040⟩,⟨Z2073,(R Z5765 u96 96),Z2073,Z2073⟩,⟨(R Z2812 u23 23),Z6779,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z365,Z4106,(R Z7413 u28 28),Z365⟩,⟨(R Z1304 u90 90),(R (R Z5247 u29 29) u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2237 107),Z6050,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2978 126),Z6910,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4558 u96 96),(R Z7527 u28 28),(R u107 Z558 107)⟩,⟨Z1769,Z5383,Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z6302,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z6985,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7197,(R u65 Z62 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4860 u96 96),(R Z7732 u64 64),(R (R Z934 u86 86) u90 90)⟩,⟨Z1988,Z5704,Z1988,Z1988⟩,⟨Z2667,Z6674,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z231 65),Z3829,(R Z7336 u16 16),(R u65 Z231 65)⟩,⟨Z1111,(R (R Z5008 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2091,(R Z5787 u96 96),Z2091,Z2091⟩,⟨Z2841,Z6812,Z2841,Z2841⟩⟩,⟨⟨Z391,Z4240,Z7431,Z391⟩,⟨Z1391,(R Z5271 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2269 107),(R Z6098 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z6930 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z610,Z4632,(R Z7577 u64 64),Z610⟩,⟨(R u107 Z1818 107),(R (R (R Z5443 u29 29) u86 86) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R Z6346 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3296,Z7018,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R Z7249 u28 28),(R u1 Z101 1)⟩,⟨Z992,Z4883,(R (R Z7767 u28 28) u64 64),Z992⟩,⟨Z2028,(R (R Z5725 u29 29) u93 93),Z2028,Z2028⟩,⟨(R u49 Z2694 49),Z6719,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3881,(R (R Z7358 u16 16) u28 28),(R u78 Z291 78)⟩,⟨(R u87 Z1188 87),Z5028,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2155,Z5819,Z2155,Z2155⟩,⟨Z2872,(R (R Z6847 u28 28) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),(R Z4360 u86 86),Z7462,(R u65 Z440 65)⟩,⟨(R (R Z1460 u90 90) u96 96),Z5295,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u45 Z2308 45),(R Z6230 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3091,Z6947,Z3091,Z3091⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4745,Z7628,(R u94 (R u78 Z700 78) 94)⟩,⟨Z1862,(R Z5473 u86 86),Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z7036 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z164,Z3715,(R Z7292 u64 64),Z164⟩,⟨Z1022,Z4931,Z7837,Z1022⟩,⟨Z2055,(R (R Z5744 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2757,Z6753,Z2757,Z2757⟩⟩,⟨⟨Z335,Z4036,(R (R Z7391 u16 16) u64 64),Z335⟩,⟨Z1216,(R Z5198 u96 96),Z1216,Z1216⟩,⟨(R u43 Z2217 43),Z5978,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,(R Z6885 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4529 u29 29) u93 93),(R Z7482 u64 64),(R u78 Z503 78)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5364 u29 29) u93 93),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 Z2330 45),(R Z6265 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6967,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z772,(R Z4789 u96 96),(R Z7650 u28 28),Z772⟩,⟨Z1884,(R Z5493 u86 86),Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z6488,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z7106 u64 64),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R Z7117 u64 64),(R u1 Z18 1)⟩,⟨(R u78 Z804 78),Z4796,Z7667,(R u78 Z804 78)⟩,⟨Z1889,(R Z5505 u86 86),Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z6502,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z3735,(R (R Z7297 u16 16) u28 28),Z173⟩,⟨Z1028,(R (R Z4941 u29 29) u93 93),(R Z7845 u64 64),Z1028⟩,⟨Z2060,(R Z5753 u96 96),Z2060,Z2060⟩,⟨Z2772,(R Z6764 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z343 87),(R Z4063 u86 86),Z7398,(R u87 Z343 87)⟩,⟨Z1221,Z5204,Z1221,Z1221⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),Z6897,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4536 u29 29) u93 93),(R Z7488 u64 64),(R u43 Z521 43)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5369 u29 29) u93 93),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3186 126),(R Z6972 u28 28),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7183 u16 16),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4848,(R Z7690 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1965,Z5674,Z1965,Z1965⟩,⟨Z2648,(R (R Z6568 u28 28) u64 64),Z2648,Z2648⟩⟩,⟨⟨Z191,Z3800,(R Z7320 u16 16),Z191⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4965 u86 86),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2080,(R Z5771 u96 96),Z2080,Z2080⟩,⟨(R u87 Z2820 87),Z6785,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4196 u86 86),Z7419,(R Z378 u16 16)⟩,⟨(R u26 Z1327 26),(R (R Z5259 u29 29) u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2242,(R Z6062 u28 28),Z2242,Z2242⟩,⟨(R Z2996 u90 90),(R Z6918 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4568 u96 96),(R Z7563 u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨Z1775,Z5390,Z1775,Z1775⟩,⟨(R Z2482 u110 110),(R Z6312 u28 28),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3241,(R Z6994 u28 28),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7223,(R u65 Z67 65)⟩,⟨Z960,(R Z4865 u96 96),(R Z7750 u28 28),Z960⟩,⟨(R Z1995 u110 110),(R (R (R Z5712 u29 29) u93 93) u96 96),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2673,(R Z6698 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z244,Z3859,(R Z7341 u16 16),Z244⟩,⟨(R u87 Z1177 87),(R Z5014 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2096,Z5795,Z2096,Z2096⟩,⟨Z2852,Z6823,Z2852,Z2852⟩⟩,⟨⟨Z397,(R Z4322 u86 86),Z7437,Z397⟩,⟨Z1399,Z5279,Z1399,Z1399⟩,⟨(R u107 Z2274 107),(R Z6172 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3047,Z6935,Z3047,Z3047⟩⟩,⟨⟨Z615,Z4680,(R Z7593 u28 28),Z615⟩,⟨Z1833,(R Z5451 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3307,Z7023,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,Z7265,(R u65 Z125 65)⟩,⟨Z1001,Z4897,Z7806,Z1001⟩,⟨Z2043,(R (R Z5731 u29 29) u93 93),Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z6726,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z315,Z3974,(R Z7372 u16 16),Z315⟩,⟨(R u87 Z1194 87),Z5036,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2179,Z5851,Z2179,Z2179⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z462 26),(R Z4474 u96 96),(R Z7467 u64 64),(R u26 Z462 26)⟩,⟨(R (R Z1465 u90 90) u96 96),Z5303,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u109 Z2318 109),(R Z6240 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3097,Z6955,Z3097,Z3097⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4769 u86 86),Z7636,(R u94 (R u78 Z709 78) 94)⟩,⟨Z1869,(R Z5478 u86 86),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R Z6454 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,(R Z7057 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7159,(R u65 Z22 65)⟩,⟨Z810,(R Z4804 u86 86),Z7674,Z810⟩,⟨(R u109 Z1924 109),(R (R Z5655 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),(R Z6530 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,Z3760,(R Z7302 u16 16),Z177⟩,⟨Z1032,Z4945,Z1032,Z1032⟩,⟨Z2064,(R Z5757 u96 96),Z2064,Z2064⟩,⟨Z2787,(R (R Z6769 u16 16) u28 28),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4084 u96 96),Z7405,Z353⟩,⟨(R u87 Z1237 87),(R (R (R Z5211 u29 29) u86 86) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2229 107),(R Z6028 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z6901 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4544 u29 29) u93 93),(R Z7500 u64 64),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5374 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3195 126),Z6977,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7187 u16 16) u64 64),(R u1 Z39 1)⟩,⟨(R u26 Z894 26),(R (R Z4852 u29 29) u93 93),(R (R Z7696 u28 28) u64 64),(R u26 Z894 26)⟩,⟨Z1970,Z5686,Z1970,Z1970⟩,⟨Z2659,Z6634,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R Z7327 u16 16),(R u1 Z195 1)⟩,⟨Z1098,Z4996,Z1098,Z1098⟩,⟨Z2084,(R Z5776 u96 96),Z2084,Z2084⟩,⟨Z2827,Z6791,Z2827,Z2827⟩⟩,⟨⟨Z383,Z4218,Z7423,Z383⟩,⟨Z1371,(R (R Z5263 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2246 43),Z6074,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3007 43),(R (R Z6922 u16 16) u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z597,(R Z4576 u96 96),Z7570,Z597⟩,⟨Z1780,Z5397,Z1780,Z1780⟩,⟨(R u49 Z2490 49),Z6330,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,(R Z6998 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7234,(R u65 Z71 65)⟩,⟨(R u87 Z969 87),Z4870,(R Z7757 u28 28),(R u87 Z969 87)⟩,⟨Z2018,(R (R Z5717 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2677,(R Z6712 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R Z269 u14 14),Z3863,(R Z7349 u16 16),(R Z269 u14 14)⟩,⟨(R u87 Z1181 87),(R Z5020 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2100,Z5802,Z2100,Z2100⟩,⟨(R Z2864 u64 64),(R Z6828 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z401,(R Z4336 u86 86),(R Z7445 u28 28),Z401⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨(R u107 Z2278 107),Z6186,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3076 u28 28),Z6940,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4735,Z7614,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1847,(R (R (R Z5456 u29 29) u86 86) u93 93),Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z7029,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3690,Z7274,Z139⟩,⟨(R Z1015 u28 28),Z4921,Z7819,(R Z1015 u28 28)⟩,⟨Z2048,(R (R Z5735 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u113 Z2726 113),(R Z6730 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,(R (R Z4006 u29 29) u93 93),(R Z7377 u16 16),Z328⟩,⟨(R u87 Z1199 87),Z5043,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2204 u110 110),Z5865,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2882,(R Z6873 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4516 u29 29) u93 93) u96 96),Z7474,(R u26 Z475 26)⟩,⟨Z1582,(R (R (R Z5316 u29 29) u86 86) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z6248 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3101,Z6959,Z3101,Z3101⟩⟩,⟨⟨Z724,Z4775,Z7641,Z724⟩,⟨Z1876,(R Z5484 u86 86),Z1876,Z1876⟩,⟨(R u113 Z2551 113),Z6468,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,Z7070,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7173 u16 16),(R u65 Z26 65)⟩,⟨(R u78 Z818 78),(R Z4809 u86 86),Z7680,(R u78 Z818 78)⟩,⟨(R u109 Z1936 109),(R (R Z5659 u29 29) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),(R Z6548 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z3764,(R (R Z7306 u16 16) u64 64),Z182⟩,⟨Z1036,Z4951,Z1036,Z1036⟩,⟨Z2068,(R Z5762 u96 96),Z2068,Z2068⟩,⟨(R Z2809 u23 23),(R Z6774 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z359,Z4098,(R Z7410 u64 64),Z359⟩,⟨Z1296,(R Z5218 u86 86),Z1296,Z1296⟩,⟨(R u107 Z2234 107),(R Z6040 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2962 26),Z6905,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4552 u29 29) u93 93),Z7508,(R u107 Z554 107)⟩,⟨Z1755,(R Z5378 u96 96),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6298,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z6981 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7192 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z4856 u29 29) u93 93),Z7719,(R (R Z931 u86 86) u90 90)⟩,⟨Z1976,Z5697,Z1976,Z1976⟩,⟨Z2664,Z6658,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3825,(R Z7332 u16 16),(R u65 Z225 65)⟩,⟨Z1105,(R (R Z5005 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2088,(R Z5782 u96 96),Z2088,Z2088⟩,⟨(R u87 Z2833 87),Z6801,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z388,Z4230,Z7428,Z388⟩,⟨Z1388,(R Z5268 u96 96),Z1388,Z1388⟩,⟨(R u43 Z2250 43),Z6088,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R Z6927 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z607,Z4604,Z7574,Z607⟩,⟨(R u43 Z1789 43),Z5411,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z6338,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u126 Z3292 126),Z7014,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,Z7240,(R u1 Z91 1)⟩,⟨Z986,Z4876,(R Z7763 u28 28),Z986⟩,⟨Z2023,(R (R Z5721 u29 29) u93 93),Z2023,Z2023⟩,⟨Z2681,Z6716,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z282 78),Z3870,(R (R Z7355 u16 16) u28 28),(R u78 Z282 78)⟩,⟨(R u87 Z1185 87),Z5024,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5813,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z6840 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z405,(R Z4346 u86 86),(R Z7450 u28 28),Z405⟩,⟨Z1448,Z5292,Z1448,Z1448⟩,⟨(R u45 Z2300 45),Z6202,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3085,Z6944,Z3085,Z3085⟩⟩,⟨⟨(R u109 Z659 109),Z4742,Z7625,(R u109 Z659 109)⟩,⟨Z1856,(R (R (R Z5460 u29 29) u86 86) u93 93),Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R Z7033 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3708,(R Z7286 u64 64),Z159⟩,⟨Z1019,Z4928,(R Z7829 u64 64),Z1019⟩,⟨Z2052,(R (R Z5740 u29 29) u93 93),Z2052,Z2052⟩,⟨Z2750,Z6744,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z332 87),Z4016,(R Z7384 u16 16),(R u87 Z332 87)⟩,⟨Z1213,Z5053,Z1213,Z1213⟩,⟨(R u43 Z2212 43),Z5970,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2886,(R Z6880 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4524 u29 29) u93 93),Z7479,(R u78 Z496 78)⟩,⟨Z1617,Z5355,Z1617,Z1617⟩,⟨(R u109 Z2326 109),(R (R Z6256 u16 16) u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6964,Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),Z4781,(R Z7647 u28 28),(R Z748 u16 16)⟩,⟨Z1880,(R Z5489 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z6478,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3394,(R Z7081 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3510,(R Z7177 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4839 u96 96),(R Z7684 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,(R Z5664 u96 96),Z1956,Z1956⟩,⟨Z2640,(R Z6562 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z187,Z3774,(R (R Z7310 u16 16) u28 28),Z187⟩,⟨Z1041,(R Z4958 u86 86),Z1041,Z1041⟩,⟨Z2076,(R Z5767 u96 96),Z2076,Z2076⟩,⟨Z2815,Z6780,Z2815,Z2815⟩⟩,⟨⟨Z366,Z4108,Z7415,Z366⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5248 u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z6052,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2983 126),Z6912,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z559,(R Z4560 u96 96),(R (R Z7530 u28 28) u64 64),Z559⟩,⟨Z1770,Z5384,Z1770,Z1770⟩,⟨Z2478,Z6304,Z2478,Z2478⟩,⟨(R Z3235 u64 64),Z6987,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7198,(R u65 Z63 65)⟩,⟨Z936,(R Z4861 u96 96),(R Z7742 u28 28),Z936⟩,⟨(R Z1990 u110 110),(R (R (R Z5708 u29 29) u93 93) u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2669,Z6676,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7337 u16 16),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z5009 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2092,Z5789,Z2092,Z2092⟩,⟨Z2843,Z6814,Z2843,Z2843⟩⟩,⟨⟨Z392,(R (R Z4272 u29 29) u93 93),Z7432,Z392⟩,⟨Z1393,(R Z5273 u96 96),Z1393,Z1393⟩,⟨(R u107 Z2270 107),(R Z6100 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),(R (R Z6931 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z611,Z4636,Z7584,Z611⟩,⟨(R u107 Z1819 107),(R Z5445 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z6348 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3298,Z7019,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R Z7251 u28 28),(R u65 Z115 65)⟩,⟨Z993,Z4884,(R (R Z7768 u28 28) u64 64),Z993⟩,⟨Z2032,(R (R Z5726 u29 29) u93 93),Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z6720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3883,(R (R Z7359 u16 16) u28 28),(R Z296 u86 86)⟩,⟨(R u87 Z1189 87),Z5030,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2175,Z5828,Z2175,Z2175⟩,⟨Z2873,(R Z6862 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),(R Z4366 u86 86),Z7463,(R u65 Z446 65)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5297,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2309 45),(R Z6232 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,Z6948,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z702 78),Z4747,(R Z7629 u64 64),(R u78 Z702 78)⟩,⟨Z1863,(R Z5474 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6442,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7037 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3716,(R Z7293 u16 16),Z165⟩,⟨Z1024,Z4933,Z7838,Z1024⟩,⟨Z2056,(R (R Z5746 u29 29) u93 93),Z2056,Z2056⟩,⟨(R Z2758 u62 62),Z6758,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),Z4048,(R Z7393 u16 16),(R u87 Z336 87)⟩,⟨Z1217,Z5199,Z1217,Z1217⟩,⟨(R u43 Z2221 43),Z5981,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2890,Z6886,Z2890,Z2890⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4530 u29 29) u93 93),Z7483,(R Z509 u90 90)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5365 u29 29) u93 93),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6266 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6968,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z773,Z4791,(R (R Z7651 u28 28) u64 64),Z773⟩,⟨Z1885,(R Z5495 u86 86),Z1885,Z1885⟩,⟨Z2575,(R Z6490 u64 64),Z2575,Z2575⟩,⟨Z3433,(R Z7108 u28 28),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R Z7136 u28 28) u64 64),(R u65 Z19 65)⟩,⟨(R u78 Z805 78),Z4798,Z7669,(R u78 Z805 78)⟩,⟨Z1890,(R Z5507 u86 86),Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z6506,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z174,Z3756,(R Z7299 u16 16),Z174⟩,⟨Z1029,(R Z4942 u96 96),(R Z7848 u64 64),Z1029⟩,⟨Z2061,(R Z5754 u96 96),Z2061,Z2061⟩,⟨(R u126 Z2774 126),(R Z6765 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z344,(R (R Z4078 u29 29) u93 93),Z7399,Z344⟩,⟨(R Z1224 u23 23),Z5205,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2226 107),Z6008,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z6898,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4538 u29 29) u93 93),Z7489,(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5370 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6282 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z6974,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R Z7184 u16 16),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4849 u29 29) u93 93) u96 96),(R Z7691 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨Z2649,Z6616,Z2649,Z2649⟩⟩,⟨⟨Z192,Z3810,(R Z7321 u16 16),Z192⟩,⟨(R u87 Z1084 87),(R (R Z4991 u29 29) u93 93),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2081,(R Z5773 u96 96),Z2081,Z2081⟩,⟨Z2821,Z6787,Z2821,Z2821⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4210 u29 29) u93 93),Z7420,(R Z379 u16 16)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R Z5260 u29 29) u93 93),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u43 Z2243 43),(R Z6064 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z589 u28 28),(R Z4570 u96 96),(R Z7566 u64 64),(R Z589 u28 28)⟩,⟨Z1777,Z5391,Z1777,Z1777⟩,⟨(R Z2483 u110 110),Z6318,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3250,(R Z6995 u28 28),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7226 u64 64),(R u65 Z68 65)⟩,⟨(R Z962 u23 23),(R Z4867 u96 96),(R (R Z7753 u28 28) u64 64),(R Z962 u23 23)⟩,⟨Z1996,(R (R (R Z5713 u29 29) u93 93) u96 96),Z1996,Z1996⟩,⟨Z2674,(R Z6700 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z247,Z3860,(R (R Z7342 u16 16) u64 64),Z247⟩,⟨(R u87 Z1178 87),(R Z5015 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2097,Z5796,Z2097,Z2097⟩,⟨Z2853,Z6824,Z2853,Z2853⟩⟩,⟨⟨Z398,(R (R (R Z4326 u29 29) u86 86) u93 93),Z7439,Z398⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨(R u107 Z2275 107),Z6174,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3052,(R Z6936 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z616,Z4692,(R (R Z7596 u28 28) u64 64),Z616⟩,⟨Z1837,(R Z5453 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3315 u96 96),Z7024,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7266,(R u65 Z127 65)⟩,⟨Z1002,Z4898,(R Z7814 u64 64),Z1002⟩,⟨Z2044,(R (R Z5732 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6727,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z318,Z3976,(R Z7373 u16 16),Z318⟩,⟨(R u87 Z1195 87),Z5038,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2201,Z5856,Z2201,Z2201⟩,⟨Z2879,Z6870,Z2879,Z2879⟩⟩,⟨⟨Z463,(R Z4476 u96 96),Z7468,Z463⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z6242 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3098,Z6956,Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4772,Z7637,(R u94 (R u78 Z711 78) 94)⟩,⟨Z1870,(R Z5480 u86 86),Z1870,Z1870⟩,⟨(R u49 Z2532 49),(R Z6456 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R (R Z7058 u16 16) u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7160,(R u65 Z23 65)⟩,⟨Z812,(R Z4805 u86 86),Z7676,Z812⟩,⟨(R u109 Z1925 109),(R (R Z5656 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R Z6532 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z178,Z3761,(R Z7303 u16 16),Z178⟩,⟨Z1033,Z4946,Z1033,Z1033⟩,⟨Z2065,(R Z5758 u96 96),Z2065,Z2065⟩,⟨Z2790,(R Z6771 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z354,Z4088,Z7406,Z354⟩,⟨Z1246,(R Z5213 u86 86),Z1246,Z1246⟩,⟨(R u107 Z2230 107),Z6034,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4549 u29 29) u93 93),Z7501,(R u107 Z547 107)⟩,⟨Z1731,(R Z5375 u96 96),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6291 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z6978,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z7188,(R u1 Z40 1)⟩,⟨Z906,(R (R Z4853 u29 29) u93 93),Z7710,Z906⟩,⟨Z1972,Z5687,Z1972,Z1972⟩,⟨Z2660,Z6638,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R Z7328 u16 16),(R u1 Z200 1)⟩,⟨Z1099,(R (R (R Z5002 u29 29) u93 93) u96 96),Z1099,Z1099⟩,⟨Z2085,(R Z5778 u96 96),Z2085,Z2085⟩,⟨(R u87 Z2828 87),(R Z6792 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z385,Z4220,(R Z7424 u28 28),Z385⟩,⟨(R Z1383 u28 28),(R (R Z5264 u29 29) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2247 43),Z6078,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z6924 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z599,(R Z4578 u96 96),Z7571,Z599⟩,⟨Z1781,Z5399,Z1781,Z1781⟩,⟨(R u49 Z2495 49),Z6332,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3262,(R Z6999 u28 28),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z7236,Z87⟩,⟨Z971,Z4871,(R (R Z7758 u28 28) u64 64),Z971⟩,⟨Z2020,(R (R Z5718 u29 29) u93 93),Z2020,Z2020⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨Z270,Z3864,(R Z7351 u16 16),Z270⟩,⟨(R u87 Z1182 87),Z5021,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2101,Z5806,Z2101,Z2101⟩,⟨(R Z2865 u64 64),Z6833,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z402,(R Z4337 u86 86),(R Z7447 u28 28),Z402⟩,⟨Z1411,Z5287,Z1411,Z1411⟩,⟨Z2294,Z6188,Z2294,Z2294⟩,⟨(R (R Z3077 u28 28) u64 64),Z6941,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4736 u86 86),(R Z7617 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1849,(R (R (R Z5457 u29 29) u86 86) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2520 113),(R Z6410 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3320,(R Z7030 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z7279,Z141⟩,⟨Z1016,(R Z4922 u86 86),(R Z7822 u64 64),Z1016⟩,⟨Z2049,(R (R Z5737 u29 29) u93 93),Z2049,Z2049⟩,⟨Z2731,(R Z6732 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4008 u29 29) u93 93),(R Z7379 u16 16),(R u87 Z329 87)⟩,⟨(R u87 Z1200 87),Z5044,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2205,Z5870,Z2205,Z2205⟩,⟨Z2883,(R Z6877 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4518 u29 29) u93 93),Z7475,(R u78 Z486 78)⟩,⟨Z1591,(R Z5324 u86 86),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z6250 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,Z6960,Z3102,Z3102⟩⟩,⟨⟨Z738,Z4777,(R Z7642 u64 64),Z738⟩,⟨Z1877,(R Z5485 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2552 113),Z6470,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7174 u16 16),(R u65 Z27 65)⟩,⟨Z821,(R Z4810 u86 86),(R Z7681 u64 64),Z821⟩,⟨Z1939,(R (R Z5660 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2626,(R Z6550 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z184,Z3765,(R Z7307 u16 16),Z184⟩,⟨Z1037,(R Z4954 u86 86),Z1037,Z1037⟩,⟨Z2069,(R Z5763 u96 96),Z2069,Z2069⟩,⟨(R Z2810 u23 23),(R Z6775 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z360,Z4100,Z7411,Z360⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5219 u86 86),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2235 107),Z6042,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2973 126),(R Z6907 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4554 u96 96),(R Z7511 u64 64),(R u107 Z556 107)⟩,⟨Z1756,(R Z5379 u96 96),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z6300,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z6982 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7194,(R u1 Z44 1)⟩,⟨(R Z932 u86 86),(R (R Z4858 u29 29) u93 93),Z7728,(R Z932 u86 86)⟩,⟨Z1979,Z5698,Z1979,Z1979⟩,⟨Z2665,Z6660,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R (R Z7333 u16 16) u28 28),(R u65 Z226 65)⟩,⟨Z1107,(R (R Z5006 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2089,(R Z5783 u96 96),Z2089,Z2089⟩,⟨Z2834,Z6806,Z2834,Z2834⟩⟩,⟨⟨Z389,Z4232,Z7429,Z389⟩,⟨Z1389,(R Z5269 u96 96),Z1389,Z1389⟩,⟨(R u43 Z2251 43),Z6094,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R Z6928 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z608,Z4608,Z7575,Z608⟩,⟨(R u43 Z1801 43),Z5412,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2508 113),Z6342,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u126 Z3293 126),(R Z7015 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z7244,(R u1 Z99 1)⟩,⟨Z989,Z4878,(R Z7764 u28 28),Z989⟩,⟨Z2025,(R (R Z5722 u29 29) u93 93),Z2025,Z2025⟩,⟨(R u49 Z2682 49),Z6717,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3875,(R (R Z7356 u16 16) u28 28),(R u78 Z284 78)⟩,⟨(R u87 Z1186 87),Z5025,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5815,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R Z6842 u28 28),Z2870,Z2870⟩⟩,⟨⟨Z406,(R Z4354 u86 86),(R Z7451 u28 28),Z406⟩,⟨Z1449,Z5293,Z1449,Z1449⟩,⟨(R u45 Z2301 45),Z6206,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3087,(R Z6945 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z698 78),Z4743,(R Z7626 u64 64),(R u78 Z698 78)⟩,⟨Z1858,(R (R (R Z5461 u29 29) u86 86) u93 93),Z1858,Z1858⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7034,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3712,Z7288,Z160⟩,⟨Z1020,Z4929,Z7833,Z1020⟩,⟨Z2053,(R (R Z5742 u29 29) u93 93),Z2053,Z2053⟩,⟨(R Z2755 u62 62),(R Z6748 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z333,Z4020,(R (R Z7387 u16 16) u64 64),Z333⟩,⟨Z1214,Z5055,Z1214,Z1214⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,(R Z6883 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4526 u29 29) u93 93),Z7480,(R u78 Z498 78)⟩,⟨(R u87 Z1618 87),Z5357,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),(R Z6262 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3127 u29 29) u62 62),Z6965,(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4783,(R Z7648 u28 28),(R Z749 u16 16)⟩,⟨Z1881,(R Z5490 u86 86),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6482,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3395,Z7095,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R (R Z7178 u16 16) u28 28),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4840,(R Z7686 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1959,(R Z5666 u96 96),Z1959,Z1959⟩,⟨Z2645,(R Z6564 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z188,Z3793,(R Z7316 u16 16),Z188⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z4959 u86 86),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2077,(R Z5768 u96 96),Z2077,Z2077⟩,⟨(R u87 Z2817 87),Z6781,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z372,Z4120,Z7416,Z372⟩,⟨(R u26 Z1315 26),Z5249,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2239 107),Z6054,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2984 126),Z6913,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z565,(R Z4562 u96 96),Z7548,Z565⟩,⟨Z1771,Z5385,Z1771,Z1771⟩,⟨Z2479,Z6306,Z2479,Z2479⟩,⟨(R Z3236 u64 64),Z6988,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7201 u64 64),(R u65 Z64 65)⟩,⟨(R Z957 u23 23),(R Z4862 u96 96),(R Z7743 u28 28),(R Z957 u23 23)⟩,⟨(R Z1991 u110 110),(R (R (R Z5709 u29 29) u93 93) u96 96),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7338 u16 16),(R u65 Z233 65)⟩,⟨(R Z1121 u30 30),(R (R Z5011 u29 29) u93 93),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2093,Z5790,Z2093,Z2093⟩,⟨Z2844,(R Z6817 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z393,(R Z4274 u96 96),(R Z7433 u64 64),Z393⟩,⟨Z1394,(R Z5274 u96 96),Z1394,Z1394⟩,⟨(R u107 Z2271 107),Z6110,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),Z6932,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z612,Z4648,(R Z7587 u64 64),Z612⟩,⟨(R u107 Z1827 107),(R Z5446 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3301 126),Z7020,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,(R Z7253 u28 28),(R u65 Z116 65)⟩,⟨Z995,Z4885,Z7798,Z995⟩,⟨Z2034,(R (R Z5727 u29 29) u93 93),Z2034,Z2034⟩,⟨(R u113 Z2712 113),(R Z6721 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z3884,(R (R Z7360 u16 16) u28 28),Z300⟩,⟨(R u87 Z1190 87),Z5032,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2176,Z5834,Z2176,Z2176⟩,⟨Z2875,Z6863,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),(R Z4368 u86 86),Z7464,(R u65 Z449 65)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5299,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u45 Z2310 45),(R Z6234 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3094,(R Z6949 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4748,(R Z7631 u64 64),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1864,(R Z5475 u86 86),Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R Z6446 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R Z7053 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z166,Z3719,(R Z7294 u16 16),Z166⟩,⟨Z1025,Z4934,(R Z7839 u64 64),Z1025⟩,⟨Z2057,(R (R Z5747 u29 29) u93 93),Z2057,Z2057⟩,⟨(R u126 Z2762 126),Z6760,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4054,(R (R Z7394 u16 16) u64 64),(R u87 Z340 87)⟩,⟨Z1218,Z5200,Z1218,Z1218⟩,⟨(R u43 Z2222 43),Z5982,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2891,Z6887,Z2891,Z2891⟩⟩,⟨⟨Z512,(R (R Z4531 u29 29) u93 93),Z7484,Z512⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5366 u29 29) u93 93),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6270 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),Z6969,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z774,Z4792,Z7662,Z774⟩,⟨Z1886,(R Z5496 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R Z6492 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,Z7111,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36889 ok36889)
