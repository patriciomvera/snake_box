import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s37434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641238713) (lf 6789167512429386874900) (lf 57349)) (node (lf 128104447402121) (lf 11543085091) (lf 9445615774628938547260) (lf 128104447402121)) (node (lf 4362575929) (lf 9150341752166807830558) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 1153037514493132842) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 70926620958785) (lf 8707664933691781955620) (lf 110510650499207)) (node (lf 16040583311) (lf 927851487487967304) (lf 16040583311) (lf 16040583311)) (node (lf 114912455614601) (lf 7527172394363048755240) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 6936714436824497684488) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3326251) (lf 1098971775351783466) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 6863008529720864587792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523156041) (lf 9371873833230728282170) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726061) (lf 738671705165299724) (lf 15906726061) (lf 15906726061))) (node (node (lf 6510092305) (lf 3473761) (lf 1044949469739221040) (lf 6510092305)) (node (lf 102816351084699) (lf 113261241024556) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098995421161226388) (lf 122606552645644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347153) (lf 1153019369732063244) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1204363) (lf 8255266875) (lf 6936804515414115024916) (lf 1204363)) (node (lf 12550774955) (lf 14228676692) (lf 8560226103384309628990) (lf 12550774955)) (node (lf 140750441922744) (lf 7379535385880762466334) (lf 140750441922744) (lf 140750441922744)) (node (lf 876645) (lf 950362887414054962) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 141303956250849) (lf 9445579732637779984420) (lf 10403045515)) (node (lf 11216124835161333661736) (lf 1144046257687216240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5302231115) (lf 9150404810258172526636) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 846751500763267080) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3522875) (lf 9445579735936314867754) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 7527172381168909221904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192777) (lf 8265069192104676802624) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 828752495148040204) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 125905424130181) (lf 3244397) (lf 8707691962986127622194) (lf 125905424130181)) (node (lf 12953559227) (lf 109963645616186) (lf 12953559227) (lf 12953559227)) (node (lf 1728711) (lf 134155384815628) (lf 1728711) (lf 1728711)) (node (lf 8121131123) (lf 1062957271447273484) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 4630814725) (lf 17248985325) (lf 8781713109969049321492) (lf 4630814725)) (node (lf 59927477723179) (lf 1008913529518686238) (lf 8781713142954398154832) (lf 59927477723179)) (node (lf 125908377215173) (lf 8855337962174994251806) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1062972120357503038) (lf 1990819) (lf 1990819))) (node (node (lf 43431850270727) (lf 3293449) (lf 828753594659766310) (lf 43431850270727)) (node (lf 1089971177395601554) (lf 136349106503696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100344827939109294114897932) (lf 9150512896649229615148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 7231970428395444469768) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1269787) (lf 3227975) (lf 936846584397054000) (lf 1269787)) (node (lf 136901614297257) (lf 9372026932528314974224) (lf 136901614297257) (lf 136901614297257)) (node (lf 114912724066449) (lf 9150503904843137646664) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017742) (lf 1071947978161569804) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 127005875314855) (lf 3424633) (lf 9445831941913494585394) (lf 127005875314855)) (node (lf 69823216705591) (lf 112163608428616) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901705) (lf 950352990869733412) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 6936714440123032567822) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13355786375) (lf 115457101795695841518534718) (lf 8707628904894762926116) (lf 13355786375)) (node (lf 130304812884133) (lf 1008913530458210348) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503843527) (lf 9150666011339979096094) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 936823494652559368) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3522847) (lf 9445579733737291612198) (lf 7600770206283894702214)) (node (lf 3825508373) (lf 7084306408210998558736) (lf 3825508373) (lf 3825508373)) (node (lf 100949364644900102929432590) (lf 9150503894947532996662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 9445669789237164769288) (lf 15906726091) (lf 15906726091))) (node (node (lf 12617728148) (lf 3375445) (lf 936852081955274800) (lf 12617728148)) (node (lf 34638576050203) (lf 100066832859176) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745107) (lf 9372026966613175435342) (lf 1745107) (lf 1745107)) (node (lf 70926084153425) (lf 101158828245004) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 57727112241161) (lf 10939924496) (lf 8781695115361749106744) (lf 57727112241161)) (node (lf 12819325087) (lf 139651802185806) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 1153044111160246308) (lf 1827019) (lf 1827019)) (node (lf 70926621122617) (lf 8707745986390446866446) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 548871) (lf 141303956054201) (lf 801722100888240148) (lf 548871)) (node (lf 128105521160329) (lf 12215148598) (lf 9445669817824467091516) (lf 128105521160329)) (node (lf 4362543153) (lf 7527046288075924013086) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 116011093688368) (lf 1826975) (lf 1826975))) (node (node (lf 110512261111941) (lf 17249067249) (lf 7010591500505180471332) (lf 110512261111941)) (node (lf 130854635782286) (lf 1144024269602144328) (lf 130854635782286) (lf 130854635782286)) (node (lf 128107668906181) (lf 8855355982071061905448) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 747672308155727880) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3244337) (lf 8707664936990316838954) (lf 114908697059465)) (node (lf 101717107957911) (lf 7084387473004291375120) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 9371954898024021098554) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 801722100888010764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 352291) (lf 3162467) (lf 1153035862406725680) (lf 352291)) (node (lf 9224227824150620029082) (lf 136350985551916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729111) (lf 14965669900) (lf 729111) (lf 729111)) (node (lf 1153054011731837136) (lf 1098979471933243404) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1597587) (lf 2056379) (lf 9002839851673342902292) (lf 1597587)) (node (lf 15772115115) (lf 16107724912) (lf 9003074061943710777406) (lf 15772115115)) (node (lf 581699) (lf 8855274911780210950174) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 936849883133509688) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 9482770504547611443392) (lf 8560226089090658467876) (lf 13624500363)) (node (lf 91882494649641645356941328) (lf 86871082516496) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15772278987) (lf 7527136367765052981292) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 1062924286098276360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408787) (lf 3350935) (lf 8707746001783609655338) (lf 14295408787)) (node (lf 4362543159) (lf 7600977371862391160848) (lf 4362543159) (lf 4362543159)) (node (lf 101553901283135817486237712) (lf 8855392024062220468288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194347) (lf 1044925280483049484) (lf 16175194347) (lf 16175194347))) (node (node (lf 1026913085091496068) (lf 3211631) (lf 8560136024794692288562) (lf 1026913085091496068)) (node (lf 12953559213) (lf 123157785346106) (lf 12953559213) (lf 12953559213)) (node (lf 2023647) (lf 950352989393338382) (lf 2023647) (lf 2023647)) (node (lf 13724918087124272316500) (lf 1062963868517138444) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 11074183301) (lf 140754267570412) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 59926672416805) (lf 1008898686447255592) (lf 9445831973799331790956) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 8855355976573503766558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1062977070374420584) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 3244301) (lf 1062940778772693030) (lf 87420906365067)) (node (lf 3825623077) (lf 6715326490739862650896) (lf 3825623077) (lf 3825623077)) (node (lf 130306155323589) (lf 9371954890327439704108) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 8781496930589865377800) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269899) (lf 3457353) (lf 1098976173398310960) (lf 1269899)) (node (lf 136352328261814) (lf 100066161770526) (lf 136352328261814) (lf 136352328261814)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 801734195516096524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 127005875298439) (lf 3187075) (lf 8560136028093227171896) (lf 127005875298439)) (node (lf 11732696719620923899934) (lf 131954818023496) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101272265) (lf 122606552743972) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 6567806580245934718990) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11208417415) (lf 9445881521099197104318) (lf 828752495148138532) (lf 11208417415)) (node (lf 129754989961386) (lf 1008908582051905594) (lf 129754989961386) (lf 129754989961386)) (node (lf 57729796874309) (lf 9150359772062875484200) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1152996279987568648) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 3227941) (lf 8707800042780114944038) (lf 26939175854093)) (node (lf 7852236837) (lf 8264898028930557345808) (lf 7852236837) (lf 7852236837)) (node (lf 114912858300559) (lf 8855446061760190873654) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 9445795890026731372552) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080563215) (lf 3359063) (lf 1098981670956531760) (lf 2080563215)) (node (lf 94905178124558541550600218) (lf 112161460944936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1744981) (lf 9372062998708729348180) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 114354578391052) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 31338833158153) (lf 878294295977984016) (lf 9003074058645175894072) (lf 31338833158153)) (node (lf 140200551833759) (lf 139652204838996) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 116009885630506) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445950943288) (lf 9445777878926756741134) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1138821) (lf 9445854497302812229816) (lf 1044916484390125588) (lf 1138821)) (node (lf 1044936279962468488) (lf 12885426211) (lf 8781713131959281877052) (lf 1044936279962468488)) (node (lf 96718788228421268288241712) (lf 9371720695450234617886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106390194929471084095537232) (lf 129756532932656) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 7379454313395251101828) (lf 141304358904033) (lf 9002839860469435924516) (lf 7379454313395251101828)) (node (lf 62125695672361) (lf 1117004870861127756) (lf 62125695672361) (lf 62125695672361)) (node (lf 128107132035209) (lf 9150593959243499175976) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13959831694) (lf 3391797) (lf 8707691958588081111082) (lf 13959831694)) (node (lf 135802505339063) (lf 9150422809263519252496) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412305) (lf 8265042170506912530496) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 1044916484389896204) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1400995) (lf 3342691) (lf 1153049056546455600) (lf 1400995)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 581655) (lf 122607894986764) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 936852081955274764) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 16846315707) (lf 9445579723841686962196) (lf 1409359877)) (node (lf 26941055131685) (lf 17047249022) (lf 9445669822222513602628) (lf 26941055131685)) (node (lf 1613893) (lf 7600923336363444011038) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1098994319904112696) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3252619) (lf 9445777891021384646692) (lf 42334217707533)) (node (lf 3959840787) (lf 102264245534736) (lf 3959840787) (lf 3959840787)) (node (lf 42336231399437) (lf 8855337969871575646252) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 7674647250169005228040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3691241495) (lf 3473729) (lf 8781713122063677227050) (lf 3691241495)) (node (lf 66524816023607) (lf 9371864802941729341456) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 1153011673150554124) (lf 17114734831) (lf 17114734831))) (node (node (lf 10847144912192706764834) (lf 3441009) (lf 9002866889763781591090) (lf 10847144912192706764834)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 116008409235476) (lf 2023575) (lf 2023575)) (node (lf 16712114405) (lf 1099005860212703244) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1105927) (lf 140753864851644) (lf 8707610890496253411364) (lf 1105927)) (node (lf 33538124849165) (lf 837764092583575587) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 8855364983772758523934) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 666607512983797768) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431687) (lf 3211535) (lf 6936804525309719674918) (lf 113809185431687)) (node (lf 4094058517) (lf 7526983229984559317008) (lf 4094058517) (lf 4094058517)) (node (lf 129756131049668) (lf 7084387493895012302902) (lf 129756131049668) (lf 129756131049668)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227))) (node (node (lf 12550660251) (lf 3457357) (lf 936849882931986480) (lf 12550660251)) (node (lf 1531963) (lf 112160789856286) (lf 1531963) (lf 1531963)) (node (lf 8855446076609906966728) (lf 8855446073854818779212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084202577) (lf 882798990016725004) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 31338833174565) (lf 3383707) (lf 9445579743632896262200) (lf 31338833174565)) (node (lf 12953575607) (lf 123158993305676) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 950362886474530852) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 882783596853985294) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40134926016521) (lf 70927023808625) (lf 1044925280483147812) (lf 40134926016521)) (node (lf 11476983951) (lf 918841539252813888) (lf 11476983951) (lf 11476983951)) (node (lf 99135754527527676485877828) (lf 9371783751342576058408) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3211559) (lf 828755793683021866) (lf 44531361898505)) (node (lf 11363716799950966112292) (lf 6715389541134645952528) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 131405532717199) (lf 7600923351756606799930) (lf 131405532717199) (lf 131405532717199)) (node (lf 59930564993069) (lf 765690004797243404) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 999886538786652302) (lf 3539287) (lf 1044939574134423600) (lf 999886538786652302)) (node (lf 103916399648939) (lf 131952670539816) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632852) (lf 9372063014101892137072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279994892218925104) (lf 134148203610124) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 57728186064937) (lf 918841536031588368) (lf 7674701321951836094524) (lf 57728186064937)) (node (lf 35738356260913) (lf 136355548954736) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056347) (lf 950362886877184042) (lf 2056347) (lf 2056347)) (node (lf 113643749955257345633878072) (lf 6936714443421567451156) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 1153002877057630228) (lf 1138823)) (node (lf 10994520700901422022666) (lf 13423370312) (lf 9445831947411052724284) (lf 10994520700901422022666)) (node (lf 141300197728441) (lf 8264961087021922041886) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668568) (lf 134155384815664) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1138699) (lf 17249018049) (lf 7674692301558441803812) (lf 1138699)) (node (lf 62126769446953) (lf 1117015865977405536) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262138234951729288) (lf 9372062974519473537064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 7674611221371986198536) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 3506487) (lf 7674692304856976687146) (lf 10134659219)) (node (lf 105015642841239) (lf 8265006115321614434320) (lf 105015642841239) (lf 105015642841239)) (node (lf 44535388905489) (lf 8265060184905422045248) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438324303) (lf 747687700647411724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6778331173) (lf 3309929) (lf 1153055653616320560) (lf 6778331173)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 1827033) (lf 122608297689100) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 1098981670956531724) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483134469) (lf 17249034429) (lf 8707800032884510294036) (lf 2483134469)) (node (lf 33538124898341) (lf 878307491057238046) (lf 9003074065242245660740) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 9150449838557864919070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153024867290570812) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270329483274) (lf 3514795) (lf 9445831934216913190948) (lf 9887797121270329483274)) (node (lf 133603213631667) (lf 113259361976336) (lf 133603213631667) (lf 133603213631667)) (node (lf 59928551661581) (lf 8855355984270085161004) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 7674674271766769500168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546503) (lf 3195205) (lf 828760191729549360) (lf 10671546503)) (node (lf 8120639529) (lf 8855446040869469945872) (lf 8120639529) (lf 8120639529)) (node (lf 123709085573265) (lf 9372062987713613070400) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 828753594659684364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282306727) (lf 3178869) (lf 8781695112063214223410) (lf 12282306727)) (node (lf 35738356211743) (lf 123158187999296) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973385289) (lf 1004403881905946644) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 1153051255569743884) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4764852231) (lf 115457138711704186634747998) (lf 6789167521225479897124) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 918828887084204067) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 9371900839435329765406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 801715503818178568) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3359007) (lf 7231970444888118886438) (lf 10671480971)) (node (lf 7852154901) (lf 9150296708473952649232) (lf 7852154901) (lf 7852154901)) (node (lf 61028331806735) (lf 9371783759039157452854) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255266859) (lf 8560226073697495678984) (lf 8255266859) (lf 8255266859))) (node (node (lf 12617728148) (lf 3440975) (lf 1098979471933243440) (lf 12617728148)) (node (lf 33539064487963) (lf 131951999451166) (lf 33539064487963) (lf 33539064487963)) (node (lf 8855446076609906933904) (lf 9372026965513663807564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 1071950177184858124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26940786663433) (lf 3506559) (lf 9002866893062316474424) (lf 26940786663433)) (node (lf 17114341567) (lf 116562057658446) (lf 17114341567) (lf 17114341567)) (node (lf 1007699) (lf 1062965521542905892) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363702) (lf 7231970431693979353102) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9740205152082650513412) (lf 70927023743041) (lf 1153011673150652452) (lf 9740205152082650513412)) (node (lf 16040419471) (lf 1080971125838446656) (lf 16040419471) (lf 16040419471)) (node (lf 114912455614661) (lf 8265006128515753967656) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3162411) (lf 936842186350526506) (lf 26939175837705)) (node (lf 34638307680295) (lf 7600833256674315042832) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297806) (lf 9150449853951027707962) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 936826793187459084) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 8191210140077751713934) (lf 3318163) (lf 1062957271447273520) (lf 8191210140077751713934)) (node (lf 138001394393259) (lf 102266124582956) (lf 138001394393259) (lf 138001394393259)) (node (lf 1098997070630109380) (lf 1004417075240370184) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074449) (lf 882803388063301644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 92919941079177) (lf 1116982327450206224) (lf 9445588753031174275132) (lf 92919941079177)) (node (lf 4362592305) (lf 7084306415907579953182) (lf 4362592305) (lf 4362592305)) (node (lf 6241820749) (lf 1044951123436044330) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456441) (lf 9445471637450629873684) (lf 136905775456441) (lf 136905775456441)))))) (node (node (node (node (node (lf 90117) (lf 136905641107641) (lf 8707628896098669903892) (lf 90117)) (node (lf 101716168319113) (lf 11544059948) (lf 8560226102284798001212) (lf 101716168319113)) (node (lf 4362575921) (lf 9371702681051725103134) (lf 4362575921) (lf 4362575921)) (node (lf 1843423) (lf 122607492284464) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 70926084087873) (lf 9002812838871671652388) (lf 110512261111943)) (node (lf 104465014505614) (lf 1008916280780783688) (lf 104465014505614) (lf 104465014505614)) (node (lf 128106595147913) (lf 7822320299542938452008) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 7674584199774221926408) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 3457325) (lf 1153014971685535786) (lf 3288473609)) (node (lf 93696104730988573316399126) (lf 7084369458605781860368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750412365) (lf 9150539925943575281722) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 747678904554258444) (lf 16175177957) (lf 16175177957))) (node (node (lf 158333969612816) (lf 3490145) (lf 1062963868517138480) (lf 158333969612816)) (node (lf 138001260109995) (lf 116559775957036) (lf 138001260109995) (lf 138001260109995)) (node (lf 729171) (lf 116009885581324) (lf 729171) (lf 729171)) (node (lf 141303419314385) (lf 846777889042399244) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 2089211) (lf 7010591491709087449108) (lf 1335435)) (node (lf 11611234443) (lf 15033720928) (lf 8707908142365311565886) (lf 11611234443)) (node (lf 140750441906360) (lf 7527109338470707314718) (lf 140750441906360) (lf 140750441906360)) (node (lf 827459) (lf 1062965522482430002) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 141303956250817) (lf 8707718976887310499876) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 1144046259834699888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 13893214411) (lf 7600896322462261133356) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 855758700152225800) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 3178813) (lf 8560145027595900534826) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7600959357463881646096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750363153) (lf 8855365002464456196160) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540430) (lf 846766893925957644) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 774711505958748292) (lf 3309933) (lf 9002839868166017318962) (lf 774711505958748292)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 2023635) (lf 140751649374220) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 1071964470836232204) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 10000343173) (lf 17248985277) (lf 9003074038853966594068) (lf 10000343173)) (node (lf 59926403964941) (lf 1116982328389730334) (lf 9445795929609149972560) (lf 59926403964941)) (node (lf 117111478853765) (lf 9150485867354883948574) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1044951125180874820) (lf 1597603) (lf 1597603))) (node (node (lf 43432789811215) (lf 3326217) (lf 846767993437683750) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 139647641436176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912724082885) (lf 9150539918246993887276) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 7674692286165279014920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3959676955) (lf 3375433) (lf 1044932977064558640) (lf 3959676955)) (node (lf 136902151184553) (lf 9372062961325334003728) (lf 136902151184553) (lf 136902151184553)) (node (lf 132506252353741) (lf 8265069196502723313736) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1098969576328445964) (lf 1974385) (lf 1974385))) (node (node (lf 127004935774343) (lf 3449251) (lf 7010609525898806263864) (lf 127004935774343)) (node (lf 69823216705567) (lf 113263120072776) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 1004396186398179364) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 8707601871202370748430) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134610055) (lf 141304358887615) (lf 9002776810074652622884) (lf 10134610055)) (node (lf 103365704237220) (lf 1144008874291871788) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893165191) (lf 9372026940224896368670) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 1062924286097981448) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3244321) (lf 8707718977986822127654) (lf 1187857)) (node (lf 7852204069) (lf 7379454313390888255504) (lf 7852204069) (lf 7852204069)) (node (lf 100949364644899552838074382) (lf 9150512902146787754038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 9445777875628221857800) (lf 15906726059) (lf 15906726059))) (node (node (lf 1540244) (lf 3391829) (lf 1044938474622779440) (lf 1540244)) (node (lf 94902964506261946789871642) (lf 102265856147496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728707) (lf 8855446078252865290324) (lf 1728707) (lf 1728707)) (node (lf 70926084153393) (lf 103358119936012) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31339370061861) (lf 9664225296) (lf 9003056044246666379320) (lf 31339370061861)) (node (lf 17114325179) (lf 123159530176596) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 950352991003951142) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 8707800029585975410702) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 548875) (lf 136904835801273) (lf 828743699055116308) (lf 548875)) (node (lf 828755251310133384) (lf 13087719478) (lf 8781695117560772362300) (lf 828755251310133384)) (node (lf 70922862534705) (lf 8264916051025648255006) (lf 70922862534705) (lf 70922862534705)) (node (lf 1843297) (lf 122608163455024) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 17249067233) (lf 7674674287159932289060) (lf 110512261177481)) (node (lf 130854635749518) (lf 927853686511222860) (lf 130854635749518) (lf 130854635749518)) (node (lf 119310502109321) (lf 9150503887250951602216) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731948680) (lf 3309873) (lf 9002812842170206535722) (lf 9731948680)) (node (lf 135802102669491) (lf 7527109330774125920272) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843434569) (lf 9372026955618059157562) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 828743699054886924) (lf 15906676941) (lf 15906676941))) (node (node (lf 417827) (lf 3195235) (lf 1062977062656868400) (lf 417827)) (node (lf 9224227824150619963546) (lf 139649520484396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 680007) (lf 116010422517772) (lf 680007) (lf 680007)) (node (lf 1153054011731804368) (lf 1153022668266995724) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 7158066364012550996100) (lf 17114816755) (lf 9445561709443177447444) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 16644333688) (lf 9445795919713545322558) (lf 15771984011)) (node (lf 1614019) (lf 9371783745845017919518) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1004417078461595704) (lf 1925349) (lf 1925349))) (node (node (lf 909820593553129611) (lf 3187075) (lf 8707800041680603316260) (lf 909820593553129611)) (node (lf 1466419) (lf 92368640737296) (lf 1466419) (lf 1466419)) (node (lf 13893197963) (lf 7527172396562072010796) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1071931485487235080) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295408773) (lf 3375425) (lf 8707800044979138199594) (lf 14295408773)) (node (lf 3825655849) (lf 8265060158517142978576) (lf 3825655849) (lf 3825655849)) (node (lf 114912858317001) (lf 9150539929242110165056) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1062939679260966924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1026915284114751620) (lf 3244399) (lf 9002857882564526833714) (lf 1026915284114751620)) (node (lf 12953559213) (lf 131953878499386) (lf 12953559213) (lf 12953559213)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 16712114419) (lf 1071971067906097164) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 13221666949) (lf 140754267570364) (lf 6936723459416915230756) (lf 13221666949)) (node (lf 33538393350157) (lf 1008913530189774888) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412634141899923931268) (lf 9150503881753393463326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1099008065611399276) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956875) (lf 3293453) (lf 1098969576328527910) (lf 9731956875)) (node (lf 3825623061) (lf 6862900443329807499280) (lf 3825623061) (lf 3825623061)) (node (lf 1062963875027697860) (lf 9150666019036560490540) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150634525732254580904) (lf 9445579717244617195528) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1532059) (lf 3490121) (lf 1153019369732063280) (lf 1532059)) (node (lf 136351858475176) (lf 102265185058846) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709085524113) (lf 9150666034429723279432) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 828755793682972684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8486322021408760414342) (lf 3219847) (lf 8707709980683172020280) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 136352864600136) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711950553) (lf 950357388916310052) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 6936741461720796839950) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13356032135) (lf 9445881518900173848766) (lf 846766893926055972) (lf 13356032135)) (node (lf 1062952877763674276) (lf 1008913531397734458) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 8264961092519480180776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 639585917098639368) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3309861) (lf 9003074048749571244070) (lf 44531361898509)) (node (lf 7852236821) (lf 8855193839290336739344) (lf 7852236821) (lf 7852236821)) (node (lf 131405666967751) (lf 9150593966940080570422) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 666610811518697484) (lf 15772246187) (lf 15772246187))) (node (node (lf 4228112399) (lf 3424599) (lf 1153024867290284080) (lf 4228112399)) (node (lf 94905178124557991190806554) (lf 113260972589096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184944) (lf 127550328537100) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 57728185999397) (lf 837759150552727568) (lf 9445795916415010439224) (lf 57728185999397)) (node (lf 17114325151) (lf 131956428636256) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 122606955397162) (lf 1728667) (lf 1728667)) (node (lf 113643749955258445950812216) (lf 6272631656766815633428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 1204357) (lf 9187586568371679461560) (lf 1062930883168043028) (lf 1204357)) (node (lf 1044936279962452104) (lf 12886237248) (lf 9445795918614033694780) (lf 1044936279962452104)) (node (lf 106115691421881) (lf 6863008537417445982238) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 129757338239024) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900812293645844612) (lf 141304358904001) (lf 9445561718239270469668) (lf 900812293645844612)) (node (lf 35737416605713) (lf 1080980471888609364) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443769540) (lf 9371954888128416448552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 9445480638052814864392) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114358941237384) (lf 3359031) (lf 9002839863767970807850) (lf 114358941237384)) (node (lf 101717107859607) (lf 9371783738148436525072) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843434513) (lf 8855337980866691924032) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1062930883167813644) (lf 1957999) (lf 1957999))) (node (node (lf 1466531) (lf 3178857) (lf 1071986461069115440) (lf 1466531)) (node (lf 4362575931) (lf 112162400469046) (lf 4362575931) (lf 4362575931)) (node (lf 974871) (lf 116011093688332) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 1044938474622779404) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 16846250171) (lf 8707718968091217477652) (lf 2483101701)) (node (lf 33538393350187) (lf 837759151492251678) (lf 8707908145663846449220) (lf 33538393350187)) (node (lf 46734412161093) (lf 7822284265248361283614) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1153037515432656952) (lf 1925351) (lf 1925351))) (node (node (lf 9887652990688889487364) (lf 3293443) (lf 8781713118765142343716) (lf 9887652990688889487364)) (node (lf 7718002739) (lf 105562780467216) (lf 7718002739) (lf 7718002739)) (node (lf 59928820162629) (lf 9150485875051465343020) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 8707664918298619166728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691175943) (lf 3522881) (lf 9003074050948594499626) (lf 3691175943)) (node (lf 66524279136297) (lf 8855364976076177129488) (lf 66524279136297) (lf 66524279136297)) (node (lf 132505178595529) (lf 9371954901322555981888) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 765703198936973324) (lf 16175194319) (lf 16175194319))) (node (node (lf 10847144904496058220550) (lf 3457393) (lf 8707746006181656166450) (lf 10847144904496058220550)) (node (lf 35738356244535) (lf 112163071557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 122605479002132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114389) (lf 1153049056546455564) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1006706695) (lf 2089087) (lf 9445480653445977653284) (lf 1006706695)) (node (lf 59927477723173) (lf 837764099630121004) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302198343) (lf 8265096195010743402526) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 738665108095467528) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671497359) (lf 3244303) (lf 7674674288259443916838) (lf 10671497359)) (node (lf 7852236851) (lf 7822131135164449013776) (lf 7852236851) (lf 7852236851)) (node (lf 129756332400836) (lf 7600896327959819272246) (lf 129756332400836) (lf 129756332400836)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939))) (node (node (lf 12550627475) (lf 3490125) (lf 1044936275599491120) (lf 12550627475)) (node (lf 34638710399027) (lf 113260301500446) (lf 34638710399027) (lf 34638710399027)) (node (lf 8265082710607389065360) (lf 9150593979034708475980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926084202545) (lf 936842186350477324) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 22542605918217) (lf 3408255) (lf 7674701319752812838968) (lf 22542605918217)) (node (lf 106115691372703) (lf 131955086458956) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007709) (lf 1004406082002976804) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 936826793187737614) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9740061023700435124228) (lf 70927023808609) (lf 1062939679261065252) (lf 9740061023700435124228)) (node (lf 16040419495) (lf 1008911880586788928) (lf 16040419495) (lf 16040419495)) (node (lf 99135164195684672269221896) (lf 7379562412976084877352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 666607514862911496) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473615) (lf 3227943) (lf 846770192460939306) (lf 3288473615)) (node (lf 11363716799950966112276) (lf 6862963493724590800912) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 131405532684431) (lf 7822284280641524072506) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 78068546912268) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 999903581552459926) (lf 3359067) (lf 1062953972912341040) (lf 999903581552459926)) (node (lf 103916399648923) (lf 136350717116456) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974708232082422267924) (lf 950352988990685192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 140746078683148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 57727649128457) (lf 1008913528579162128) (lf 8560145037491505184828) (lf 57727649128457)) (node (lf 4362592317) (lf 139654083887216) (lf 4362592317) (lf 4362592317)) (node (lf 1126021966727823514) (lf 950363986388828202) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 136905775554793) (lf 7674584206371291693076) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204359) (lf 8523833451) (lf 7010564470111323176980) (lf 1204359)) (node (lf 10994736881380184383522) (lf 13691543628) (lf 7674728344649111994430) (lf 10994736881380184383522)) (node (lf 106115624304824) (lf 9150404802561591132190) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668560) (lf 140751649374256) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1006739467) (lf 17248952545) (lf 8560136017098110894116) (lf 1006739467)) (node (lf 62125695639569) (lf 1144037463741677664) (lf 62125695639569) (lf 62125695639569)) (node (lf 8560262142083443769480) (lf 6863008545114027376684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8707628889501600137224) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3522871) (lf 8560136020396645777450) (lf 10403094675)) (node (lf 135802505322675) (lf 8855301925681393827856) (lf 135802505322675) (lf 135802505322675)) (node (lf 62128917192781) (lf 8855355995265201438784) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 765702099425329164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88255274378863047984037892) (lf 3342697) (lf 6936804531906789441586) (lf 88255274378863047984037892)) (node (lf 1423172670715281452) (lf 136351656640566) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777863) (lf 129756532932620) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 1153024867290284044) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 16846332141) (lf 9002947938064399990804) (lf 4630618117)) (node (lf 24741897609229) (lf 900827138461597726) (lf 9445795923012080205892) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1153044112770859068) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3178761) (lf 765703199339659302) (lf 9887797121270128132100)) (node (lf 133603213598867) (lf 116557896908816) (lf 133603213598867) (lf 133603213598867)) (node (lf 100344827939109294114947140) (lf 9150503889449974857772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 8560117987306438590472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282224791) (lf 3227973) (lf 846774590507466800) (lf 12282224791)) (node (lf 66524816023593) (lf 9150593946049359642640) (lf 66524816023593) (lf 66524816023593)) (node (lf 132505178595473) (lf 7600977402648716738632) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 846767993437601804) (lf 17114718439) (lf 17114718439))) (node (node (lf 11342766215) (lf 3252619) (lf 8781713126461723738162) (lf 11342766215)) (node (lf 69823350956087) (lf 131954281152576) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901717) (lf 950362885400789012) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 1099009158747635724) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 115457138711704186634616894) (lf 6936741473815424745508) (lf 9597689991)) (node (lf 103915460059301) (lf 918828892922937388) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893181639) (lf 8855446048566051340318) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 828737101985054728) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 3440927) (lf 7674692302657953431590) (lf 10671480967)) (node (lf 4094107685) (lf 9371657637358869921808) (lf 4094107685) (lf 4094107685)) (node (lf 100949364644900102929465414) (lf 9371810780636921724982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891))) (node (node (lf 1261716) (lf 3457359) (lf 1153022668266995760) (lf 1261716)) (node (lf 67624059232307) (lf 136350046027806) (lf 67624059232307) (lf 67624059232307)) (node (lf 8855446076609772716176) (lf 9150539936938691559502) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 1098971775351734284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 57727649128487) (lf 3539327) (lf 9445588750832151019576) (lf 57727649128487)) (node (lf 140200686117023) (lf 123159127523406) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 1062972118612672548) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 7674692289463813898254) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740205152083120300038) (lf 70927023611969) (lf 6789203550022498926628) (lf 9740205152083120300038)) (node (lf 12819161231) (lf 1116999922857476160) (lf 12819161231) (lf 12819161231)) (node (lf 128106595147973) (lf 8855301938875533361192) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 738665108900970504) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3195179) (lf 1044928579018031146) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 8264916043329066860560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092566125265038) (lf 9371810782835944980538) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148748914294828) (lf 1062927584632881164) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 4362330129) (lf 3375457) (lf 1071964470836232240) (lf 4362330129)) (node (lf 105015911276715) (lf 105564659515436) (lf 105015911276715) (lf 105015911276715)) (node (lf 972894631594852500) (lf 116008409006092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363537) (lf 1044932977064558604) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 128104447402149) (lf 10940039198) (lf 7674728343549600366652) (lf 128104447402149)) (node (lf 70922862583857) (lf 7379454321087469649950) (lf 70922862583857) (lf 70922862583857)) (node (lf 794719) (lf 1062965521945559082) (lf 794719) (lf 794719)) (node (lf 141303956283625) (lf 8707610881700160389140) (lf 141303956283625) (lf 141303956283625)))))) (node (node (node (node (node (lf 155653) (lf 141303956185305) (lf 9002776801278559600660) (lf 155653)) (node (lf 128105521160357) (lf 11543273516) (lf 8707800054874742849596) (lf 128105521160357)) (node (lf 70922862567473) (lf 6715389548831227346974) (lf 70922862567473) (lf 70922862567473)) (node (lf 1827023) (lf 116010825220144) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 14167680482238152835136) (lf 9445534696641506197540) (lf 92918464454789)) (node (lf 130854635782310) (lf 1080973874818842696) (lf 130854635782310) (lf 130854635782310)) (node (lf 128107132035269) (lf 8265042157312772997160) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3178801) (lf 6789203553321033809962) (lf 5435957257)) (node (lf 105015777091763) (lf 8264961079325340647440) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843434573) (lf 8855446063959214129210) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 765693303332175884) (lf 16175177933) (lf 16175177933))) (node (node (lf 303139) (lf 3514795) (lf 1071971067906097200) (lf 303139)) (node (lf 7010609527555859234970) (lf 123156845821996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729159) (lf 122606955347980) (lf 729159) (lf 729159)) (node (lf 1153054011731837160) (lf 855785088431357964) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1597579) (lf 2056435) (lf 7674674278363839266836) (lf 1597579)) (node (lf 15772000427) (lf 15033983072) (lf 9003056047545201262654) (lf 15772000427)) (node (lf 1597507) (lf 7822257243650597011486) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1062972119552196658) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 141303956119745) (lf 9002866882067200196644) (lf 13624270987)) (node (lf 11216124835161333661712) (lf 1144050655733727352) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15772262603) (lf 8264979109117012951084) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 936823494652854280) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5704425491) (lf 3195197) (lf 8707718980185845383210) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 8855337954478412857360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843385361) (lf 9371873836529263165504) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584176538450182222) (lf 855774093314916364) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1026915284316102818) (lf 3342701) (lf 9445561725935851864114) (lf 1026915284316102818)) (node (lf 12685107373) (lf 113262180548666) (lf 12685107373) (lf 12685107373)) (node (lf 1728663) (lf 140752454680588) (lf 1728663) (lf 1728663)) (node (lf 8121131109) (lf 1098986069003108364) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074084997) (lf 17248919741) (lf 9445795896623801139220) (lf 11074084997)) (node (lf 33538393350181) (lf 1116999920575774750) (lf 9003074085033454960744) (lf 33538393350181)) (node (lf 117111747289221) (lf 9371846796239801221150) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1099000918584492112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961593089371192508422) (lf 3178765) (lf 936839987327270950) (lf 9961593089371192508422)) (node (lf 8929061901273685835922) (lf 6198817656675055681552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306155323595) (lf 8855446056262632734764) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 8560136001704948105224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1302683) (lf 3408201) (lf 1062947375842476080) (lf 1302683)) (node (lf 105565532897448) (lf 92369580261406) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709085556881) (lf 8855365006862502707272) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 1153012772662198284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282290311) (lf 3473785) (lf 7231970454783723536440) (lf 12282290311)) (node (lf 69823216672799) (lf 116561655005256) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 90165523906596) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 6936723447322287325198) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 9445881521099734106334) (lf 9445498667844487168036) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1144021519279570988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8486430125394151096454) (lf 9372062969021915398174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1071931485486940168) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3178789) (lf 8707745999584586399782) (lf 9346855575561)) (node (lf 7852204053) (lf 7527028265980833103888) (lf 7852204053) (lf 7852204053)) (node (lf 114912858300615) (lf 8265096208204882935862) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846282987) (lf 8781713103371979554824) (lf 16846282987) (lf 16846282987))) (node (node (lf 1302559) (lf 3473749) (lf 1062952873400696880) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 105564391079976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990867) (lf 9371954912317672259668) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 104457765781516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26940786647049) (lf 13087408144) (lf 9445777902016500924472) (lf 26940786647049)) (node (lf 12819292319) (lf 131955623329876) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1004406082137194534) (lf 1826971) (lf 1826971)) (node (lf 70926621024313) (lf 8781695092272004923406) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445854497302812360920) (lf 846758097833033748) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 12483584058) (lf 9003056046445689634876) (lf 1044936279962468516)) (node (lf 8657575993) (lf 8855211861385427648542) (lf 8657575993) (lf 8657575993)) (node (lf 8657838173) (lf 116011630624816) (lf 8657838173) (lf 8657838173))) (node (node (lf 756683911430455428) (lf 17249067201) (lf 8560118002699601379364) (lf 756683911430455428)) (node (lf 35737416605737) (lf 1008918479804039244) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595131529) (lf 8855392010868080934952) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 6936723444023752441864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358941237384) (lf 3326257) (lf 9445534699940041080874) (lf 114358941237384)) (node (lf 105015777091751) (lf 8264979093723850162192) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523123217) (lf 9372062984415078187066) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 882786895388639244) (lf 15906676909) (lf 15906676909))) (node (node (lf 1351843) (lf 3228003) (lf 1071984262045827120) (lf 1351843)) (node (lf 9224218816401005428890) (lf 102266795671606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 974931) (lf 122607492284428) (lf 974931) (lf 974931)) (node (lf 1153054011597586640) (lf 855787287454646284) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1089541) (lf 17114816747) (lf 7010609506107596963860) (lf 1089541)) (node (lf 8633913990596238000266) (lf 16644595832) (lf 8560226106682844512324) (lf 8633913990596238000266)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1062965522885083192) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626571) (lf 3195139) (lf 9002947946860493013028) (lf 42332338626571)) (node (lf 3959873587) (lf 94567664025616) (lf 3959873587) (lf 3959873587)) (node (lf 8634004080183119200394) (lf 7600959372857044434988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 1098953083654111240) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 116558232961156) (lf 3408193) (lf 8707908131370195288106) (lf 116558232961156)) (node (lf 8120639543) (lf 8855355968876922372112) (lf 8120639543) (lf 8120639543)) (node (lf 123709085573325) (lf 9371900858127027437632) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 1071946878649925644) (lf 16175194343) (lf 16175194343))) (node (node (lf 1368103) (lf 3342703) (lf 9445579740334361378866) (lf 1368103)) (node (lf 1581245) (lf 136351925076026) (lf 1581245) (lf 1581245)) (node (lf 2023623) (lf 1004392886789505044) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 1153035862406725644) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221798021) (lf 140754267504828) (lf 7674593222366639472676) (lf 13221798021)) (node (lf 59927477755949) (lf 1080971124227833896) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670170696942895236) (lf 9371864810638310735902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3326221) (lf 1153012772662280230) (lf 87420906365063)) (node (lf 7852204083) (lf 7084261372214724771856) (lf 7852204083) (lf 7852204083)) (node (lf 114362968260804) (lf 9372026947921477763116) (lf 114362968260804) (lf 114362968260804)) (node (lf 9150666052579047833768) (lf 7674701293364533772296) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671579283) (lf 3375437) (lf 846777889042399280) (lf 10671579283)) (node (lf 1116998273120780456) (lf 105563719991326) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 132505178546321) (lf 8265069198701746569292) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084202601) (lf 846770192460890124) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1384489) (lf 3416479) (lf 8781496956978144444472) (lf 1384489)) (node (lf 12953575611) (lf 139651399532616) (lf 12953575611) (lf 12953575611)) (node (lf 16711885001) (lf 1004400584444756004) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 8707628892800135020558) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7305658333200028598407) (lf 9408965512754617893054) (lf 855774093315014692) (lf 7305658333200028598407)) (node (lf 129754989961380) (lf 1080971125435793466) (lf 129754989961380) (lf 129754989961380)) (node (lf 57729259970569) (lf 7084387486198430908456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 6936615357632695353352) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973577) (lf 3326245) (lf 9445795906519405789222) (lf 1140973577)) (node (lf 7852040213) (lf 9150341744470226436112) (lf 7852040213) (lf 7852040213)) (node (lf 114912858267791) (lf 9371954895824997842998) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 738668406630367244) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572064459407374) (lf 3473751) (lf 882809985133166640) (lf 86441664369572064459407374)) (node (lf 105016045559987) (lf 116559507521576) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632900) (lf 9372026976508780085344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991998988336) (lf 129749620228108) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 57727112224777) (lf 878307490117713936) (lf 9445831945212029468728) (lf 57727112224777)) (node (lf 9371810785588751548574) (lf 136354475212896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056395) (lf 950357389318963242) (lf 2056395) (lf 2056395)) (node (lf 113643491687329514818043960) (lf 738671705970737172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1335429) (lf 9445854497302006923448) (lf 1071938082557001748) (lf 1335429)) (node (lf 1400875) (lf 12885450816) (lf 9003083068043453907004) (lf 1400875)) (node (lf 141300197744829) (lf 7084369466302363254814) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564909264) (lf 130856044576816) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 900812294115631238) (lf 17249018097) (lf 7010609514903689986084) (lf 900812294115631238)) (node (lf 62126769446957) (lf 1080987066810892384) (lf 62126769446957) (lf 62126769446957)) (node (lf 7969930299079227113608) (lf 9150666016837537234984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 765686706665242632) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13959831688) (lf 3408183) (lf 9445561721537805353002) (lf 13959831688)) (node (lf 135802102669479) (lf 7527136352371890192400) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750395977) (lf 9150485886046581620800) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 1098959680723648524) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1351717) (lf 3211625) (lf 1099008059235991600) (lf 1351717)) (node (lf 35738222026797) (lf 116560447045686) (lf 35738222026797) (lf 35738222026797)) (node (lf 103367511432038938879508502) (lf 122608163454988) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 1062952873400696844) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 17249034485) (lf 9445588731040941719572) (lf 4630585349)) (node (lf 26941055131661) (lf 878304192522305566) (lf 9445777908613570691140) (lf 26941055131661)) (node (lf 55531042054213) (lf 8265006123018195828766) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 1153024867290472508) (lf 1990887) (lf 1990887))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9003074047650059616292) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 109960827043856) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535388872717) (lf 7600977387255553949740) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 6936804508817045258248) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671546515) (lf 3547567) (lf 9445795908718429044778) (lf 10671546515)) (node (lf 4362543145) (lf 9150512881256066826256) (lf 4362543145) (lf 4362543145)) (node (lf 114912858284177) (lf 9150666030031676768320) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 91262686642188) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88859811120682653817520134) (lf 3482023) (lf 8707800049377184710706) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 113262583201856) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777753) (lf 950357387842568212) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 1071986461069115404) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2617319431) (lf 70927023726655) (lf 765702099828031524) (lf 2617319431)) (node (lf 59926403915789) (lf 837764093187670060) (lf 59926403915789) (lf 59926403915789)) (node (lf 6912860231) (lf 8855392005370522796062) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 765686706262343688) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 3293455) (lf 8560118003799113007142) (lf 113810124972175)) (node (lf 3422855189) (lf 8264852992934283558928) (lf 3422855189) (lf 3422855189)) (node (lf 1695823) (lf 7822257256844736544822) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 8707745983091911983112) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550627467) (lf 3359055) (lf 1062950674377408560) (lf 12550627467)) (node (lf 34638710399019) (lf 116558836432926) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855378520966094717072) (lf 9371954907919625748556) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856716849) (lf 1044928579017981964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 57727112241189) (lf 3441023) (lf 8560145035292481929272) (lf 57727112241189)) (node (lf 140200686117047) (lf 136353133035596) (lf 140200686117047) (lf 140200686117047)) (node (lf 761883) (lf 1004417077119418404) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 1062927584633159694) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740205138888510980100) (lf 70927023808577) (lf 1071946878650023972) (lf 9740205138888510980100)) (node (lf 12819193999) (lf 1008913531800387648) (lf 12819193999) (lf 12819193999)) (node (lf 99135754527527676485877768) (lf 7527136365566029725736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 7674512142180183867400) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3309863) (lf 855777391849898026) (lf 44533509398543)) (node (lf 11363716797751540088852) (lf 7379472327789397770256) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8781650092566125297862) (lf 8265006138411358617658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 846754799297871884) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 999903581552459918) (lf 3391835) (lf 1098982770468175920) (lf 999903581552459918)) (node (lf 138001394393267) (lf 139649252048936) (lf 138001394393267) (lf 138001394393267)) (node (lf 134704738771093) (lf 1004407179635572744) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 828760191729549324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 57728185999369) (lf 1080953530431176720) (lf 8707718990081450033212) (lf 57728185999369)) (node (lf 35738356228145) (lf 139654620758136) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 950367284923760682) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554745) (lf 8707601874500905631764) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1335431) (lf 8523833403) (lf 8707664924895688933396) (lf 1335431)) (node (lf 10994736873683535806474) (lf 13691805772) (lf 8707746012778725933118) (lf 10994736873683535806474)) (node (lf 1153027620231151800) (lf 9371765731446508404766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 140752454680624) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885787659) (lf 17248952513) (lf 8707709969688055742500) (lf 2885787659)) (node (lf 62126769446929) (lf 1117024659922944112) (lf 62126769446929) (lf 62126769446929)) (node (lf 8560262142083443753096) (lf 7527091331768779194412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 801715503818473480) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013707411) (lf 3391803) (lf 8707709972986590625834) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9150449830861283524624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750395921) (lf 9150503900445091135552) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573222) (lf 90163174998028) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 95119098552453) (lf 3178861) (lf 7010591508201761865778) (lf 95119098552453)) (node (lf 106115557187757) (lf 139650191573046) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023641) (lf 129757338238988) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1062953972912341004) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 16846332093) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 59926403964965) (lf 918841536971112478) (lf 8781695128555888640080) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 7600959365160463040542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1044951124778221630) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270329483268) (lf 3211529) (lf 6936741474914936373286) (lf 9887797121270329483268)) (node (lf 837769598262853778) (lf 123154966773776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100344237589254090412032012) (lf 8265069181109560524844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 9002839845076273135624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282159239) (lf 3293509) (lf 855781789896425520) (lf 12282159239)) (node (lf 106115288719529) (lf 9371954874934276915216) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 936839987327189004) (lf 16040911055) (lf 16040911055))) (node (node (lf 15503532199) (lf 3375481) (lf 9003074055346641010738) (lf 15503532199)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288969) (lf 1062965520469164052) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 1153055653616320524) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10134560903) (lf 115457138711704186097745982) (lf 7010528450110397169700) (lf 10134560903)) (node (lf 130303739125925) (lf 918828887084392492) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 9150593953745941037086) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 846751500762972168) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706439) (lf 3473695) (lf 8560136018197622521894) (lf 13892706439)) (node (lf 4094107669) (lf 6346436645261274316816) (lf 4094107669) (lf 4094107669)) (node (lf 100948774286038799349235726) (lf 9150485880549023481910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 12617728148) (lf 3490127) (lf 855787287454646320) (lf 12617728148)) (node (lf 34638576115755) (lf 139648580960286) (lf 34638576115755) (lf 34638576115755)) (node (lf 696403) (lf 8855446074954330406990) (lf 696403) (lf 696403)) (node (lf 70926084186161) (lf 1153014971685486604) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31338833174537) (lf 3211649) (lf 9002947957855609290808) (lf 31338833174537)) (node (lf 12819325111) (lf 131955220676686) (lf 12819325111) (lf 12819325111)) (node (lf 1007643) (lf 1098994318561935396) (lf 1007643) (lf 1007643)) (node (lf 70926621139049) (lf 8560136005003482988558) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 9740205152083120300036) (lf 70926621089889) (lf 6936777502612443775012) (lf 9740205152083120300036)) (node (lf 16040583335) (lf 1144021520621748288) (lf 16040583335) (lf 16040583335)) (node (lf 110514274869385) (lf 9150449844055423057960) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 6567779555349635563528) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473613) (lf 3244331) (lf 1062942977795948586) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 8855211853688846254096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092016033906830) (lf 8265060181606887161914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 1071934784021839884) (lf 16175177963) (lf 16175177963))) (node (node (lf 6509813777) (lf 3408225) (lf 1098986069003108400) (lf 6509813777)) (node (lf 105015911211163) (lf 109962706092076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098997070630109332) (lf 122605478772748) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347177) (lf 1062947375842476044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101716168335497) (lf 13087522846) (lf 8560172059089269456956) (lf 101716168335497)) (node (lf 8657575999) (lf 8264898036627138740254) (lf 8657575999) (lf 8657575999)) (node (lf 778319) (lf 1071972721200316458) (lf 778319) (lf 778319)) (node (lf 141303956283577) (lf 765693303735009300) (lf 141303956283577) (lf 141303956283577)))))) (node (node (node (node (node (lf 90119) (lf 141303956185273) (lf 9445498659048394145812) (lf 90119)) (node (lf 128104447385737) (lf 13087637548) (lf 8781587031169715273788) (lf 128104447385737)) (node (lf 8657575997) (lf 6862963501421172195358) (lf 8657575997) (lf 8657575997)) (node (lf 2089183) (lf 122607894986800) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499205) (lf 17249067257) (lf 6936804524210208047140) (lf 110510650499205)) (node (lf 130853293572238) (lf 1117002671837872200) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912455598217) (lf 7822338313941447966760) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 9445471630853560107016) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 3211569) (lf 6936777505910978658346) (lf 44533509398537)) (node (lf 101717107957927) (lf 9371765723749927010320) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535523155985) (lf 9150593969139103825978) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177901) (lf 81367081844748) (lf 16175177901) (lf 16175177901))) (node (node (lf 319523) (lf 3539297) (lf 1098992666072973360) (lf 319523)) (node (lf 9224227824150620029098) (lf 131952938975276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974937) (lf 14160363532) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 1062950674377408524) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335443) (lf 2056427) (lf 8707691946493453205524) (lf 1335443)) (node (lf 12550758539) (lf 16107462768) (lf 8781713133058793504830) (lf 12550758539)) (node (lf 565315) (lf 8264979101420431556638) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153019369732333618) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 141303419248833) (lf 9445588739837034741796) (lf 11476885643)) (node (lf 11216124835161333628944) (lf 1144050657881211000) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 13758980235) (lf 8855274919476792344620) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1044909887320358920) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5704425477) (lf 3162431) (lf 9445588743135569625130) (lf 5704425477)) (node (lf 1515577) (lf 9150485859658302554128) (lf 1515577) (lf 1515577)) (node (lf 62128917192721) (lf 8265096213702441074752) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 936838887815544844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8412490009117514285188) (lf 3162479) (lf 7010609522600271380530) (lf 8412490009117514285188)) (node (lf 1548475) (lf 116560715481146) (lf 1548475) (lf 1548475)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015)) (node (lf 8121131093) (lf 1153029265336860684) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221568645) (lf 16443613373) (lf 747687701318516772) (lf 13221568645)) (node (lf 26941055082509) (lf 1144021518340046878) (lf 9445795942803289505896) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 8265060166213724373022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1062977069569114216) (lf 1876069) (lf 1876069))) (node (node (lf 9961593097067841052682) (lf 3195149) (lf 1044926379994775590) (lf 9961593097067841052682)) (node (lf 4094107699) (lf 6346391609265000529936) (lf 4094107699) (lf 4094107699)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 8707709954294892953608) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269907) (lf 3424585) (lf 1071954575231434800) (lf 1269907)) (node (lf 1116998273120780456) (lf 94568603549726) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 132505178579089) (lf 9150539933640156676168) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202605) (lf 93461709930508) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15503646887) (lf 3506553) (lf 7674692312553558081592) (lf 15503646887)) (node (lf 11732696719620923932702) (lf 123158724870216) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 16711885013) (lf 116009482977316) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 765690005200125966) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13355835527) (lf 9445881521099733975230) (lf 801730896981262372) (lf 13355835527)) (node (lf 129753983303844) (lf 864793393975787578) (lf 129753983303844) (lf 129753983303844)) (node (lf 1646665) (lf 7527046293573482151976) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1098953083653816328) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973581) (lf 3195173) (lf 8560226090190170095654) (lf 1140973581)) (node (lf 4093943829) (lf 7600815242275805528080) (lf 4093943829) (lf 4093943829)) (node (lf 131405666967755) (lf 9150539923744552026166) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080595983) (lf 3539285) (lf 1071960072789655600) (lf 2080595983)) (node (lf 94905178124558541550665754) (lf 109962437656616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728659) (lf 9150666041026793046100) (lf 1728659) (lf 1728659)) (node (lf 70926083956785) (lf 107756703318028) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 57727649128485) (lf 878288798419763216) (lf 8781713129760258621496) (lf 57727649128485)) (node (lf 17114325175) (lf 136353669906516) (lf 17114325175) (lf 17114325175)) (node (lf 1728715) (lf 1004407181648838694) (lf 1728715) (lf 1728715)) (node (lf 113643749955258445950943320) (lf 9003056021156922195982) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 1106053) (lf 9445854497302812360888) (lf 882786895388868628) (lf 1106053)) (node (lf 1044928033423917192) (lf 13087752250) (lf 9445777904215524180028) (lf 1044928033423917192)) (node (lf 8657575985) (lf 9150359766565317345310) (lf 8657575985) (lf 8657575985)) (node (lf 8657838161) (lf 122608700391472) (lf 8657838161) (lf 8657838161))) (node (node (lf 900799099506311300) (lf 141304358969585) (lf 8707691955289546227748) (lf 900799099506311300)) (node (lf 26941055115281) (lf 1080976073842098252) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107668971721) (lf 8855446054063609479208) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237384) (lf 3195187) (lf 6936804527508742930474) (lf 114358941237384)) (node (lf 105015777091735) (lf 8855274904083629555728) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192783) (lf 7600959383852160712768) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 936830091722391564) (lf 15906480301) (lf 15906480301))) (node (node (lf 1368227) (lf 3309923) (lf 1099005860212703280) (lf 1368227)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974919) (lf 116010825220108) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 882808885621522444) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 17114816699) (lf 9002857866071852417044) (lf 872488965)) (node (lf 1417261) (lf 17046986878) (lf 8707800059272789360708) (lf 1417261)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062972119954849848) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 3219847) (lf 8707908128071660404772) (lf 42334217674763)) (node (lf 7717969971) (lf 100065222246416) (lf 7717969971) (lf 7717969971)) (node (lf 1679437) (lf 8265042159511796252716) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1152996279987863560) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3440961) (lf 8781695107665167712298) (lf 1237015)) (node (lf 35737953558569) (lf 9150503874056812068880) (lf 35737953558569) (lf 35737953558569)) (node (lf 114912858316945) (lf 8855446067257749012544) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 1098968476816801804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10846928731713944436742) (lf 3375473) (lf 8707718984583891894322) (lf 10846928731713944436742)) (node (lf 1548461) (lf 139650460008506) (lf 1548461) (lf 1548461)) (node (lf 1630359) (lf 950352989795991572) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 1062977062656868364) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 882795696851320965) (lf 137455329968316) (lf 8560036937906308562980) (lf 882795696851320965)) (node (lf 59926672416781) (lf 1144006675268616232) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 8265069173412979130398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 639585914816921608) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3162383) (lf 8707664934791293583398) (lf 9731956871)) (node (lf 4094058533) (lf 7379409277394614468624) (lf 4094058533) (lf 4094058533)) (node (lf 129756332400842) (lf 9372062976718496792620) (lf 129756332400842) (lf 129756332400842)) (node (lf 9150666052578913616040) (lf 8707718961494147710984) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671579275) (lf 3391821) (lf 855785088431358000) (lf 10671579275)) (node (lf 136352328261800) (lf 109961766567966) (lf 136352328261800) (lf 136352328261800)) (node (lf 132506252353681) (lf 8855365009061525962828) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 855777391849848844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26940786663461) (lf 3359103) (lf 9002857885863061717048) (lf 26940786663461)) (node (lf 106115691405471) (lf 116561923440716) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454554312) (lf 1004403882979688484) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17114783987) (lf 846754799298150414) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 2105473) (lf 936838887815643172) (lf 1122313)) (node (lf 12819194023) (lf 1116994973108994106) (lf 12819194023) (lf 12819194023)) (node (lf 57729796874249) (lf 8264979106917989695528) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 7674485120582419595272) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 3162407) (lf 801734195516145706) (lf 26939175854089)) (node (lf 11363464596172407341076) (lf 9371702673355143708688) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 131405666967695) (lf 7527136375461634375738) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722712141) (lf 747675606019325964) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 105014031999119) (lf 3490135) (lf 936853181466918960) (lf 105014031999119)) (node (lf 105016045559979) (lf 123156577386536) (lf 105016045559979) (lf 105016045559979)) (node (lf 102762089264516544363790356) (lf 9372063005305799114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991730552880) (lf 130849266073612) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31339370061833) (lf 900827137522073616) (lf 7231979464182001549372) (lf 31339370061833)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 950360687853895722) (lf 1663131) (lf 1663131)) (node (lf 113643749955258445145505848) (lf 6789140490831622602772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1597573) (lf 9445854496202495295672) (lf 1098959680723877908) (lf 1597573)) (node (lf 58827831877675) (lf 13087801408) (lf 9445804925813288452156) (lf 58827831877675)) (node (lf 141300197744825) (lf 7822239229252087496734) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709958062288) (lf 134154579509296) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 900812294115631236) (lf 17249018081) (lf 7231970443788607258660) (lf 900812294115631236)) (node (lf 62125695672337) (lf 1080987068958376032) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560226109437932765320) (lf 9372026945722454507560) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 6936741458422261956616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3424567) (lf 7231970447087142141994) (lf 3422724115)) (node (lf 105015642841255) (lf 7600923328666862616592) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843418185) (lf 9371846814931498893376) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1153002877057400844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3020234789) (lf 3228009) (lf 1153051255569743920) (lf 3020234789)) (node (lf 4094124077) (lf 123157516910646) (lf 4094124077) (lf 4094124077)) (node (lf 1777875) (lf 116011227922444) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 1071960072789655564) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 17249034477) (lf 8707745989688981749780) (lf 1409392645)) (node (lf 59926672416811) (lf 864780749256523806) (lf 8781713136357328388164) (lf 59926672416811)) (node (lf 55531042086981) (lf 8855301933377975222302) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 1153037515701092412) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 9445795905419894161444) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 112159850332176) (lf 102816619585683) (lf 102816619585683)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 7010591485112017682440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159251) (lf 3178821) (lf 9445831937515448074282) (lf 12282159251)) (node (lf 8120705081) (lf 8265096187314162008080) (lf 8120705081) (lf 8120705081)) (node (lf 132506252353743) (lf 9372026958916594040896) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 801731996492808204) (lf 17114718443) (lf 17114718443))) (node (node (lf 10847144912192639614982) (lf 3506545) (lf 8707908135768241799218) (lf 10847144912192639614982)) (node (lf 69823350956091) (lf 116561118134336) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288981) (lf 950360686377500692) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 1099008059235991564) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617368583) (lf 69826975227967) (lf 6567806592340562624548) (lf 2617368583)) (node (lf 59927477723149) (lf 878304193461829676) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181895) (lf 9150539910550412492830) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 74770012012552) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3326223) (lf 7010609516003201613862) (lf 13892722831)) (node (lf 7852154917) (lf 8855148803294062952464) (lf 7852154917) (lf 7852154917)) (node (lf 44535523106831) (lf 8264979114614571089974) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960491) (lf 9445615746041636225032) (lf 7449960491) (lf 7449960491))) (node (node (lf 12684845205) (lf 3408207) (lf 1071957873766367280) (lf 12684845205)) (node (lf 33539064487979) (lf 123155906297886) (lf 33539064487979) (lf 33539064487979)) (node (lf 8855446076609906966672) (lf 9150666036628746534988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 70926084186217) (lf 1062942977795899404) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31339370061863) (lf 3473791) (lf 8707718987882426777656) (lf 31339370061863)) (node (lf 12953575583) (lf 139651667968076) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 1044957720103157796) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1152999578522746894) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605864921497911300) (lf 70927023743073) (lf 1098968476816900132) (lf 79791760605864921497911300)) (node (lf 16040583339) (lf 1080969474624847936) (lf 16040583339) (lf 16040583339)) (node (lf 99135754527527676485861384) (lf 7600923341861002149928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957193) (lf 3326247) (lf 882798990016774186) (lf 1140957193)) (node (lf 1499191) (lf 7527046280379342618640) (lf 1499191) (lf 1499191)) (node (lf 8191291231262545068174) (lf 8855301948771138011194) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 882783596853706764) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 999903581552427150) (lf 3490139) (lf 1153025966801928240) (lf 999903581552427150)) (node (lf 103916399583387) (lf 100067101294636) (lf 103916399583387) (lf 103916399583387)) (node (lf 134704470204565) (lf 950373879711924232) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 846774590507466764) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101716168335525) (lf 1080971122617221136) (lf 9002866895261339729980) (lf 101716168335525)) (node (lf 4362592313) (lf 6862945487022662680606) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 950373881993625642) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 9002749779680795328532) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1597575) (lf 8255332411) (lf 9445534687845413175316) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 13826023502) (lf 9445615775728450175038) (lf 90068884532266470469812234)) (node (lf 140750441922748) (lf 7084387480700872769566) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 950360688390766642) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 17248821441) (lf 9002857874867945439268) (lf 2885804043)) (node (lf 11215908654132547092496) (lf 1117024662070427760) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 828737101985349640) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3473723) (lf 8781496949281563050026) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9371810759746200797200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62127843418129) (lf 9371864829330008408128) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995278) (lf 801730896981164044) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 125905692598437) (lf 3195245) (lf 7674674294856513683506) (lf 125905692598437)) (node (lf 12953559227) (lf 105565599039546) (lf 12953559227) (lf 12953559227)) (node (lf 1777815) (lf 134154579509260) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 1153025966801928204) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630683653) (lf 16846266557) (lf 8781695095570539806740) (lf 4630683653)) (node (lf 33538124898317) (lf 954870333990141982) (lf 9445777915210640457808) (lf 33538124898317)) (node (lf 117111747322053) (lf 8265042151815214858270) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1044957721847988286) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3227913) (lf 8707628905994274553894) (lf 1171471)) (node (lf 1089973376620322978) (lf 131951059927056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100344827939109294114947084) (lf 8855364991469339918380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 7010609499510527197192) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 819742003734659206) (lf 3342661) (lf 882803388063301680) (lf 819742003734659206)) (node (lf 136902151184567) (lf 9150666003643397701648) (lf 136902151184567) (lf 136902151184567)) (node (lf 132505178579145) (lf 8855355999663247949896) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 1062940778772611084) (lf 17114718415) (lf 17114718415))) (node (node (lf 100616656707719) (lf 3408249) (lf 9445795913116475555890) (lf 100616656707719)) (node (lf 34638576148511) (lf 139650862661696) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120967257) (lf 1004393987374891044) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 738668407435853838) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11208302727) (lf 115457138711701987074490430) (lf 7674611236765148987428) (lf 11208302727)) (node (lf 130304812884139) (lf 1008900885470511148) (lf 130304812884139) (lf 130304812884139)) (node (lf 13490512007) (lf 9371954882630858309662) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 855758700151930888) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892837519) (lf 3490079) (lf 8781496947082539794470) (lf 13892837519)) (node (lf 7852236857) (lf 6862945479326081286160) (lf 7852236857) (lf 7852236857)) (node (lf 100949364644900102929465358) (lf 8265060179407863906358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 1540250) (lf 3244369) (lf 882808885621522480) (lf 1540250)) (node (lf 67624193450035) (lf 94569274638376) (lf 67624193450035) (lf 67624193450035)) (node (lf 942163) (lf 9150666037728258162766) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 97859890708492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 57728185999399) (lf 1597475) (lf 8707908139066776682552) (lf 57728185999399)) (node (lf 140200551866551) (lf 136353267253326) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 1099000915631702052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926621122665) (lf 9445579720543152078862) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 92918464454791) (lf 70926621089857) (lf 7010564478907416199204) (lf 92918464454791)) (node (lf 16040386703) (lf 918844288233209928) (lf 16040386703) (lf 16040386703)) (node (lf 128107132035271) (lf 9371810772940340330536) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957261) (lf 3309867) (lf 1071950177184907306) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 9371720687753653223440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 7822347331036307374138) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 1098956382188716044) (lf 15906726093) (lf 15906726093))) (node (node (lf 6510092319) (lf 3440993) (lf 1153029265336860720) (lf 6510092319)) (node (lf 138001528610987) (lf 112161729380396) (lf 138001528610987) (lf 138001528610987)) (node (lf 9002984002601856041108) (lf 116009482878988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 1098976173398310924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 128105521160359) (lf 13087604776) (lf 8781532987974186729532) (lf 128105521160359)) (node (lf 35738222010417) (lf 8855193846986918133790) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 1098994318964588586) (lf 1040479) (lf 1040479)) (node (lf 136905641238745) (lf 6567806583544469602324) (lf 136905641238745) (lf 136905641238745)))))))
set_option maxRecDepth 524288 in
private def p37434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b842f952e9a5d23a921ffd2d91d324b9c47d88af11e223e44558937120a0bdc97c81591cea0ffc97dc3a31d850ffe76d819f045e073475282df07fe3b7c15087430eb61d7492a8ed91dc219ec0fd87fb1d1e49a459981af0362119c2b485770002002430f843b1da14b9e9738ea4a5f34b6474c822f02b239d408e818d25760af476f82f725de3ae416f8ec304c2398476d809d0daa087c944c8f911f622ac457890511e23ae408e818d05861e6431f82bd00920734752928903f60c5c76c8ecd0eb60fd4150528985ee35dc6bc8e8f035e014402b802b251239ba977d2eb1d314b660ac8e75023a063412d825d04424aec1618799109d4aa647789c912091ea621785f28393191401581c90c8a00ac3eb813d064505660e68ea502461ea474c8381045e096c12e8ec31db60b741758eb91dbe081476c875b02b20dec76683f10542241c4578925073505660c6815925750e060c683810c5618b43368edf05d63b0c1b882c3004208b21c0c18d035600440098381058618e4116438182460dc41c08160a54f39840088ea5031a092c1278ec31db60dc496c47a99d4a1ea44dcc2351cc11ea695482f725de4bd476f82e51d72081476c81f71d1e073475287a90cd219bc9538edb1da212e473047a9a5ea3b7c325867705d63b0c752818d0356004c016804d05823984768878f25ca15ac95688f9097222ac76d89b9108a1ea43ef8ee0a5eb063433687950356004c16052ef9d4a08bc9778eb9040a3b6497a8edb0daa19243ad821b25ef23e4455899d0ded4bd61178ea504c23b0c979ce6105d64b9476f88f911564bc649192e990820e6c2028ee0a553073475292a925de4ba475c52ef845e0b741728ec31dbe09847308edb013a1b5410f92ed91f222ac48281cd1d4a210c770875d08160a82954d2eb1d720b949548edea5d7073475292e983ee08147478ed90cee06c447888af11f64b9e73092e5813a08d410c52a9839a3a940c6866d0f2a06ac0098017005a01341608e611da2027411a821911f223ec45588af11e24aa40dc8e8ea55306c433886792552191476e84b90dba3b6a971c9cb11f54b864238edaa5bf06340d552a3831a4a8a96ec42b009a19bc22552db88560134337844ca5b31b8c11652d7831a198c0d252d5939223e2969c59f06454b4600d812ca59f49dc0b052cd81764b2e4d192c992f2232a963c5c50af94b1610f92bfa57e23e2961c8c9258326ec49d52bf91564aa295ec11d02b304840ac52bb8f2a0b0a95cc18d03454ade0c6804d0cde069a1bec37d0be54ad64d092b3937623a252dca5b05960b5475c8e8303560694752820503ee296476c52b18dd602a411652af823a1e541b882c299530dc47614c678cda1e541618013035529763478a5b035619a476d82790eb61e1c65c4a599d1e1a3c0ed8c6704222974766867714b2296c009802d1cc24a7c9568e9904f23b743a78cb90f0e1e2c422889d1d860fc465452ad813a4aa445588ef11f206c410c82f7055a0d4415e8eb0a553231405d4a5d83b619dc3478a5914b64aa474c92ad03560134730929f1da20274140864d1dba1b5c3a7821d197223e447d878b115622bc20b899311e232a434f8a5d03614ab60ed86770d1e191c3348edb0daa1d6c37c8cb9133a1e1c455828111de4a5c7374a5d86623ae43ed83ef05ee296c1a381f71d1e19dc52e8eb12546100c7614a5da5523a6452c8a5b14ba0ab415792a703560134730929f1da20274140864d04323b7447e86d7255722c44c68626a55309d494f52a78c8e19a476d86d50eb6086c952c6f911f227244ce52a386da4a8615e82bf002618b40d5529f9cc239bc08780e915ed4a762e18616a52f062402b81b291b3274446c52958cce2122599c7950f712c967418ec305ce39d2591cb23252e4a5428b850116652c8e94e9295164a1414591529da53a34fc2838d44a53b147c2898d3aa5370ccc5c752998326051c0a582c2a52f149428c850d1a9d4a565948b2d0a162c82949c0550cee06ca659c16b158d31a6634869919654a4656087a715754a3e108820b0cc61b12946c149015217ca945c5990b2e4a2605080a50be52fee4e089c3125d1b3e3678bfb18861a5c6205287938a25264da8948a50b180c2e4854b0c2d4a0e5a78b590d2a2d6a600c0cd24e11b3e3678c010d2a2ffa367c6990d363182366c6cf0c521b32940c1db039e3a12450c6030b96228430c5271828a05c2244c60524e111ee244847b0b6536667078e0d0b65365e6cb8d990b6549fe143828307ce49f63728740906720cc4188644893b053c0154497893a166c24b527b885615dc335844ea4f3063433781aa8dcb1b9c37285f2a4ef051c0a4802a92bb25f4353c9cd12c51a96353861f0d4912f625084bc917322e44ae52758c0a116c251852b09ed49ce41483a584420e941c5527188b613ea937c6030a7a1852936c829109d49ae1d78162870f237c4c289d886ef0ddc053822c870b0e1c2f883848def1b5437b52698cbe1b12933c6ff0e161912932c7010e1a1912931c15102e5498619483b324bf0ab417f525da4ba497c62e817b1675497e0bf818115b1497661c8d3102fa2c7292bcbbd24ae2fb292dc14502e549665de83291735495e0bf8b5aa4ab3b7476d874b1d49494e31e862b24a301240d5524f83120d5410d524d823a0b02925c1850335) (ReplayFast.packedGroup 6 0x243a1c0c21f034200141a8818d10621bdc1c088ab9cea012408e81ab0c5a0b0a37bc21f03420d0417b82051db23b7c32581f71d1e19dc0e68ea5031a3a640d888ef115623144ce88b5035619a476d82370eb61bda45acedf1d4a35dc016804d009239847688e750b0208d404e80bb0ad6330c25c87df1db621147704831831a4a8210fc1a1000a3a940c6822f10623a6445a8eb1043e3ae41028ed911963b0c1308e611db6027436a86490eb64bdc10e48cb86a20d547668305057e0af43ca811d1dbe0bac73a421f916a3ac40d0800506a2063410f8edb04c23b0c16e82df1cea3b7c45bc11d2575087e19388b51d6220c474c822f034200141a886d51cc2027410f8edf05ca39d4944821c843f20c474c822f116a3ac410f8ec31cc2027436a81a125da087245ac1a11062001474c8357075e3b0a418c19d045e07340d080051d4a097412d8edb1d86398410f8eb105a220c416982ad1cea3ae476f81f7040a4b647478ed90cee06c4324875b11ee1bee37d88b1916e269210fc1a1000a0e4c0e683511d4a0634458811d1cea0bac16e8edf1d721e540fb8205057e3a3c76c82f7043d22c60d08005072607341a88ea5031a4aec15e8edf05ee0b7c75c81f7040a3a3c76c821f8cee1d6c4c882a08347272447741a1831a061c0c4818b1d1e3a6475881a303ee3ae410f825b1d860b7416f8e751dbe04740d0421f830e3a3c0d181f71d72062c75881891d3206341c08e75009204740d5862d0cda0b0c76f837105be3b0a0d1c1891d3206340d181590cd209740d241a383163ac40c48e99031a08bc95381a282b3002437881591dbd0016752818d000a087c11792e9034922be1278e60843f0014752818d043e19a40d281a904c209740248ec31d324bcc73a421f800a1fec768818d1db6002476f82af0de2056474c821f035200b4730809d09724b1210fc00500123b7c37881591d320abc76d86510ff63b4475286631db21d6c730809d09724a9410f47fb831a013433781a88de33b6c752818d256e06940d18ed10cc63b6473084d30eb612e465c929f14b209fc3c342af80123b7c76d8ea50da61b5476e8e9902b24adc7688e6109a609e425c929e82b3063412d8ec305a60bac7588e75009204740d4862d04420b0a004cedb031a19b40d281a9002600b402680491cc23b442698e7502b2002436a8e9904b63b0c1688eb10343088495d41599db63a943a1875b0eba495476c8ee10cf61fec36340099db6194c25c84270cda1be44d089a3116222d449d88cb087a15a405d809d1d32096c76182dd05a23ae47588b3310021ff43c68bd2800b3a940e681591d62001475c82c705960b3441884f31d8639d476f8e99045e067413092e71cc23b6c47c88fb0daa22ac4578905133a23c496c800905421be4194861f0c9206c476c81fb1d1d0026752875d10863b82002c1591d6200140d0800904b6097475282051db23b6c3ad8ec303ee3a3c33b81cd0de206c447788ab055d1bc675282051db23b6c3ad8ec303ee3a3c33b81cd05f23b3415788ab11de09d40d980571cdd0abe4828922801300141028ed903ee3a3c33b81591d62073474c92ef25ce0abc47d88af11e206cc0048a5d1db619243784a5d83423a6497388f91156056475880051d4a098476182d325e23b7a4dcc0fd016d068600281591d6226e402681a1009239d416882d91d86297476f52ada55a12e49704a5d908e296e7688e611db6134c25c8a5a937300141028ed903ee3a3c33b81591d6206340d586470cd219bc3368edb1da23b7c21387910de2243c74c4991921206c44c6c8b111e5243e0c681ab0cde3b443348edb1d4a398426984b914ba4a7a378c98d0daa240431388b713210016752800513723a62002c22f040a3b640fb8e8f0cee056475881cd1d4a063497580051dba1bc40d5862b0c8e19a4337866d045a3b6c7688edf049a1b4c21387911d86189c1b7898b1d9a22bc17c88f103611bc60ac8eb11d4a01247308e75049e092c16c8edb1d860ad64238ede800b08bc0fb8e8f02b23ac40e6818d04f209dc7378ecd00ae0be40d788ef11e222ac4578937132622b4487898b000a06ac016804d009239847688e750136109c08b800c800b081476c81f71d1e19dc0ac8eb1039a3a9432386690cde19b476d8ed11dbe1d6c21387910d3e189c15a87a70de2001421e52eb845e3a940c6801103564ba67308669049e3b6a279c18d05960b3473a84f31dbd4b6625784b924f63b42418c18d058e0b2c1668ec31cea3b7c12d84f3809219b40d543ff885a019c279868508c90566752818d02b239d4024811d07fe06ac31686630cd20b0c76c8edb0eb620c496c8237049a32a66548e98a5b307341508905120e22ac45788f9124a263474c837107363b0a4c6c6d5043520c60ac8e75031a01241ff81ab0c5a493417b866d1dbe04741618ea510623b0c1b8836d1d323b3497583f51d7120c616f83f11d720c1476643ff82b239d408e8049039a063496c8e9925f20ffc75c81f7040a4bbc7478ed905ee4b9c33b924d11f623f431f878f0f2a20c445788b11dbe23c44c6864b03664a5c00480511cde189c01586d70daa055476e8edb04c20a041c5492388060a821ffd2f902b239d40c683ff249a1e5476f82df25f50ffe96c8e99045e4b9c47c88ab12460ffc1308ec305be4ba476f46df8dbe)) (q (ReplayFast.packedGroup 6 0x3ac415a8ecd05f2061402b81af11de23c44e489cb11ca22b496282b11cc200e404d819b0c4600323cbc61f030a23cc0cc81b0856b0ad40e680051d063a940f181cf03ce3ae474787971db1232e40383468f2f002c75880051d061e5c16b8ede8f2f0c344008a5b08260d1a15ac00b1d6200147418185056a3a3c137827d04f63a9474c8edd1cde08c496c88fd137623a416b82cf1dbe3b0c94f924c856b002c75880051d0606144658e99056a3b6c32a86d5047a2c941568c67137623f410e8003000e066c3cb81ae98cf061447488f3033600040d74b25800a3a0c11e8655030a4afc4e488e525410ad659282b51d852c960058eb1000a0b3c74142b580163ac40028e8305ae0ad2465c00b1d62001474182771d4a3b7433c88cb11de27244ce88e5254e3b740058eb1000a3a0c0c282d7059e3b7c76188471db6495432a86d30df2066c257804118cd002e73a83a700163ae40028b251d054ba605385f2a5cf210c76f4e7580163ae40028e8305c20b8c73a8edf116f064c45b52d98dae32a295ec0630b654ab608e82bd83260af2654c09f04392c9616d8ec2927b1994425443d884e12e421e481792f224f23cbc1a311c91bde0c9862d0581113e22e849a86ab064c95e82bc8343131c424406b88be00aa01ec4270ad610ea005cea5000a3a0c00581cf1d1e0734183819303ce3b6434081cb00d201ac00d8d771af20b043cb85b310160d2a005cea503260014741818519520c1c37b835103423a64118844f164a0d540e58ec303fe4b6476c803d0f1e493447289c911f22624956800b013e205c76e524d800a3a0c0c292a0807b001474182310326061492692e91cea3b7401e827f033639bc472809f139223e410c4b25800a3a0c31a86870d023b7476c864f25d1113e1a8806525ce39bc3ca8b251dbd06867528ca90dee0c1c0c980051d0635dc6bc827304de0dc476e8ecd1d8609140d0874324aa1d3c3a98ed91dc219740ff844ea5d3064c0028e83030a08c436b821b11fa26ec474819b007a493473a52e7860e064c00d82c0a49f027c9564b25800a3a0c32c81850462027c10c88fd137623a4950400b8dae19cc0054355800a3a0c1188b2511ca272447c8355013e39bc13f827b1dba3b3436b924e8def32a41838193000a3a0c15f82bd0f2a047476f82ed1ce9068659283f111ce06841504355800a3a0c1228185043a4ab436b83550dee3b72654cea5000a3a0c0c28ca9139223945928ec3258a4b64950d2a103354b660028e830cb23b7c0028e83253f19549704b25800a3a0c0c28391048a0ba476f929f1db619540cd8b25005a010408e8ed10aee04b294fc1930f2a4a7c0028e83030a35dc6bc866525b2066c592865b0c9e49347688ed9061610ac025857708f6113296cc0051d064a8601c8e6099533a3c75292a119514b3604d80e901654a8647c88ef000a3a0c0c282f7254206bc3128679000e015c76e8e6f258a087413c8e98a58b001474192a7848e3982654ce8f1d4a064c0028e83254e0af416087951dbe32a40028e8306a2061495f8e9906e20ba476152bf91f223bc10d82190c4a001c0d952a791f23a940c980051d06047473a92a7257e0afc3ca82ed1dbd4afe0028e83257e32a6122823119514afe1a880051d06061410d92bea54f0014741811d11f223bc7478ea5030a18940d98007254e0d4495692bf9d320dc459252ad830a08c410c52a7823a39d40c982bf0f2a3b7c00282ed1d054a860028e83030a0bdc1838e8f039e06c294fc309023e0b02944c801069d49ee2e285b2a4a31dcc3644c6798ce3b42661c06b0395319e0028e8305aa0b5c73a8edf14bb012c93d4a5b831e00147418ec3164a0b3c1748eb11dbe0c1c3ca924c902f09fc737480f901e167440b400b843a002c3134a59862e4a8a4d2c909132f26ec4cb415582aa054c01549a181fa39824c8c9cb118d24ee4e889bc924703a414f490f915a0032465c187036206cc17c80571d9a09d473748afa5520a9a32bc4270cae15ac21e48ab831a4942263c4c70be506a60c6866303511bde13e8ecc8de319a4279c18d0351113e34081cb0d8e01a403588050fee16ca1c0c0670b650abe215844e843f19ec36441ab8daa0e020d2c8c70343272c48341598cda00260c681a4800b06340d0800506a206ac10f822f02b206a400982af1dbe002495d825d04c23ac474c83571d850abe0d5818d02b206a40248e751cc200b410f822f0ff63b440d082eb1d86096c1308e991db60abc04e84b9257e08720acce61043e08bc0d5866902b23a6475286631db23b6c3ad82af0c8e1fec76883818076027425c92cd0df1087e0d58ea5031a06943348edb115e1bc20d5c1a1000a0d440c6821f03563ae42798eb105663b7c17288aa8567063463341ab843e07340d0800506a23a940c681f7040a3a3c76c8677056619b40d58013005a013402492bb1cc23b4473a8eb105a23b0c1c08e99046a4ab21c0c18d034200141a8866d0356004c95d8eb1009239d4730804d00223a9411686e31db6093c52d42b3840a3b6410f81a1000a063476f82b31d620e0476188cb05d63a6437b8e748567081476c864b03ee3a3c33b821f039a0684002818d05660ab416c8e75009206ac334866f1db63b4421386f71d321b540d888b58c4e23c44e5898a8def494c02481a1000a0d440c6822d25d6) (q (ReplayFast.packedGroup 6 0x254e4c28952a6c3198c36440cd924e11c2064c0c9019a00aa9afc53d0c2d4d7629684ca97f72fec208535b926610429acc827104a19129abc5f1109d251e4e18946a6ab191447987c710194d4e38186fd0c8932de2808cb6a6a3208c1f5932ea69f180c44d8618a69b1fbc4de89cf93a217fc4e7885aa69720742ff83c10f8a216a97dc60325f54d26303872f10ca16b406b929ea68f0ccc3df87ee856b18241f482b48af3128c267456f8aba15ba220c5791d32110438853458c0618629a1c6970d3632c29a0c43324694cfe2298474a67b1dc499dc9c1138626c22bec5c70af922ce3e48810801b00344bc88b2a65b20a499653398cba191299bc79d0fe14cb61f1932e862b181c18a49c58fde1c5c99689c492ab27444aa533580e22df2999c89b0c294cbe303932e8afb15842be4e998ac23a62345c5610d154cc634d85c100e2114c2868474a65f22243988868a65b1dbc4d9c9b513654cae2cf85b110214ca63828848a64f17cc42492550e0a12b2992c7cb0d522032991c4410af14c8630388870f92219a2bec7b30af9498e3049262a63f244c4bd531da62a1faa98dc79d10a10c7e25185f2863b0c742d8831e9aef1f54303888d1aed0f7e34a876e862b0f7c18a53198c06229c97d53178096058a98ac6a7137d4c4e44e8422a62304ec0a283e502e54c3e3d387eaa61b050c98652c78ac24b1a986c2ff26170d9c48a891d939a2472984c55d086615b2489c9d112254c1e39b9300a60b1fac49dc93b1225245e4ea89c3122e497a981ca5b137925a64e889690b294c063e787d30c89185630185490b921852499c93512654bfe4eb895b936a256a97ec7050a8e133a92fc7bf065a497a97dc54f0c354be644f8618a5ef222c30c52f38b824bc634a87ee845320cc11452ef873e106a976c14507a54bae2de85210c214b9e2b285f284530f741c4838b057208a2970c6810d914b1693b815ea57f036401552a7904a212a950c6030b96186294fc53b09f54a763e688108d6b1ad432292558dfa209c424525181ae49d2470c93511c1493e2a28616a49b17c44254ee1828a0eb40af4edf85d2421276ec2ff1db7270c48b4ed98f961f1c3224ed190520e9c42548c7918e273a766c82d1056191275cc56510561e6a758c5610af93a6621f85789d1f14bc25184cc9ceb15842bc4983930a260a311c6dd0ee6188a477c60711dd39be30383eb0e6221aa04bc45f0b65025604a800f012d398633d865d24a135e639b873b0c891cae44787c90c0e1eac3d888230e5535de41188668e572194393c7270e561912661c12302c532ce0a2815e87a718241e9813b02e5300609c8c0098cf053c0648170923724d448d49638b9a1af440a48fb91f6258a592c14b02bd229630185cb11492b764bd8a5b93a2273a114c2290c89268630188ee928b0ab417948a5914a1862493c963139a251247dc9cd13a523be2e588ee91f319ec43248f38f561ec432248df930a237a477c8970c3123a64c18985138d231e4e8892a915b180c94e419b8b8e2042020c04103351e5e2e2857a8d1710fc2bd43c980ee0f1e47789c911750d1e34586890b650c5641782b58faa219a158c18f0d16330a10dc6390c7a0484161400b800a3a0c75292a700162684752400b9d4a0ad476683f905623a9415a8ecd00163ac40028e83030a0d1c75c83151cde0f24747827f04e23b7474c86d7043623ec4e58907053e0a940e681e70e861d4c92a8ed9078e3b821e4c2f9039e0a7c48489bb0f2e319a18acea5056a3b340058eb1000a3a0c0c283151d1e0be40e78057053e4aa40d74315868e3ae40058eb1000a3a0c18a8ee105ae4b9c52d43c78d02201c1a9c65d0d8d0d1e0058eb1000a0b24741431585623a9415a8ecd00163ac40028e8305ae3b7c18a8905139223e4493924f1d3209cc76e885502d60f1a18acea5000a3a0c14f82a5039a073c0f387430ea63a3c76c8edd0d0e200432f86c685633a9415a8ecd00163ac40028e8306ba0d4c74c8ec3056209cc1388edd1cde3984087824701d222b40e681e303ce3ae476c868111d2495418a83ef08320a94770890502d621544e482ad124e0f2218ac2b51d9a002c758835d1d320ac41398271021e3a940028e831cc2091c73780e9115a07340f18eb903ce3b6434088e924aa00e418a82a5120e272c46392cc862b001474182b505623b340058eb106ba3a64138810f1d4a39841238e6f01d222b40e681e31d72079c76c868111d209cc1fd83b5076e3b8440383471db61a047308d771af20c4c18a8add1da2134c25c8ad111e62cc256ec66108f61b2a479c86d0be205e2474ce6f1d9a002c758835d1d3206441a98ec306a235e4371825f06ee08b400c81cb062605e465948ad9d4a0ad4766800b1d620d7474c82b104e239bc73080e9000a3a0c01c8247021e0d4c7618185115a066c32a864f05923b6c76c8eb904be07fc56e48ad9d4a0ad4766800b1d620d7474c82b104e239bc73080e9013600147418039048e09cc76e83531d86239c47489cb1376241c46482a3016e1d0c92a874f095e1b8c12f8ed90c47197438842b1856a3b340058eb106ba3a641a98ec31d4a001474181851d1e0be40e782b11cde09e476e8679036223bc4e488e51cc2001474181cf00163ac40c282470072066c16b865525c23b7a158cea5000a3a0c74781cf0016) (ReplayFast.packedGroup 6 0x518e008808ea8c30f4420e529d867e4a72a2fc5b927655176051802aa8b7020c01554598cba21429f0d3e109c1515e1658366a8ab14742918caaa8a70cf420e5451886647eaa27c5b102f151360e2802aa8973b3443254498f7a1faaa23c69716bd1aee35986bb0c8951160dd820aa887223441183ad10955106332943f8dba1912a1ed2c3087150ee3618814a8732e0c2db8b84a86f1afc40747358e721cd432254358cce112a9dfc0c3277d4ec62b693b1098112f62fc84bd276215b2a19c56d262a1f9aa18c941138d50be3828703089550b619687eaa85716b424d542988b613d2a13d26726b22122a12c69706721fc29b3c70326cd508e2508970a8431c142a3878ca83f051c0ad541d8bde133aa0dc8490be2056aa0cc45325354eb62fa85b70a2a10cc9d65417889a199c267541582f2036e06c80db0055504e34d9346a823221c411940f8f922192a06c4e101de1dba35cc6b90c89502e219922ea81319bc157540792b62602a02c45b0aad500e1df925ea8031cec39b88f2a7ff1b7438853fd87d205ca9fdc95b13ae217a9fcceb1108605729c1d383011d4fde44593d3a5ee208c9e953f58f4e15c29f9d31d0ae14fc63ce8570a7df136c97f8858a7db1a9c2b853eb8f3a15b29f4c1c10fae1a329f3c7d507d221b29f2c6c30d72112a9eec14b074e20a49ee53e380b6023a9ecc7bd27b14f864ad88dc812f018c04b53dfa6b217ca9eec84d109617cc33286e10e214f6e9eb8498a7b31c5c42c53d78b5a20529eac5db10b14f4e2ce93d187d6219a9e7c5c30c394f36021808ea79711dc493c9270ad94f2640e87bd10e6216a278c6e509e212b29e3c45b09ed4f1699293c3a6b2212a9e0c4a709994efe22984dca77b1a7c4b98994a777011c22453b9894a17ca09bc13d026d4dc674c843f26e14ede045811492bb25742b653b5907e17ca9d9c4330ade12ec9d8c95112c94e662fa87a727314ebe069810aa75b15bc353897d0c2103362fc8433019a15ba9d5c5df13b14ea62e192f6a74f136c3b488b9917226da9d2c13500554e8e2cf9270a7434c542b6539f894613d29cec5cb0c2d4e6e0a583a702b94e66308895d0ae14e5e0a2815a86b70d6c4b852f1904621a24bac87d25e100360068974a72b207442d539391164e3a9c8c66108954d8e9b187e6a4f3013493c538f8faa4dae4118866a6c7163c23852e59046219294fd36b10c94a6e25084daa527012c225528183720c72654c4c50be5274638b84da939b1b0c24b49cb8cc2111a4e4c8eb259202f24e1c90f117915fe0498043008e15fa4e0c043008e15ea4ddc13d136b01842d94137826e00aa4a6c4bb09b625544a646b58d521ad2220c561088106ae12181aa935b0bac9b149a78c0a4a7a020c65b0081267e0c38ca8887b194c21e499b86764a6a4c7c1d9250126160f09292926b062497241af830e06ba0d9c187036506de0c381b68363061c0d8421d8312087210cc189043110e621384388877109c21d45738aba15ca26ec5fd09b915c62ae85708adb15742b646118bf6184242dc5ff10b505b6300816c90bb17fc42e48598bfe2162430c5ff10c1138e2fe84e289c317f427044db8bfa136a26fc5fd09bd248649a89208bbf26142ef4941930a25024a5c985129511664dd8458917f26ec45f4973939625ca487c9cb121d24e64e58938924b272c49248e79396239a4c5c9cb133d25464da8950920726d4481496b938625aa4c4c9c3138125b64e6896c929f27344a74911939a24424b8c9d112e124a649489ac92f324a44cd493f925224fa46ac97911a923064bc88c08c4f272431349779392269a467c9c9119d189e4c4862692eb263c31349739316189a2efc9770bbd25c64b985de92db25d42ef459592da16524b7c9710b2925ae4b58594928325bc2ca4459928211629c6c677036b061c0da52eb8bf64baa9afc02105853a662e28e9890bf17fc42f48f98c0e23e2927c603249d4cbe411932e8f2f15843cb52f78c0e4bda97cc60325f1195e01f8656a5b3062496c4c018c123002938c60924e12cce3368b32a577064c95d44478856111a226c42b08991e6e2b2879a86ef06441bb41a7831a069a0e5c18f0395186e301861a8c2f180c30b45818ac216022bdc5610af515fe2b0857e895b10bc256444988561122225c42b089513de30284f68c3b180c30e4465885a1192116c191045913e630284f889eb181427a44fb8c0a13ea27ec60509f921b6303886c90cb181c43248698c0e21a2741c0051d050b0e0c982c2858b064c16242c183260b0215fc193057d05de304817682e318240b841738c1205ca433c60710cd21ae303886aa64317249af4d7790464c821eac3d51aed3ae63e78eb8a5630644958526f8b9249ba30cc6030b9218629c5c86f25414e26301854f1136186a9c3c12302b54e1641183eb26414e0e021815aa623182498841798c1205e292dc60924b54e0622e85b2a6ff116c29a849aa6fb010c9688092a6f74d64994844aa6f318240a2813b01a605c29bbc5cd112a1af4406537581a605460a883e102eb18240ba5373a6061faa9b6c60726d94dc642084d2a6df18d4363536d82760fa492d53238ac21edc99148f98fa623e29b5c7b70f5e1c9a9b4c12b02b54d9e37e9300a6cb181422d85b2a6c70b94176908698cf18246334483890616ca9afc60326bd)))) (q (q (ReplayFast.packedGroup 6 0x500aa41c84d109619943dc94718c721c429f9c147095a17ca9f6c14705794f8644f861aa7674f840b653b1875a107a179c2f3262b0eb40b152d18bf210cc9d84edd845a09e4416886c9acb3dc411d910099ff4acc4644ce38d82153424b4ce199c233fc67190f304a23d1a67fc231048e09147a64ce3847208ec7b14ce199c241ac78e823f20a933866708f1b0496416a670c23504663c8a66ac231048e3d6a669c119027d305e00792d092cf012417ac66d25bd0bce1d682f319660bd444f841e922f31044388c448fdb0044010812c85eb0bcc1d6948b06860cf4193841f10de223444e82f50fda2e6c5d68bf507824fca3f6cceb1a0e35bc15694ab1db90bd61d682f3083e2234437948b067a0c9c17a833d2916048c19385bf122e1fb4a4b8cd90f7a334a3f6c5bf0f7e52543f68be8922f1e9c5f48b950fdb2e9c9a589d51db62d54098947485eb048c17a87a717c50bd65d4948329521fac4de8a5b0fda207417a47ed99da35941df8c5e85eb216c9a583c3182d0bce1d6948b067a0c9c20b83d907ae0bcc3f6891705ea25162df94a885eb528c3ce83b112ce048ca42894505ea04c45aa8b5d29422d5a4a2cba9174e52845d742f58246335492f82ad122a24444a282f5170a065466ec70704d93356a4b887317d2497c2fa93ed1229259e0919485172e2e544b38b9c982f306460b89671839334e66b8cd519b2259e3d394a0922f1fb417983d707b2105c1d883ad067a522c956812306860c9c30d92fb28fa528c3ce8cd329262134383949d001e0044021804901c2083c0d6948512ce245c557496792ce0c0417e8131055a2d2a4b3c9151222245c55689451561245e48b80e701ee03f47354917922e040c0798e4e922f3d7c78e82cf1ec51fb617983d707b2105c1d6833d29160d0c1938cff0fda245c97c85b529462f9c30d84ff28ee15241d881230f3a334ca49884d0dda52740218049041e06b44b38ce319c2128466e4967a9562f541808967294d334e35b877f27661ee248bc3b1064e33fc3f68917262a334a9d9c8251099245e48b854d290139f6a49884c922f1b043c687050e06245c24b80432939245e02582ae8fdb51f439987ed0f160824a4080d702251fb629d948085e70f5c1ec83b1067a522c1a1832705e6245c97c85b50b921fb46698cff97ea33a63e28b9a99a72f9c5fa8b9b175a2f7c5e5855d0bfe52ac15684531cfa0bfa3f6d48519d21fb45cc8cd317391fb62ae8cff17e62f345ae8be10f4e1a54300813108a61fb267fc55d19fe2e845e487a710e251c267fc5ff19fe2eac5ac8bdd0262114c92f8e7d923625ba67fc8710d2a1fbc4de8a5b2696217c38b8ba499d32e545f28be916aa2f1409888710d2a1fbc4de891314b6497c42f871719fd334e438930f137a296c42d885f103a1c5c66947ed92d226f43f6491787ae0f6420b83b1075a522c0918343067a0c9c67494af290a4ecc5ca93b31cfa52c45f48b55269604c448b54b1974e4ece2df87a7276552be5cd93f317592b7642f8add0c214fcea5582ad17ea1f1440e93f305fd52ae0988b5aa7e73b6c4ea8fc910b533a65f68123064e520ca51879d295252ac2e98ce927e62f8a674cce91aca20744388d04a95752a4a558ce91aca52b64388bea9acb52a462f8d651a1204c4156925f122a2444353894505ea529c664819517a21c3c13654aba9061fac4de891314b6216c62f8d0919da04c492f54a98b762f8aa53c5f90ae111fe247847f0b65529633f867d0b65528e42594938be2057a179c3ad05e652727e5cfcb09ed51662fa8570928b0e5c4a253b39cfa525298ad10717ce16fc2e08bc6a20f16dc2dc8bc69f970a0427a4ce7a62a15c266eccdd19ce4ecc6704fc99cfa2fd443b8bf09cfb21cc43e8bf299d333b44388ce889db197ca2c42f3882e0eb41a180430092057c2f785f11096213433287b90c6a0bcc137827704ea083c27c84fd08fe49a2179c3ad082e057c2f8884b0686213433287b90f2618e431a879d0bde17ac009833d07ae003c09f80490096010c30283d929164ab4091832704c61c442668e8f09fe14b429585cf0d8a16cc10784ed035a3f241d88327292652045d494831cfa2e5c15682fd122a24441798239170939f673e8fc120fa528c7404e7d86ae0e5c78f90671cfa03e457d4fc9a902524c5d48fcb072e3f246648cc510e241927e5cfcb220e3a5ca51c0ed055a2c127e4c2cf072e3f247a480e715f5524ea4085bf292605f45619485157652864399494a927524c439949f90fa318aa49c5bf29264e64569549d825a051c0af547b847209148814edfa8f6527476f91aca93b0b4c16b90a0a8f742e4a3d9218a9371f144e7c9cf0c21259e48d8966a9331ef43df8b06a92f52143f589bd14b652545f4934b172952562fa93f2a92705f45aa8b590a4e4e62a40d48115814ece2fc93b2a9230474096548f8b761e9c2fc93f2a91b10cc2b7548b873e2c92a44c7eb290f23a430854858f7a1efc5ce54838f7a1efc676548196b605f45f6547f8a76045210cc09f043151f629b861aa8f70b3c8e0441988324d12a3cc91b13b551de2a1861aa8eb0f0492f54738be2057276ed34b0f8a0f0476e89d4a5c74b8c4835471a6e64d2aa37c44302561e5aa36c8b10df151ae398886a939f273c4bd54698e0a132aa33c5cd0d7a124aa32c547021d) (q (ReplayFast.packedGroup 6 0x169c2d485ab0b32574c6cb55df84ea042a705c17f1709374e703824f1c5d36566e98d891b2a09146c04dd39c1637241258dd2abbb079c1238b5e9c17091c1288e0aabb7198c10395d9808a069aae1c2012b85575e46088eaabab18cc38855d384aa3902ac8c2352b21574625c8caaab9f017cae6c6870395572e3be8352aaab55545cb55c987a2106aae2c68103955136111944cab43212cad0884e985b30cc2198c2cab7b181c30495bd2b8a56d4ae3d5b318755716ade86070c12305466d8cd1878633420d5c6530355570e340805f03955706248810aab7f1b4c37c4de59ba6382c0e78de486b70d641ad55bd8c1256f4609c3bd07760edc60955bd8c0e1824ade8cd9076a3072adec6070c120ecc1dc8c2aab7717942f186070c120fb4110838cab6f4b2405955a78c0e1824ad386070c1256dc5fc95b9878631faadbc6070c120ed4601c3b7180556d61e283c1183d568e02a95a2ab670efc67d55b1813e0872ad7c055036956b636b821cab571d3c33986a086f70dec1f655a980ae568aad3cc6d17ee31c61de8c70ab4b19ec30286070dba1dcc3a05583800e560aad1c6790365562e04f958aab431c1c4544c7780ae19dc0d94c7598f231dc2818c74ab3f1a84acec97911ed566e5a2959996de05f455552e3a5c60a7a8f1c2dd05c2427a17ed09123c6079c8ac42fb85fa164c17d55978b9a024aacac03b08724b0c05a55938066492a95ac6552b1e4ad437c54d98ce65362ac8c09d2b15536632794d92b1f00e4925558d890e4b72ac5c6d705464b8e971821cab0f015cac355898546069405b55878cee56161519583a55206caac0c61f0c4a1be2abfc93f118555f604e821caaf7114c28484dcaaf30e9c592557782fe2edaabac7bd10e221626a7c5b110ca09f44334d459a8a34fc2848d4eaae70b841659066aae355c417082cb210155c684782d5234134ee28d8d3a9a7b14142858d3c9a77143c2908d3a9a8b140c28a8d44aadf13d427e956d8212156aab5c05d2a9555a62e387b31ce9559e2468661008e1132968c5b925a1046e32e86651019028608d80a1005555965d88e991765558e28787172ac221642c3858f0c22501c26d556193ae27644ad898309b61614308555f8e2e27443e293faaabb16f429089ceaab73d8c835825522c955660238661091a112aaabc6e30cd209743884c858d2e1a546425555955e05f45a4555384ba546a75dc339065a2d82742c32d172d07a60f4908d209e077474241e99d7607440f48e909d773aec0e990d4aa47119c3624e898cce19ac4284e7b9cf6079c0ed81f31cf139ee73d81ed03aa3a2273dd5231cf5554683c82511ee5553e83b82511ee15536aa6909b1f26091c8b1554daa9a3dac1228f28aa9b09441259070a6871c2c4264c6996be4d0c6348ccaaa97010c049552faa9654bc7a6823d1e4554be121952eaa973e5484e823b22395526aa4823f04a24182aa4cf5704723caaa9fc5bf0a3654faaa3c1d503b641aaaa2c77306a5550e411884caa83007400f9300a3eb55048fa90a3049a42528fac245049247d2aa0d06d22e6094c8ae553f90fa5222a9ecc9f055a3292a9dcf830fca3e6aa9cc88d276154de296861caa6b3e6c11d9120aa67533c5d4553189da1b1aa97c25520b554b6179834aaa5708d47ba5529a296456c16682cb0592466480c896720f14a563db92951ce9549e83190b5046e41daa92cf2f216a093c83b5177a0f23cc412790b6a24f4ac437483770be53e7e8939177046a3e7aa43d4870fdd548e0f09046aa43452c8428249237d54660a19403077e546282bd0572a4208f411d8f7caa4342041218f1ea0af442482b82551e91547ea8f8f1f04623d7aa8fc23b046a419aa8ecf4921de091c82b551b8cd20022a8cc915123a0d8a67fccff2495545e2e1934499d3214ca428ce8aa2b545428e852717a5545655f851b156d544e249820909294a7e94f884ca72b1ef49ca55118bee1842a87c5f70a361842a86c5f70a2a1842a85c78d09de1e12a84c18f031a083aa83c049009a15ea46dc0850229175e46e895b11b61804061845312d6175c26e55058b864be2a81c5db09b554060bb85ef0b5e13f2a7fc98925e553f64eb895b13a14afe932884c827305349cb925b028a05d40958139257d53ee0de868ca9f316bc09c84f7095600aa345c5c50d1553de37084aca9eb04ac0b154f393121fba064c14d019153c603f80cf02154a7e4119367253d53be32e820ea9db06ec14140c9819212760a6817702ea04e424e54eba60221aaa74c0cb019e00aaa73c149028e5396042807f0055538e2a08114a9c33b34983c867260e21a2a6fd279041d537606a8110a9b7022c08954d98d42535e4bc88eca9ab20744e754d3a8e6212aa68c08b0a82125aa67cb4b02fa2ac2a66c6390f71338e0458ce2a99704c4a3cd34b28f251d20a6c14d026a05caa64c7c505fd531e2a68114a98b0efc09894030286246446f816ca9871c3c42654c1848e095480954bf972e0ab45d454bd8d4201dca5dc8c1133152e62778556a96f128426f54ada95a2fbaa5acb3910e22cf2a59c7071099054e0a982c0a74b04e49d249d18a2e128422989d0a963034c0ba530b855a0efc9859402a95f14e430d54ab8b7617045e25431a8621fbaa54c71310c9529e2e4854b0c3952862a2861aa92f037c0ba54038262) (ReplayFast.packedGroup 6 0x4daab4dc4a108a64fbab4cc6ad0d6e3b32b4bc6170b3613ea1abd1cb22220d5c8d0569587c620bc1d2c14b07495a4e0a4815ead2308b431592dead1f10b42b185b2ad1b0524054967b02b617cc2b087eca7e700842b393f2ad171bcc3b653a18b764e82b44c3530cba5752b43c205090a013ab3ac0cf038a59d2aeed09322b64794aee8f8aaa4f549cb438249046244cab43d195047a4402b42cf710ad63c1a87bd0f7049e08d489450f7a2f2090c87b55e988be57a2b41d51b001219b4424523588661a6c91a56819e263c041248f06acff17c441c815cacfb168c2b282c3064159ee2f8883902bd59e6b3c8401081245aab3cd15b08064742b3bd67708020fdc204915cacef59dc8a78403238559de1fc83f3229959d622f806c983b0ed460e4b3790461cc4444886495a72b4c0bd818118a52b4e569817f166d59ce2dd930eaca7551440e8393055a4d3e4e9891d06cd27169a785550c2d249e2ae85f912d922e645c876e8fe31ef44e24169924e11c203ec7bd12aa05a4b29407b80f6000403e47e98fd2161c3f856718e6650a2b37ca5b2a8959b63de966b8e2e217c97f94b6acd317e42dd869508664e869d087f0accf1efc982d30528054c762e085f908661e9c98e526387c2498a9e8c82327a1533631594ccaccb127c2508bdb2cc7035c9e3c535278d4fbe3de881d0e2e4fbab30c6010942114c238894312aa25a40b4c16909b94a564118867260e167494a565fac6a0ebc926565d872a0a54208565b8faa1f3c16056598b9214c430b56578b3e185a943ceb10af61e7421887f1250e11c2b2ac7170a0a1db2a6dcaad02f62d1a45ac54d29b51e463c888b50365594e2ff8a5b12d21764b1f56518a72185c2cd859f09ee17bc0b8564f8bf25232b26c6970d2a2d9a60ec3b3076e3072b25c0bf01ae05b45ed85910942140426e5649852a1bcc1ca915d108a45cab23d64702f605fc55e564796ae060455454c78116531ab22c5c11312251c3f787f10b1e1e743d3847117d210c4b1452b584aa4ad2ac3c1db2b0d558e43b9562aa330ab4a8c530b82864c2a76ec0a31db925d62de8974819b16e406655b5877656d2b21c2352af9351669d8d449a7b143c69e51e385ca478a22cc94517cd10a62148458aa8b21d4b2145dd8bea17721b2c66b06c94ff633d9544830b04ec9fe4041830a010221ec03b08794abe0c992ae8af7170c2bd53238b8a4c8ab21c81d076e58fab20c7172a062172b1fc7bd10b558f69758521130226cc3b8563b8fa61f3c766872710d149ee2b0927aa63b4c742b656398a12114c26d44f18be60294278494d89422532b1bc81d2ac558d61d7815ea9630514a585633875a32ccb1189fcac63042cb17c08b0aa158b627e85509c9b38946ed82d71c9958ae2e38e74a6bb10ac217935cac53170c73a562781ae13dab12c42b085a18dc31785c90a96124c24a808b0d8d588e215842f2c3a3a9c437889f111a2274b1096230dda55e45168a311452283c85887bd0786207474784cd10b6287c27f854113ae1c5c74889b30ed1588eabc8ea7113e54fc44e888d2c3a42c65188a0f103a42c2a9fc42b085e1342545c60515154e662df9398aa6b1ef4a6a54938a821332753c3ad29263a9a858ca2d144a28a45078a1d146221f42df85f70a361ef41e189ce9d4f54fcb11842b085e3a9c1d6884d099a1504abc870f29425874317801725be18dc362801f00520094af28a2d144a28a45078a071d2221f41cb9535216154fe1d68ea7109a057c2f2884b0f3a4c54b0e80170c76158c014842d0c5e1c44b0d841f064e04b4a8b8575145a28945148a1d0bee54fc3dd87bf0b660c3c5055623875a587400b863f005218bcb1095170f7204b4a695621ac4228927f2c71701863f92753c3ad1d4e58840b18017005204b4a8b8a24ac4305f44f24ea7875a3a9cb0fc7071cf957de2f8884c9d4f0eb420f83d1075a107c1ec83ad25f6587400b862f144a4b7c5168a0b140e28c4439813128f257dc5458a0e9d2328b434a8a18931f39ec753898f209e0794748561d802e0eb42159569005204b40b1561b8756108aa34c54728d158660ca952f04a65522b0bd615222209248785615846208f48aa505b869629ae1e8841e949729ac54c8a4b0672005c0148025003e2984af28397032e416c843907d06ba0d2c1e89094a8cf0d0c2114a8b885e158c0a588290be52a0627f946728d22a2c281851515012a2e545850914fd51a6215842f28d1584e41186072c2310bc2b181450be529f653e888110f62a9a53eca7b10e629f2b07c42b085e1c14268560d9ec23e1c11b8f4aac0b15340464ea79cf63a9c83881d3218d519e215842d28cd5806b0288830c8a580450b93150c8a21dc2158017005257fc55395690259582e0be89ecac1304ec191560786da0b0ab02ca250c89580e1d083cd083d580643f887d10e22a6c53a95ff87b254e249dc93b280557f6447940e8bbb16dc30843658aee11321b1c3650bba0d8a35cc6b10d7157ee0be8aacabf305f455955f79bc238ec1228e1cabeb1cb43948644abe706e419055ed802e57b2af8c48d099957be0be8ac2960f2c4c1df8b06abdb1a3432255eb84fa08421c6c19303220e32ac2c0572b0926160c38984abd306ec03655e78c0e180c40388a8abcb0644116863b0055578e1de83b5175d578643a8beeaba7))) (q (ReplayFast.packedGroup 6 0xa0c36e822c8c7b18c431e871086af55e4753879d2886511ca4584af1d4e1e741d694f52c66106c1f7816500b21d0c1ab96350bde17c4427870d116a098c0c684f3288b53c496248b5a9ea064496280cf04ee042c0888061010255bc2a84357875a53d4b198357031a4ae496f92c500fe198ca3f4357895e3a9c3ce83ad084653d445a963307de059402c96e51d0a4ab451192c5003251145c286f32d6e213cb6f83572cff209c11648b5916a59fc4274ea7aa0a3a9aa90c149045951c624389c108954c0e379829701623db2753d48b2bfe0fbc0b280591d4e5b64a38833d064e4c0aa38cea7288f5b94b6c5225875a106a8fac45f24f5472e31694709fcf4ac42f94ea7a3964c541d6812b07de059402c8743095e1f6c7f392ad06963a9c8fa826d0406042c05f8ba9298a2e5a8fad1f5082e21444b38b850de6548490982cf216d47d6acc96dd12ce081491491750eb64892753c7db069656641d691f5288e53c475396e92589511e20b8841297e46c28fac3ad171a47d476f87b70e2218f431d86dd0dc65b5c96251f5882e21048d891f7059e42927f3d1cb262a0eb409583ef02ca0164257833d1fce5bcc95c96df11262e1437991f5082e465c9098245216d3f9e19e83ad025204ac378944704c606441e8841f1082588c3ed92c5019e042ca26808127fa3214912816b1fcd511e19e83ad0e861f6cb448a6b02561bc41d684171082511cb5b8cc907863292b5bc12b0de2057c67081492a7b1b8c1165447a14a45d48fb9225048a511a8e5d31507de059402c96e72dca3a141d6812b2a7a5bcc95c91cb170954f6b1983ad025204acb5b92ad1d0a5bbc8e79159234647a4126953caddf04ac4b396ef288b01fca2256f3875a58d413685f12daa213a8e5c6f323964554122908eade359ec42756efa58a06446708a5eaddb01fc0df820aadcf58cc1d6812b08462104b728e85255a473c8d196e70de25bae1679090adcf4564b73969329e2516cb74c18d0322098ab73d1cf02be3e24a7881490496297ca2d56e5875a57220e4c193056e0722981d30302ca54cc1e18beeadc7500c5cb56e194b658fab6fcca518de1bcc0cb829120e5224e1e18cc919261bcc1cb8892adbb5664b6dd1f517095666acc83c3077e33b2acccd09078a335a981c1652a662fbcacc881d0d2e58fc98187e8adb305945cb953329962fbab6bc0cf03760a1ab67d14d05a244e2b65c59d0b3e0c8245ac841116a5b2a9c8c48527215ae60d181aead6f09b4b49818d29e200aa5cac04902590cce5b6833317295a965f48b75246a2f32583c0c309b92c0658383c3078a2c02ab8c05b0119533e5f48433179951fe0dd8210a3cf45548ef874f23cd389eab890271fea0b2480e431b86360c642d9496f8faa21aa48dc5990be522d633286670b01224e14891648ceb117c24d43cb80b6032ca2d4059aaf24c1498a83cb2d9e016409886752bde51e4a674675875a16fc17b87db1126510c3ce96a52a221474b10842313c25ae2214c5032a2101662df85f702620bdc3ed8059075a5b5cb5d83c528f254b41a59623141a04ac962807f019e044ca3f88b509fe2e945d086110942114c03e897a80b31f6c17b92ad01c6224c1d684230696073402c8a0f141a5ada02cc32d0b7e04c43df86012806531415689191226246c8d68e272296260c4de896f072e0aa4a8887ef00b2242428a85030cea10a2b6bc2f7255a0eb45d782ad113a587c8d6839717155b3e1e5957902622ea4aff947917dd5ae61d696b7ad7254b25c6c66925bd0f2e98a930507965b3cabc96b7075a5aec5058a090b7e1f6ca96834b02565ae49628b9d290a033c45a8b8cad9f5b4c98256c789fe04521e5d305172e0f2c1ea8bee87975b1c1e58ba8ad8f0f0c44e83ad2c3e5b1c5c243cb873e0f2cb6756d58cda13cab69c3d12da322749d856cf913a107ab33d2c72ccd5b368909103048a4192b65d2c708961602b5cc89d2d72510ab64d47310995b1e1cb83d123f15b1639980d709f15b0e37692d0ad83028c14556a591261efc2df897f13125a943f556bf8752058a4aec5bf0bee1e9c4ae56bd875209b2b5dc3ad26255ae6411929ead5316749694b8d8bee2e34b548b90ad6f05f455756b587864e52a26c28b289a0a22b59d367109959c62999670a60b4c147708bbaad63035493854058932501424b56af838e1a32982d305177550b63df942c92bb1454219895d0c215aae27c84fd08b6156ab33d2dd0b014ede1969666a60b2d641d693b717d62e642df87bf2af22eaca658bf3111a510c3ce93052d4b0c9c21153b7aaf20f54b5583ad17d62fcc5d585f70b7e5a943de83c3103a216c4e789d509fe140c4c48bdd08b65abc19c93b716e15abe5148a270fde59cc3478be528de171496296ad8102126a220c5c508815aae5ac96ab2af22fac5e48bab173217dc2df851528064c7c30856ab87aa55e45f987bd17d62f245d585f70b7e5aa628a96a787865352b52cbeb02fa2afab51c095131e5662b50c7a7261159a60a583a302bd24c64d9893099b31e9cb344c2b8d2a1a5c5714c1d87720ed466c4c1398263074615533da67a1fbab4fc2c30649516e094812b005549ce0a583dd24e514c635d85c90a62116c249849b008e516a4a9c3e72725130628f80b10de613043b88953136d50ce2e085f908661e9ca19569d9116) (q (ReplayFast.packedGroup 6 0x4e9e02c846315664e9ca198bb4a74f4a145d893891776145c34a84a108a65cb45df882311164bdcb8b859d29524e9ab96d2851762114c25085170d2a5a6c38b8b9f274e59a43798b7aa8674a145d8938917761a54b8494af176e222c5df93638f7a50ca132d2dd04ca112a4dfc56d12ca1a9c4a489bf26c55cae34b87e8ae531bac2565727928e11c2b92c7132e255c8e28384dcae43146425093beae3f545c5db438991163b4441783a7109a1994301871127ba1b742d188648453170c75841c9871a0f741148389071618cc11381c9095901ae216806a8a63226ca5942658cce099215cc5c925ed0ade0588b7a83930ae415b81c90a620d3aa46c5f90d2a523406686a70b1e26fc979571d8e264a6ab81d3592e055c6e34787eeae3326f44aa89d0ae235c445bd57178dda1bcc42683af16f55c564c888bcae271f541f3886ca8d71f541f3946aae23147c05886f3097d5c3e448947cae1b162c4b6570b8faa21928fac1370faa47d24a5c94b08e95c2629c88acae0f08c4850570191224beab5cc7bf06621faab59c65d0d89599614c8b6eac9712844935649930a01541e440d181a200aaa5fc82311125acc59b529f90520e9c444929f1da14eae3db870d109d118eabc84629d0b1edc381884e88c72ea42318e850fb601641a4816502862ee4b7c94bf172e0e4cb2387bf2ca6500ca628bef122602fc49589bd082259245f592f305322f1c9d58b6eac932cdc44487cf057e46929d5c08b0215474e4118b3711124d9c424446388c62ea275fc53509111f4641188892965118e0b284632c8e118c1c980592de6050cb8086010fb61f445f591d317c615742fc87a719b22f1cb32930f17de208c3ea83e71d7e219c1a791c310864762987c81d275655128e9c0592de6118c3e88beb07265c0425787db261e2fbc41187d507ce219c436873f17b6141475f834f16de474c8e186970aa2210c8ea85c5090a39d275fcbeb0faa208c1f3886d0e7e2f6c282886701c60bdc25781cd037259245c283af23e2435c2a8846701163afc03d80552d7222ea987ca23144a0e4c3de954513aa276c4c4893325e61044b2e8bc705322e14a378b6f075e51123e8c0592de6118c9978bef0f7a55143e889d5128a2f8c4c4930ea65f0f9c99747d188c60e4c02c96f302865c0440e954513a6275c4ec89db123a256c46f893306ce0da420882ab042a5c145ed87d12e0e2f1c2e0964b2d6e0a1c34d81b916dd5c1ea63946f26462dbc279828d170a0ebc13147d18942288c51287130fa24c8c5e384530a02136a3e8c72d2bea4d643d787d10f355c1629d80d70221118e02c8bb881a304dc0df807f01a2118c0365703909a212c3d79264ae030164b7c54f38ed24e9c4d8858f29e55bfe4ad8964adfb1fa499d8768adf75bec67a83bd1a115bee1da83c31a655be65dc83b517515bde08a84ef02155bd609b91f4ade70cdc5dc5091a39e0b9c84856f1868e072ab52c6370c7e1f64b474ed78c5e18dc3624333822a042c185c0d70aa1016625787db0616016476b8743075a4be444f859d0b6a172430d96a309fe5a941ea944310461e7442688650dda1c4cb72964d0d9a1da44d889890fd21f9c19987bf26822e42b52c4af075a227c97c85c92d4616d43a187db2dde593436696a5288e0c9ca4596b7174e4d045d056ef85e6511ab72c2f30845130614b84c0adbf01c476956dd8d2a5adab6dc487090a084ca04c04d2811520e44f9482a6831a549a05317a62e1122b6cc449088e4b7402386610425520e0af85f129053b5e25787db2dba0eb497c889f288e107c2ce85b50b920c9c179948b07625a8c76b8be52db62f2276bc4af2d46186ca3e8ed710462134b6bc77510c93b5e04a86012dbe5b94b6b8ed717422f14b6c8bc29daf1a6c03896b71dae5b9e2198ba6adaf2ac4b6b8ab4adcb2b0ca678bcd00e23b5ab6fc60116da2d8c5b58b752db315742fc96d8adbb12bc3ed9319250a2f945e483ad113e511cb5182f32db72dc43669234adb3050c40e84a1275658fab6bc69b2d6d5a8e7448446a88f0eb444f842280b30c2c1f7816500b22514a23832705e62dbca45869717525a8cb5bc7bd103a0f0c9a656a397de5a8ca9c553191f254c2b51c7db2d130f44a96556f809213caa3fc6f30ee1511e1d6841b079a0c2c1d68423111a2fbc3de841b07622f8c5d4881d2c7e27544c496732b923a127c2c4910d993a9e0248b8c990b1974109430baa0a0c2a45ac6f323cd224e8eb914f0c7b093c7c24357823a0b0a185d57906163a9c3ce83ad11250c2e753879d0c7a510cb6c8ea70f3a0eb40b1812b06ae0cf4378830b082e0c1476f430b8c7a288c1f7816500b20eb40b1812b06ae0cf4b1188b514965a4ca2d81370e1a0714185832494971f5c3e892648617071409586f102521d0c3ed82c3061618d4363815f0bca47d4b5148b582c65adc5c2463daaf218f2449d6f110a118f61ab863d14460eb4a7a9623258a1f6ca78834a8c7b0eb4a7a83571d4e1e74a2183ef02ca0164257833d0c7a5bcc42892b9082e5b7c44996da8c7b0cf41d694f5064e510c37686f10c7a597c3868263082e0644b1192c5038a033c145811102161c4c27f80810896321473a87690b6a26c44c487ef0f7a2fba31ec3ad02c604a419e94f50de21d0c3ed91cb0586292c31e92c500320f440e280cf0516) (ReplayFast.packedGroup 6 0x5512b4ed2f70b3a5a72aeec6c111510bf6abc82fc891b0764ad142fd82fe5cbc3ed80592df22ea45e896f307261504b9b8b6f069e5ce4b9d8beb25fa1c14a7185ef09a6057cb1a92b7091a577442182fcae770a6434b87e8ae731e743d38e9917c55cde04594e2a58f516c96357358d2e0a643b75675827a59d2b99c0492da95cc61d79692a88b1ebca22572f82fe2f1ab96c88910464ca2b95c0d70e66269ab91c4530a0211cab90c06503955c7633386651ce95c6602c8d1aae2327544c487e6adff1b8c1bb56f58bde057ab56c6ed2c1a090c12790f0ad4317bc93b8445099959b6040810aa57b019c95e566b8a062ed2035c06b2d59594e08881150196016c01554138b82504ab22c0cb0215505ea0b84ccac4f151445654f38a8e134a4e0c547138153462a38110a913128c29784cea52301645e749c182b6539c08a444388664a44a0c404f88862704a83804ea8331404a0c54459af25c4aa19c17f17a12fee21f85c500d6020424a47e997f61fa269fc43f29a1322610481149903320469f869b1911320634b869519014fae2968616a75351bcb7a945aa74f16fca444bc3a74e144c2928bc2a74f2ad42858ab889d713ac2d953418a9a1e32943c517250d4cf62e093378d2a0992991c3392e5533461e28cd0a61f24ec4ea5291adfe15b2943c5f908661a54498527389425c8a2b6c5bb0bf215b291fc7d7270148c63ea882319b30f9c43349c586a20e4c15682bf2336210c8d249bf8cce111a498c5c1137d1f461d787d08a0f1dc4498841085df0bbc118841088c7244c28343dd8746058a1d2d54502cf231cb2e407d87ba0e9202cc05908c6059c03e493b931259ca283c9bd2ce5059e0bd81668393226c29b93ce82cf059c5df888b0392130630c8bb08393141c5db85f90b76059c5df888b08660724b87893b176907265db843308ce17e441184af0fb62eec34a84c116f60ebc425884d2d4619940e493408a0f059c9d48bbe839323e436241678f7a059c5da84a10186141c0e48bb70bf227145d8933317761c5cb3584df078a0f0c4ab8b8f173e253c9399710938b17e42dd843312775c84a1989568393059c5da850701861ef450b8603095e1f6c2b0893b17624ccca379323177659ac1e283c3171e2e7c0a583a7105207242f9493b8b86059c07184af08ce27122c5c49f12d9059e0b396591761059e0b38bbb0b821a5413282b7aaf22e7a132c7bd02860f0c40e96b72c7e274c4ea891d13121f9c16f82cd06cd059e2579333113614dc5d893cf0a322edc21992312d460ebc15b8fac80fb118c9d3933d00fa2ae40b3888b04ca2afc28293a91576162c30c8ab48b1712bc23386950866155491f89cb2461099644588230fb64ccc55a85c10a02114c19b93a915764a442fc8433263a15b43dd896110ca2554b8e4167a67a01f455c8ac3077a059c55a9333157e099419b85050e2e1ef442f89d712b64a6c2c289d513121f6c94887ea871326344644265a67a01f455c8ac302ce2ad49998abf0a0a1c5c1de87bd10be275c4ad929b0b0a11444ed893313aa2624b3580bf066e1fbc3f586970f3a2aac963962929520cdca379333157e0ef44f289e10286594cb2e8aaf155a22b40dc83af2d26121ca2d813700d9059e1de87bd1572059c55f871727f627420b3cab90a021704250889b02ce2aec2ae85f90866099455888291da21e742b683a7109a25943768951097509963008143261d059e44d951680fb12bc942938900fa208c44592f72a2e186c2ce85b509fe2194389816717862f141c4833704ca2e821c4d3892cd20e22132c2652536163c4a9967312762e42132c9591db6500c4a98b9082cf059c19b869504ca128422994f309b61bb44ac884913124cda132ccd917b1059e5ee8be50942114c2fc843309b625344ab86ed0d4e4fac424407d80fa4a1430084af250e2f345e187bd077a128428287172cda217c0b389d313aa275c4ed891d1312256c4d98933253616142c58265178a17e49878ba12cd22df4936c2952d1509963de92850b860cdc3f5879d2c523ac4095844b0cce09945d083a724d9099640e83932cba0da45be8215075e0992943c07d250e55e419b86950b825114b965287aaf20cdc03e85170d2a170494394458f7a5adc979971917494a1e2e186950b822ebc5f08a2f14620ed41c984532c8a4a1c497812b2cba10445c58299075e51145ba407da7124a145e48bdd17e61704250850108a60ef403e9389250a2f242e089612c4e2f942fc96a0ac4f250c4de87bd27124a145e484530a02170425783370fd61fbc3ce868f0d3658a45b8843125ba11cc0379717077a050cb298b99291b06e4107533da67a4d8c55f948d295355e4558548da91a2b0ca47c88b10464bdc2ce873f10c952363de954513aa2624b2c8ab5066e4bca9b1c89b28f94cf69b183372736048cb3494a9295e222c94297092956523c34a8517291a2fa45c187bd0de60a5499e548fa736048ca57888b250a5c245e28bcd0f7a523a9b1d4a9295e222cb8492852c4e2e845d38baf0d2a4d8ab13c337028652a429c86170b3652bc44592852e121804b1394af11164a14b8494ab0d2a5adcb96ccd917d1589e5e28bcd0aba17e4987849f2c4d52a69c494a92e2f55e45d554a9a7124a145e4970917ca10cc2fc94af11162fcca55954513a650ce35387a70ad9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4411800d25222decabc8bb92dba02bc065d737176102be2df957900da2e7c41186950a4202bc5db85f50f4e4e642ee8931024625ec4c0843102b6244c4d985ef280613445c786ed284902be34a957900da2e7c5098a1710461d0c3038601015e14bc5da845301962e3c09887bf261617641969430819753c42b088230c0e1f54b8983e703721cec43380d10256516c93b968d019649fa057ca13142e02ba068c15b02c649dc42184450b0102bea789348801b01b4006860b00b22eca006c82300da1804ba085bf142a28445d985f70a3654444bd897d12fe26044898955129e1a9c4c489b301a22ec40459295176e4e643d38123024a049c2b6942d273649ac2188437171e2e7c5bd81430de650943478691092e14d45da84a1124e12fc410881f015e5cec22b800ca52b022c5098a170c0e1714a379579173e500c5c787d52cea0f9c94a964524ee4ea49fc40d180da5d045d9851b0b7e54444c089b312f625544898a13142e208c34a895d176e55e45cf9403171e4e845da947f16f658d49358149028e04ac068547f8a361bcca12d7250ed14e86b929418a3ab06e41054c738f7601b48ea8c732de62eea9b8c91d06d14d262b096a102b65cfc2f9530f8a12348a639c06d138e5d045d98c73253f531c5d84c739426285c2df8889104614544ae9511176e25ec94f891312aa4d245cf8bb5280650645c787132e150abe33382ae938f4c1468d499b9112208c9a4438d82960e323ddc99b00da0ce43ed834f0e861eec305928500b24c3c4458bb3249e55e42da89c718fe31b499b8c72938f1a5c4e3530f8fb61b34a508c8123c91eee03687bb2af24c3c34b8b64a61f2ee42df89c7977e09945cf47bb80da208c3dd92912af22ee45bd83390fb60d3c3a185bf16ca5b74ba386972e924c3c5db87a70bea50949d089c70862260c74785dd0a1e2ed2987d30f0d9a15049b8530fa3924234421930e8f77208c303806d06721f6c1a787432e8216fc50b8a1316ca2ecc34b85f70a3618444bf8981131226cc99193470fde51fc3ce87a7171e1eec5bd8bb724d60ebcb49812b2752213c36686f123920ba4846547f852251faa0bc60b27125c629bfccd12b66336a4cdc06d06721f6c1a7899b26fe505c9c48bbaa6ff01b419c8b65177e2eecab296e717660adc2fb87bd00da284c50b85bf04ca0f0c40e868f0d3658fc4e78bb113aa140c4c48bb52ce62edca7a85c5258a02049bf55658f7a16fc03683a7173e09941e1881d0d3658fc4ea89d91312260cb3987eb176e1e74ab297052cd65442a0bc06d1a5e31e4ba085470e0a4bf4b9c957909a64ac45bd87fb032e3c84847824320b10ce619c8b6488c74a14231499b80da208c8ea94171336578c44495792e85266e4cd87db069a208cba29749a3a20ebc5bd968321265d1e0cb8b649337266c5b2574591122eeaa0bc06d282d5d0e1c8806d2c3e5b745bd574180b23462b6ec397173d578e9828d1b2af233dc1cb8b7b25234a442a09738a82f4cbc5dd530fa5721fec0958580a3ab01b4305938911165284b8c4e0b84ea098a4e0c8f92d6649a442442fd88662f8a036c9c123aa0bf419b806c88c715140af85ef282d01b60bf806d2af2016423186950b82578cb6e8e0b0a8a22b4b9c930f2d6e2fa45c5839328671e9c14a87e8a61f2e9cba28b790f4e0e643f44e0b975209945f7446397e62f4c5f587bd0a8a55e44568bab261e2f92036c17f00b25d0c03695792e8101b6411860708ce118c948952702fe01b47055291ac6a49ac1d7870f0bde213c5c9c4d106cb012c1b2406d8726288c51283b502861a542e082952cba1fa4495892f0f3a1e9c46c891313122f8ca0187ef0ac22e5c2c9816d017e01b40958b930be653c493b4b939446289425394f128b501b60ad85811d6205240a394e7088a166c2cf802b037e01b2231c17f00b250cc44595172522118c4a98b92adbb17045eb8ba32dba2f4a4e1c9c300e55d165d5829516f15d0e5f5952717a55d065d48ba32a4f222ca5049c1a3aa4e2417e846702fe2894511957900b250cc2a3870525fa2704b9c811509a64ac4253804b1c1601fc1b2945b17c611343d3866f2a4d5cfe253945aadf324a447b4c71876a31c29b9c33726e559862199660adcf5bd497e534d8f7a4d329cfc0492571475617e85c108ce4754b739389273e2dc45ba964d2af22d8c19b96b6a73f0bf4b7391d52af20cec34d93890c161704af180592df21ef4b5b87ef17562e8c4de924f0a8a296c2cd885f0e261c5c9cf8ba4adf30cec34d938917e62ebc5eb8299249e15142e1973917d22e2c1ca87a70fd15b9e8ea82fd0b8205fc5f78b6f2af21a6c19d96b71751475617e91d52712222c23387db0d9a5cfcb73833723c95b9e3ed834ea3ab208c17e87db069e0cdc0bf80592af250cc8ea85470e0a2224b9c91eb2d063e2c84982551c155b8eb738ba2a3ab119c3ed86cd066e0d3cb9f817f16de5be45d48beb0726475414c84111256244c1f396e2ae7f1a5434d8b70adc326f42e996e0ae7b1cfc2a844638f7e118ca01573b8216045405f84ff09b94c3e9879544a76f16ec3d393b6ae7358d4387941c983b0ef460e56f391121cc438285470f110bf617e92852de655e45d056f385fa4a1419b860b2de62f0602c8bc0ade74a1492794a10b6a170c4458bc5179a4dce3d387bd26e6) (ReplayFast.packedGroup 6 0x1912b9bc1450c064bdc44585970b3a167cb9b92708f03208c3e487810e562122bb2c3e71aed5d8e140878a89bf137c4bd57618276496a0b3c3b710f20ca40b3934aaebf212c40788110cfa4d62b70c5bf0f7a21dc34a88e92dc21f9a463c8c726955d7638783af1cf95d6e98092e4aeb319744075757827605cabaac2a112122634ad45753879a08b2435c7c910d51136330844cab631b54ad84d6d896611ac21c4d61845e1c42294c74909b214a2189c59f062601a2699cd231aba21ec6b0456f8ade35b4b8d887d10e234ca034c2b1039601a42d957518ea61d9c3ae9240ab0b19e40e79584acc31574b30574f9102521aba6c25d2bb5552600c8011011954bea97954904ae090478d574b8e9656faba4d15f212e073c86c57478e9256fa247c80b091e1b32aebc0352bae01daba2c8f71202512e0d9800704394f0639793012895020608a811102be058c043808101412fee2a0946f0d1610fc9e0812917f6516aba1c3a91965525e1eb9496ae83172497c573fa49e589e2cf84cd81a649c2231c54508c6057c0b185ef00961332231d62708c505ae52d89550e2e137c0b5930a8cd726fc2248447009619aca0d538792ae1a9c9c3573988260d22b9bc82309e22192b23c30505792c5658a8ad102fe2caa866c1d303ca4332a02cd71280a156aafcd647169a57e45dc501fae6e407c7fc82d12109407e17382cf203d5cde850903105aa46b2b96cecb08da4802b92c45d093135c62e685cb0ab535ae25484fc8adf15bc6b58879110635ba6b5cd6b10f635c2b8dcd6d1a6e21cc6974d6d90ea21fc4408d6c8adf15bc69843878a0a0e1a1cec3cd07395c662fb9486aac71284ab155d7abae0102a43c5bf290d55fe326846d00f655fc21c4023804a008c00c9566addb1bc413492b891d316fc34a92eb11d21f9ab75c04503515b763ca82bea70f4e1c99356d7828604c41df816cad83014c01780e500ed513e32689850872473e49c88f0a13b382c02486f104ea09a2128c251213946ae278944ea3475b04116404f8b8a013a841d1cf210646ac16d91a2a39f5b5c84f82c9239d5b5e16396eaac231824b0844df92aa296c26f56a184b60dc4af482c300425a42b46c1e72b1d59d604d80b6aab7015c0d953fb80be07e40494253a0d242340ed904882eb05140ba425184a6094412282471f2909461298f6d04a2556a129c25304aa09247b1509da13a4fec78e82572ab54fee12693faa13b41cc795824b213959c6411888b109559ae1f7833724b10c063e28300aca320a41d3884cac9f0514b1a5645abea1e121cec39d083559063e2887b139d58fe4118848a99f533c5eb563d87de21d400653d58faa21b226fc4e109be163c9ea563b81aa5942271c85f25fe138ab1bc82f10c902b621388f111ea24e448788c1087202b403b55e9802600441b8825b045a578e31c82c2ab6700bc32484b9205311b421c502184ba2e327f7d02120520ba47f74d258e26110a1edc3db2a713406395972c99e333c41e183b51a4933c667883bd1a0155ee0318cd2aa5b54b41a44c1d810657a2609cc1d18254c9e2dc964e8f531ea4993540d8a26503235ac8950d69557643b955c8baf14342eb5567a9ea4b12a7cc13529f152562dd9494a79716e49e5556590ee58da969d2d31029549e357880ca98f163c430529d8b8e22643d9929ca7af166c9eb5461867e5182a3fcb1d11062cfaa2cd45910f6220c5a05459963e21dc58d5453aace011c226866b102550c63c1877d09a550a62b3812ca84b0d04409541784d21bc413153fb849e3c8a9fcc7cb10294fd6014801702594e8633188aaa6e306f410853498d5e20529a3c9671d4e213a991c36d06454c3e77c80f91fa54c2e42f858f2c8122ce44787c91166203435f83449a6b021417a456f9a7221dc69a445788ae15bc68944578a42115a973c5c71d6149fe2db927e9c1b38342f94a118b7e284294fc32d171d4a562cf83248f53158c3d45291847e440a93fc79d28b11a461d786909d0b1a543b44d3f89a2134c251855899cf419485b82431e611e063c096d698e718bc31f87b89727035c2978a15894613e2508c5f527e9124e3608492863f181418f49c7894659c24aec0950d9a263a4a7c939132924c6251852b285120861f19306903f0f44a29469189461c3c4268851099e14ac34847bb8bda133c29f86918be217b45c981608bb3191441992e68adf1484987456d8d2a58f225fd37113a5115e2878d0e888b17bc0ad44378f4e4a1a1c3c71727f64a6a15bc38702d906fe2df85f50f4e339c99141279d721c9a092c81d2699034634b9346819710c4091856e815f58ec433400d8f7601b400680af01a255e45df8b9f01964a149278bb10b6a4cda065c06d01a22efcabc8b9f07862074b1f89d913062ee42df8125176e17d497580ca824b55e40368b9f04ca1a3c34a8d3f176103460368bbf17661ef402c85f70a3616fcb5382b6815f00343dd806d015e55e45df8bbb173e4e242a392fd078620745dc81150222127c251963f011602fc5da89d71762256cabd40af801a1eec03680af138e5d045df8bb3253e17dc3de806d1426285c2df87db12ba14545db951112fe2624b538b9f10520e9cb3494f51d0a4b1496f807f01a20d245c78213065a5c6a068c07f2dda06fc193971b041d02be0369416801b1eec639800d2a4e)) (q (ReplayFast.packedGroup 6 0x32e23c8c7a70f7e0cb4a4a46ef94b6255438b851326151a4eaa289d513120cdcbba4591ae1a274a060c0c116f911564ea89892ee90c061f594b0818331a49bd93210b922dec942965917022ab414e861709fe28045028b7f0c1606644d092f717122e2c02c87bd0e2e2d1c9e289d513ae262476d895b136652dc94d876f2caa5cd405f80c10b22161422a86930dde49c40ba813b07622ddc19896b906021e4417f53c58332216442f881d077655e464d9311180d4dee9998b8698d35d045be455f8c1606645bf88a500b22e220ccd37b18d2157c0cc8b8b10ea511c5bd53b1ae464e4e037973aa6f74dec5c4526981865e122ebc5d72dad34d6a8382f498d33404411855f26f606644379393268a4a1497d859d2d3a528497289530e7609f4b358d3510925acc9ff8c690cd2083269ac19924d231a41088d35041931a60cc8c69081e454a9c9c55f27ee536a9c5c18f031a08329bdd38b0abd05a62dc84330a02114c0b45335a8aa2bdc28a8af4a61b12442ad5151a61a454486981cf21154c36986906f03ae4132986c1d103c6431286ac78d28821e2a210c3d10841303e74f8e8b039e39fa2afcb8521aa2dec607855ea1ab0eb40cc886f0845430604d944aa05357ec5a34c0f9a022e144418b870e622e14a08888126a2303a6e2c9590fbe5c9a680d5ff16f533663ea8cd8934f00d481448b3a1aa079c860472b8bd6057a38dc2bd255a507a306c7c9166d06663958199116635dc1f383d90689177e021812c8893012c224419990de066495088b2833306645bd8b850abf21ec5c543c58b8e55a43d9857d264a2034330937702564dea158d42f10910666459833f16ee3b845c285fb11660cfc1f7872b16be0c9c4378d01140a28045c58cab168e2ab443b87c5078a2e1c30683ad2af23314b738b7916fe2074156814305fe245448c8edb123a237c4ea836b2dae218410a86d725b202fc389828711fa4b541588905134e0a945c084a10e36177c2af8dc503324aaa680c17d168d331eab487b31d124f12655cb7702622d1a459c8b30e560d2a52fc4331da522ce52f83d5116632ac52f83d517121cac5af886f17162df45c288710d36545c5c38b8325f65da43d38aad16fe4cd42fc93ca998b546c0ac8850995721bc30c8b8514be0f544594a5f869e1cae52f872b19560cf41a08cc527262e2a662d7c516f532ae655938b0e5532de3e2813107720e4c40e8caf855a4c32395c72b14be21bc41188670faa35dc655ccab06911cae6558b7b198e0d043954cab94be21bc9d848b3af8e2e22395ca0714062dec4378b85110621ec5c38b8b1a02208ca0887c90e562dfc389872f11664ddc2fb8b810b8e2df46058b8308a610cc4a686ed1091302e6058509196d302e65785031955297e52f89a114be0d0c5c28b7b110621ec5c594110e622e1a52fc86f2f7e2e24be48b7b198e21fc44083e707d60f8c6628a6114be327c6058ca50e622cdc1c994c526ce546405f8785042a07fc14357c987b22e14be3c8731715303e0bf8c0e998f331c66788811991331e43a887b198d5efe43797c116f65efcbe2c87517115f0e1f28348af83545c17957bf87de0d241f38b8aaf7b014c236807729761a92bddc36d057d5ee62f9882324f95ede0d18984ab3f1d2433c84d9018a1c7c49488d680eb014c01a865308d635b40788074807f078433b846d006a194ca2789850de6567a01ec03f007906d602a867703c206d2bdac05d01195ece30186071151132e33b84caaf630d5cbd7d29902b55eb60239434af5716b4406543b896a2c824a7c94f0d490dd61ba879905854f6e2e693daa78f17343e68341287512ae25593c6af5321fc00657a78b8a0252bcbd45b0af94c9ebcb9326a96722741d594b2a7cf06142f893e6af4b21fc02c57a3a74a16cab9dc45309425ceabc2c1310f8a0f14bc257a188a6143427044df89be1772a4dc81d29355e7e2df87bd0bb617444e7579d8c124c44b52579b87720efc67b57998ac215f43d995691092012c2639434af2f25844aa9418af2b203440886b906895006a009410834315f4ab4804b0f66171c2b08811101a0d1433086b127ca4d640d046e78dce12b2bc9c5cd09355e46b7a84d0af1f2bac577887110ee2dcc4d08ae8ab3b21c44398c8ea0531934814544b81ee02ca94bc6790dae512a4cfc1a325aa4a5c312899e899706ccace869e887f10fc265417987d6037c43685ed0be213f42d78178a5d34ac437192e904591fc628987f0af1b0b248de578b8d2a1fa2bc4c56505855e1e51c805914e15e162eb816caf073db407b8ea8af0303841434075927e230c03a52c3a58602eabbfc0ed01ce395abbec46d2b2928de0a28a39146e49da6a0c699164d32066408b731aae1a646a0577b84864152bbcc18f03220a1abbbce6b01ee3bca372c6e509ce12b2bbac7bd2ce55d7e44d9476ae23171cbaf55318f7a5c44b5a520daa621f943f0920caa6348643f1920ea12319ec36e96009fdf208ca9849ad9fde26b4848577385d241eabb8c2d321055dbebb782cd05c641f2bb7d08705ae466abb6c5c10d2a21c413253cb8a3210cc9e553b388a6143406193b2aed707fcae251db8caa0954ac750a78b1e2162474c8770f7a23a281ad1db23f20b6c16e90a72ade40d2bb4c8a728ed5d9e44c8422a69f0ab49a7934a8f031e049ce53b9a772) (q (ReplayFast.packedGroup 6 0x2a1c55388790c4e275c4ad89d106062a421efc4dd084a3b5c50f887f2c22051431d862f2c9e0c0c38880c107be2f5c54486f30d2a59ec92343df852a21fcaa2871713ae26cc1ef8a7f0a0a5a2a1efc50b07bd13760a28425143e17f42158a85153e2a8c22985c110ea55143de89d513ae27644c4895b06062a3c250850109ba02fc9889271173204bcb5c89410f3a1574b148a9292d301b45148425145a18ec0368637024a1d042128ed7142e287c43f8a191476291c28586952a8a1c5cb4d89d513ae48f451e894712b626cc2a2896913cd286650b863b00da18dc0928741084a3b5c50c97a90d2a287c012801f01c228c47f289e4824b285c0368125084a18bc411888b268a545ca50859d25ca2a0c9ff8c732cbd2a0e63988488a1b42dc7dc823b22690496b09801f084a287c01280e11dae222c4f28a2d13fa28a4061887f1d223fa2036ca1700da28649c481250a1a27940bd89fc8a1b22446854125913651dc2128a1f08a6182c4f28a1d145a28c428684a110ea551402c89d713fa256c9a284dd0b3e04924f7c87500b111ce9c9847280db285c2128a1f243e4c2c5438a830b7e01b451d9613151255144ec8983085229fca34818113dd01b60be806d13dd4c2e512930b143e487c50b8425145a16f4214843592f6296caa28435267f584c518530b944a285c93f960f030227c2979c17f0302279a963d12122d608dc909527fa8d2287290fca17084a49fc90f888110ea584c54d527f942e109493f8a171102289293fca9902fe291290fca992c2629f27a5c08d092939be0a283028af715ec4b3962892d3144c2e0869508a625a2249c42b085a17242a484929a174d142ce8e6e911f223ca354ccf885610bca494425884a58cc50b4421867e1082666d6192a5d1c8e391906d20ba08d47924ccba106332cbb9976e9997420c16f976e994710bc2b18a8182ae17ca4efc17d147123862159569147d23762f8884886070c0c0af47c3aa3e4432270c8e113b623744ad87170786531c270471982f627ca212c42513422892313c3b7198d1096212843582fe27f2212d6131996287c21584252ad2277c5188a21103a0edc2db85f515021774b2089cf12f6282c3e187c114b6328c663885d0b9a28a438c8a19112a0f9490f8433086a28743138705133a1bd49154a81943e143c5408a289997584c43d8a30998f207438b885c9983052c1f64cab840e5baa651c7cd0c1204ecb474087810e0452391c723048e08ec87a47239eca08c47a747218e4218943914ca1876a342a634cc9710fa324a608c7cd0faa22a25c2c6d32b3d00f6325846d00792bfe12d83712d21299610196d494c71b54b214a578e265aaa529c12324fd25a6a06933e91c75b5440647f19ec23c841188f4a889311240ad44ab895610acab445958d7e1e1226fc5fd09bd1626ab382f289bf114c2ae843312d216544a1895b276112ae2e38cc683433a040ec904a824b02fc93840d59716327409280d5180255e40d084a726f2034c26f8b79103a2dfc2fb851b16ee03043e296412aba16fca1c8b7d1712281c50187b309564b1a26fc10d103a2dfc2fb95631701129e0608b8483430514060815f060606845c24303ac2220fca9f41a1828a057cabc815b07de1824060819916f2280c40e830318ce1fb4253812f0b4a16c409d85f316ee20e4a3c81a117110c0e501814502b63004a2d9439170617d4181813b274a2ddc02596411d1e143c5c04303833249c4b5880bf1702060e287871709bd035606a8b87028a056c2a3870509a6012c97e84a728d2133450193a481ab2e2c3f880d5021a03045c2819902ca038c5c08b7f0bee0ab49a589d91306275c4ad89d51db60f043e28503094210a4ab085890b0a498417f830309ba060c19595a9131a238a086d57916f103563f89579028a5ac406a8a6315fe295c529810d194d298eb5880d5028a298c5328ccd021b14ec0ad810d008653e21e2c89507892bfe0cc934b13aa3b6c3e296b1025e3b849308b7a8fe34de45bb455f8a765372092c3b1296103062af8aff024a4e245c3973f1342304463480c12c764e24651889f16f632843f883bb199d3286198937529620ec46508b8a9947589c9a24ca18b8206649798695137a4d344aa8a5b103a4dec65147f18332333c6658cc12abe32ea0a8c695269904962af8aff024a227c5bd888b1136268465080c103322ab45c48b8b170e17041dd829d0d2a1fc49a68b81103a037c0a88b78824b157c57f8125193b3b845bd4125a68a16d42cf80c1134232840cc93f724c632745c48b8717162de434a83bb024932861988b88993b4fdc63480c128ee545c5c4819916fe4c745c14c698f8a1efc6674c1191165284b9b4aff95fe2dda500c73f2821175e3d9884a8abf157c4d08aff0c1606642eb8c051942003444f94a100b232722ebc55f13422d1c5c49389134203043058199001a227ca5795170c36528427f8a010f7e170434a8b81170659845bf455f95fe536c5bd8aad113e4d142da861b134203045c48b4716ee32ac3df855f0a5a55e45c08b790186175a4e0c82313812bfe634895326224f149858b7b12a60664608806d02f62bfa9e2c9a1199d4dee229850b0e2e540caba4c69a6f631a40b294db134258f45c4537b96f64c2e44f83ad14d528060cc8a0098d34c445a34a0583a2454a500cccb00b2) (ReplayFast.packedGroup 6 0x270cad441878f06576c087826f0efa1ddc0269431030e002c7728ed51d8e39c407a84b506de136459492b109f1061e0c3890f839a4b5a0c3c04d005a3bc47f19039240a48bc92090e90136015cad495e9084e061c47891b5022e243a778c0f9062e48dc8728fe1091a015404d84d9138723d446a80c4862f11ac25a8ae50d822c8204fc7770efa1e0c120822f050e418434086632bb607ec08792b7034e50c4007802d0092072c18683172422027c127823521ee44ac74d8fcd096a03d40f78ae4813f473c0f78f59013e08dc7788f5300ea3d4204fcfa91eae3e8477d8f7d01ea062404f842700a6045c4e14f59a0c248547894241845e09d413d824120c2198caed913122ca473c7ac921511563c4a7cac2331f294856117823711563c128e7ce55046e398a7acc1d91eb1459679982371e7d3d660189061045e459411b8f531eb2123447889391ada49e47a8516580aa00c4830822f1f523ed4083848d11ea230403b846b24f23e82898c22f04824184aed824f046a44ac74d90bf22620404017905580aa12340ec83c791ea23040394241845e09047b691932306432463490732bb63aa402a927925ae43dc0e6846b2b460f1c5c24241845e4594634824321fe415485d90f90cc6576c4558e951ffa00c4117927925ae090487b5165845e3dbc7a38f691e6a08f478e86632bb622ac72b8f07006249e496b8f67048307346b691cf2b4508fe11f91651e8e09047b1516584ae090c879423f9eda43f411f9164a4235ab4b0682352221478eb569154a0c3478c123824f046a41828f1cf1b1e5608c47ab4f1b846e092478d5083848e093c6ec502f85c65e327f8c5610be526b62dc930886ff26b41bf91e31fe20b8c8174ccb99965dbc8414ccbaee2332a7fbc65f0f710dfe4d691e305b60b7c7fb437d86fe0df25c2c02f01f601da4afc057170914a66b6846b2582257c2944b8581362e128cfd6851ecd1fc63f8919f20d208d482c519f848e08ec878518d86820afa8c4d189231a1d5c8c951898e8e1d348c548919116186a417c46d08750c4e2d88312904320bc410478191221e02863c035289d42de01a957e837f21f40df4f0990e23c2250fc25b14c104160828a1e89572254255442990e210a20b4c5f902d142a644e9602996f0ca465b508d87de5ea2827c8732f3d35b63298d6c999f091cb464bfb999e2fea714c5671c51413611b95b095ff57a457f5047882e5f027fcc3052f753fa602293fa94cb0114532425f84be5bfa7f2c0a92e513eb69ae806c9e975de4a264f0b90e24fba784c5052d353b5e10496868adb21f42b64e91adb65b62737c3af2c3d38a62d2967c9a1717e4a2f4339866e0ce2668c3bd19a1216642c92ff2f4131a612a823b21f92a9e7fe823b1e0d2a7e1fd82a095271954925412186e6048495d4a8da11a07848244a8983b2075c6074a87a68a1562542d06f049e3c9a502ca05150a41bc0ed90a8950b07540e79180940b439c86281e7209922ce847824f1e41094e4598a0504a6075c0ef907091672a1445981e303d6431a542d049208e07c48274a05839e07545024a838c1217cc2d2817294ff3fe47f68f011fea093c0cc4a7baa2a2af45f5851f17a1298600492b90c5600441164a3d9e163c541668f0894771954ac94a31858a3252510d1891f5a093c9214a1f820603dc7b44a19839e03cc14f890925662634507d24b0c3e556a4ffc907054127ce15092a9036127c6316936e82f31cfc0bc49cf904622244344969ac1629d24acc59d25c9217e4ac89d526f520d638b887910bd161e28185f70b0e163c308940725350f361e692ee80db01b4377d579141d152632693bc89bb173424c449382fe29ea214c81d27b1109640e82b98782273a036c06d2c460ae21acc63f0c5e1ee4a2142b9857227f2181d11921f2091482f42c5ab3a31a215ccee100db10a45128a17084a01b426e82c5085225a44fe842500da186416282b90c7618dc3a085c90c2e13fc4379321142e124c26e842912d2287c2fe842b26225844bce812514160d6c50e948514522064097962906620eccaa287170dde128414e8a2113a6275449589af0ede249c76d830306b20bfa15cc2b900d9124e2128a1700da1374162842912d2287c249962513c9124e2a4887f148227cc41a85052c262a6caa2871713ae26cc936849292d305ec2a497a5106a589499089f0906b27cc6678a8c8a9327dcb128a9689270514b12963514c110a650b862709ba16fc50b8881058a01b450f800d199e124c2a484290a1e2a3a2a4c5bf1102544450e449392f6296caa2835a858b137450b8a1f058a124c2a4931125e5189e0c089e48a9316fc440817f24fe27f4214936d12f659bc5184493892601b2162c06d058a124e512928509250b1626e806d142e109450f82c514150d6e99f89fc858b0ecc19887bf0b7e22041a880290c7e0b142fe842b0c6e007c0c089e519c6153493f81cb069a27fc25085f70a0610a48cf948721a638a44bd898703b60d6c9ad44938856005c216801f0b92124c2a48f4a89bb1094516443590f2189a092d345106a5842036c425145a285c0368125144a287c21283df0b7e10d4214817f143a39bc4fe43df8c7618fc32186370c5e580454f8881152d0c0e43f8839106e20d490892150eb61f8c208412580da285c092896909ba0f7c0a28425143e)))) (q (q (ReplayFast.packedGroup 6 0x61c6f781af053e0a8c17b83ef091237ec3ae8e01100e0d22244cdf90cf6061c2948dee816f35cc30e84151bf20e3c3bc84670066079420188eb259202dc0e8822f09de15642a880e3095e02f46c1438f9ae6187420a8df908ce00cc0f2840311ca068c0c38def1bfa12342448de301de07fc3408da9088e0e3c3a58dfa8c3b35cc01981e5080623ac46081d1030e37bc0ca82411b52360c13380f900ee01546f186f504fe37e46fe838f0cba1dfc0ff86810ea61b1c4038e00871f37e427f8d730066079420188e7120e23940d180b703a208bc0c38def0bd215846fe848d0ce2378c70081ff00ca5dac3c18807191a0c34b898c8f192e32542fa8df30542215cba740b79ae637a405b838f1bf2105430e46f59bd207441178d8304fe37f43a794d8882b07440ca841504cd18766b980331bd2079420188eb11824b240e8822f1b0603e420cc077000e02ca1c7cde9016e00cc0f2840311d6230447281a303a2061c6f781950bd617a42cb861d048236a437a8dfd091a378c0ff868100ca072c18683072e2637cc1c787490a96360c13180f908322b8457783b715bd1d266f4810309111bd60f28033080623ac46082411b5209fc6f18055020601da30ec4671bd2040c30e46718066079420188e7120e23940d181d1045e123454f8de304f637ca30ecde9016e061c6f784891bfa19ec3bc84b30a530dbcb598193100237b416b8dfe896707440ca8266891300cc0f2840311ce241c47281a303a208bc0c38def091a378c0ff8681088e37ec3a582a2888f19743bf86c8816f00cc0f2840311d6230496488e50346074411781871bde179c2b085971bee1874083807b1bf2201c244846708d637d43308447095e133c6c1877d2d6602dc3388681000e06cc6f14489830e37bc40381070066079420188e7120e23ac46081d1045e090403b8da900aa378c0ff868104fe572c6fe8dfb0e920a8a03dc10703ca11bc03d44158ac2119c2368df5099226fa201c1d1045e061c6f7924b0cb2193c6ff83a31bf10fde33d836e862f0c5c1f8c5610ace177a1e3c46d218d0e8e2b285610cbe20043dc41d19bd20e8c1e38dff108e37ec12481d0878f37a41d185650ace0b5c6f683a705850e8e1d18df903ce37c41228561030e37bc5af82f308062dea1d1cdf1048a066470081871bde15942b088070746378c0e78b5f04120bcc6b98b7b00660fc46f983c71bfa123447888e724960ba432387b91bfd0f1e3bb8863018222a21d1cdf1048a061c6f781ff16be07946b995c3060e0b3c6f6436f8aca158c32e943e862f17ac0ad424180a603bc03b41d18332210c70041878aca0b6c17082e3059237c46d78dff1bda027c1ab8df3108e37ec6c1825507460e7c1fb8b7a813f15942b3960680eb165c48d40318f061df43bb822f048200c403a8f6d2326460c7ea809b01d6136404f9179030e0744128907318d20dbc12bd2b1099d0746aed92b71d5207340fd8053138643220c3c09b045e55647548053018a234c4c6818720e64adc36092dc830f31a413790c903a656a204fc7770efa1e0c120803100ea3f548c1919309b23db4075822f086212d4a18809f2bb609448398c6906de4ac427c81111651027e7b69183096a3f548c984d901d6043c7548b2908d61224590407580621ddc3be8783048208bc03a91851fa63da412b824304aa458487c906f06de09bcaed8005218a00bc02a80e5143e07341e395a880eb00c43bb877d0f06090411780751de6095c12182551f9e3f1c7df836f2562576c0878e6b01f6061c7e89431062e073450f407580621ddc3be87830e8608bc03a8f6f04ae090c12a916721fe41d41b792b12bb63aac04f917b030f4adc3608ae6813f03ac04d84b70ca611acaca4075845e01d404f8f3504de3d1c11e8f1d0cc6576c0fd92b7034e395c7b3802d01e214a204fc4d9096e027c075809b096e13640628001030e06dc4d441878da61c7c30f8186836f264405a4187896e1bd44d192c90169027e36988d111ae262c494871f0c3e1bd203ac4d90da6015c33c8ec70e3e26ac4c692c1036e0bdc03a80eb12bd01d60e6822f00ea198caed92b7034e395c7b3802d1ad901d60e682511e3a10540e888cb1ec100c63bb877d0f0609043a1822f013e09bc0c388d5049a09240188251150a3bb47968f19082a0dbc07a86d309b24ac476384f91ce100c63c187770cc6576c03a8ef9000a3eac79e81d900aa123407788ab11ea3c3c460803100e501d6aed86630f061df43bb80751dea3bbc7278efd11560dbc0ec8055091a041c77592b111e223d40188939118235b403b8ef708ce2b9a03ac7832bb6043c3be877701ea243c7a08f971cca0dbc0ec92b109661b0403a8fa315cf133c96e44b38eee4adca188fa309662b92487c0f50da6243c5734529896614a2573c4d90f06576c08787770e863b1c79d841506de4ac427c8b1715ce1afc1028b35066e3ce2763c6792b525be438f48d5845e3ea47da8f3f1df603d426c80571d8e576c73181d9091a23d446088d5018a000c0394ec78cf2015c11782511e560dbc0e795a911ea23dc46a8929018a1c7c04c86d10459061e04f826f0eee1df43c18241045e091c127824b030e09448288fc3215642cc20a836f00ae026c07584d92562031427c88d3131a56a4738c28d02222c5a0c3c6631156198c0c392de9387) (q (ReplayFast.packedGroup 6 0x402a7cad6cf1eaf3d5c16e82cb22753d5e80682c7201108fe11f8fa91eae08d47ca4f579f5244741258f569f53093412782371e993e8e7a98b8c9eb7227473e4f598c6a1f5cb4f4f53808a042a6fec847107e37f27a7c53b09ed37f63cd9352991737f46454f47808a2e327a0d13920f609248d0449d81b6127279ec7a7174d322e64590689b5336a48b848119db220424dcd06113713ce62df86109e5b13442a84f1d808a576c17a880e9a6b49e469a4f1981ae1d02787c2352012405c166900a9dfb093c8774efb9df6400488982d922093bee77d90050596442a77dc2e5059a3ffa77cc2cd1ddd3bde8018ef19ffa093c7824eefa2023d6c12791329ddb08dc7db4eeb9dd608d412190129dd73c1c11b8f129dcb22ac31683569dab2e347554ec79b8257a496f4eaba422478a69acd351ce939c68d791d7059a48a2732c4ef105938be11882471eb9389683c910304763dca4dcc9b91c0b381412a977a9c0b3c7411e8f469bfb585c6fe4e019e5e08d48314dfda0b208dc8474df99bf237f46c04dff84923df41648f869bfb37f41248e25059238ba6fece070592380a6fccdd31bf237ee6ed824f1b9137e616482551c4937de412935f2cfd37d66fa8df720160b5489c4df785c20b248044df5a0d255cc7f64c7798ee3d926f9cf3120f208d48324df1849e38126f7c6a911e522ce45990689bdb093c8474de9846a3faa6f1c2ed201608c48004dc18c5618b49af822c9b07360c8a74daf8f561ec435f96449b53488c11b91229b0745d4166913c9ae754a488a8d6d846a3e2a6b1c1fb25ad32ee02292b8991b0afc15e8639004208b2645d61521e1321e2508d0a9907041c077930e98ef3e741248f2498d345dc12482471f7125664ac9344972b149c3b84b6980b22dca59ac2c516e52ca6a8b812c95cf16fca164adfa386425456f82e305c247dc45b902c95bf470c84a82c9234d2a7e3e4886695172a2c64a8c9110ee54e464c4a8baa720b12542cb6908662db215bc4f509ee1c4c05f82b710c103260648a65828a4da250fc823110e21324e1c52d0c3526e6830907321fa08ec7b649ab85920b3485c49a986ee3f9a4c5c98b135241741218f249353095411e8f4e93173e74851823b2249261e2d191aa928b25144c39149059241da4c3c2e3059a419a4afcf5f059a3dc24a2d15920d20b5c89c492182760f94a0a491b8e8a56fa487c653007610e20dbc1b71179240631495d491af078446548d59a9210cc6b148d38f561e6a468c70f035d232e017964890af171c2d9482d80da53843a042618cd20984455445988b225142db8bec905709c408547e3905620b46bc94ea86bb47e41ae91ac8e4f20ac416872729d50d761ae91208f6b070419146618b8e19843da880c8e935c743c286618cc2197c73a46f583e63b2a265c26319c2066202bc05709951b1e34284648ce301240d446578cd253ba30ec921130d150675081e122c514fe2b397888a532a2c03644b3855a466a244c0f90179113624393ba834b06941514415a59203f405e43a38e961b4c25c86f8871306442b285630dc64ce21b7c1db18ed0c5e0ed838918ed06c633c81b085831b5cad6874f0ce62404494871c833f1b5c10e88ff259226e203dc07b1b820dbc655807b1b820dbc022872b1bd2179c2b285610ace37e41d18df51b0610546ff819f07e2080c6d786f10ad637ec26884b9190e076c16c8de31bda0c1c160419f862e01ec6e0872b06de10546ff8df91bde1f8c6f481f10b2e168c4098d83074637d42f386691bf6134412784b91916067c65d431780f63704395836f082a37fc6f7804509e607e418b82cd1bd910562b285610b46165c3368a650f72210c40a43a38ac201ec6e092db06de121ca04872b0bce133c1309278871f12e485b436f80f63704395836f1bde35cc6f4838f0cc60e8c10282af1bfe4b5c3fd956f005a360c11782611bea36bc07c8dfb0972195c201c93f119a02f21c7c07b1b821cac6b98de91bf207cc6c180f9071e08bc1308dfb0c921d6c2018df508da56cc25c881713462664ac086a0880701ec6e085e70ac2502496d84cf0a7e150455f438f9bf201ec6e0872b1ae616842cb92791bea12642368403108e3a9c6ff838f1b5d100e6fa8d831bd2179c6fd84d1049e57421c7cd7300f637041b78def24f237d42368de903e615842b5803d190624dc0fb81a3130a378a1b7cd8306de37e46b9807b1b821cac2cb8de90ac2168407c838f28124b6c93c849b04c214fc2a08dfb0eb62afa1c7cde91ae603e41b78df900f6370439582671b5e07bc6fa90b7097237ec17288471bfd0dbe6b9807b1b82099c6d78de903de0dbc0fd8d830e5601ec6e085e725ae1fec1308df509a237ec25c8b6886df0c9c3958317059637b218bc5650ace168c2d282c326460b02157c2050351099e2b08567172907462b09428835f011c15740b78c9e075433b86a080f70c5c6f48d730066074411781e50806239c48380b71bee041c03d8dfd030f1d54151407b9ae602dc6fb803303ca100c47588c1030e01ec6fc41879ae602dc6fb81070066079420188eb1182158433d84b306de063c00a8de300aa01dc233846b089a37d205bcd730066079420188e7120e23940d181d1032a187423384151bf20e3c33d8779016e36a402980ef030e378c0c7836f04cd061e6fc81d1045e) (ReplayFast.packedGroup 6 0x172c9008bcb17aa10cc5f34c299852466c6508d36a34b1b3c9074c29986e318c1db8c28a3370ef41e18cf699df2f5c6778c23076e30ba677c3bd078633ba640d50505e6529c9a288a50c36123c90786cf190201645b981f303ce076c76590a11fd2438250ccf9b22d608bc8508263007209d41378fdf143243828c9c27523f1307e67c800d183d429e0068b4c985b30b4617496d852e1dba26dc4a10e2e141426d4591903a3ea44e9859089b717fc4b6895713a6429c26d505383b2414a6f6c2471bd93cae1648f5e90bf3cac16b8f7c8947344c2198d1a856b141415a443f894610fa292c3ab262511d634a85c10a4a1ef442c885f08a61dbc4a380ef08e946164539516a3070f5ca4b80df2a011f5e6558eca8f6b1f5c3da517b84aa465a8bac7b7288945c63df83310fdd327e64f8df7194945a636b916580aa19e40d996f90e3944f6a1a826c9b8b110c6e29418906b0eec41a51318e02499435d9724a24b142c3b7c6950edd3eb63ce96c289f3127c27c47bb8b8610ac0368fad1cea2104a9b476f8e2e1dbc4d7895514b64dea384c7090f751c7e33c871e9bef207489246e58bce1b92527c3ef149d129644e84a49237192448d4383870637da702ce051e37093c78d482f8c9a20ba189c5a506253b76a8296ee999f09d476e495991162562487c4b9121d234e3e388d2995f193c66740ad805e02b24e2c32913890efe1df8caea2571eccb8844e1903a1382848c65d212144961e0934ea2470cc45a4511d975e0ed45ae457ba4f215ea4e8c3eb0fc522e638b88b913a1444ea7e84349a1b21ec686510b885a10bc78547e38fc64c1a158c7b32ad2225415849bb86da4ab22bfc561137615fa1c2c3ed182647e20a9c38502a60e2a2cad569085615f43d9925520e61652882ceb91af11cbe39795fc906720cc9dc510189ee01b22edc6a90f15138e2ed84e2a1ff01b4a7445fd8bfa508a87ec5f12b4143e620591c289f302fc27c45498ce6109c2a446b5912a17c441281710d6a43c62cf85b1101943a61a09436a1ab225435e85cd26ee126c3c587ab0d0a4352872c3e52ead11de34c8476988710cc62140cd88a6140406643f5a3f20fd48e845798a5a15e2863cc5d11063182044c089041d42de3ea83e92c1105e61f58179029a01b424e417987d605e406f85b102ed42ce119916aa157208c4364ecda5ca1c049804d798e7e01b46bc453d9d9a503a214c5cd10190ffe2cb831e856b20742ff8428830b0fa409d87d50c0e14f40c293e702ee17ac2f883ff056a184c2d950a9839e426252bc0bf14ad423e29d96c480171464005508789fa1c9e2f6884a856f050c40e83c3056d02be39380ae90b31c5c42c5085a5764862745c8990841331e7458cc710e634aa252c3ab083d0bae2a384a485bb0b7417594489e1713f4036431590de0c542b74e8b90f6331a252c705112a4bf43c69329094a37ba6b4c2f30835331e69688811ad121a639883eb10d12d9ea7f885e950b2a145b341d583aa3a2a2c8c3c3198d10a621484a10b223c2a047c5cd011d402e02286f09fff23cc4284f9996e63e647ff4b6196ca0ca45b05001a016456416c9138949f0ce419a8b729493293c43d8a489fff31f463c887318fd3e66440887519250c0e67d8cf510e633e2122c3031ffe09141238f989fff553c8b44303a13e41dc1258f2e824f049cbad42398606400411c8ffea003400484c502fa10a3ed4124902ea10b0b241669524935726ac8d2908505c6470283dc2ed229137a67808de91fd937766d58dcb05b237726e6cdcd1b5a0b646ef4fb59e3e419c1279080940f3ed41d68a06935726ac84982d723d941d6a8f951ca0bb1fc482e8944a0e71c0c38295691db2012c9bb9434a0bb0b241668e00a0b33edc16c8f7c9def3bac77b4fcd971a0bd44284fcb80aa19dca5e4f5b8c961f7c02b4a0782c63f3482c8ce1113a3d6ca1096d32d76057c65985eb0bca17c40a3884b14ba281cab483431006305c0968b5f19a6010cb78898e940f5b4cb5d889d02be54b4656834b028e57dc37e870302925b447e6905919c23d6c5018a0729ca3f2c1075059913a416482e89672d91416682e866d25be011400b9059031a3d6c44e86fd0846045417981f70eea32b469a86450b3616743464fcb9f9606f4322505da4f222744288ea720b9418e01a97bca0bb416444e85812dc93f2e216842f00da14ec7e54f4f885e3d3a4d2c9a5054d416644e8cc4a0a33a5c88f9039891a42f2806ce5d1f2e123479d500583f64032119c2332242092c7ae4233846a08cc7cd4f5b9eb65b4c9899005022a044402d81632a961af41a5500d8d025c82802d3131eb63222800c303046641ba7ffd119046245827f3d6cd1fce5c1c8b54fe7a8f608cc83c4fe3885a10bc27a806c9eb71dfc7ad46ab8e5a1aac3c54fcd913a0eb47e68e7c9fc3080c2114fd5a15208b27e9c59b2f553f4665686449f9b227420f8fb50dfa3f1eba98fc3814e057a792cf8d1eca091479247898f1209e40884fbf83223eaa7dac3ab113a587a4d6c5f9135932f6b718ba0996b32d4843910f0462453265accb521e2091482c4cb5847208cc8344cad904a1ebc4254c0b981632f465a851519593d3e2168f4f00d93cc67da9551048a092c7984fb59f364284123916a9f571ccc03695f49f5317f4b254f958d5a4d627abcf951eae))) (q (ReplayFast.packedGroup 6 0x3e6c8b583dd0746480496e80472ab24284798920f007232bc47592c9259a1bec7ef9209087b04249f143a387ba45ac7cd83a3087a2bdc0228cbd171b08bc5c64cbd808a1d0c65e92090efe1dd490792172062231496492d5121603f48428fdf00b6466c8d3c1090121466e0e682a2a10b19a496c9121054609740e681a6a06319cc022803b259a3f7c02d8109012207340fc90e101fa02ccac182a2997b00ec65e86fb1192231496092d52062483c3268469087140c63b9974d242e302e890809d2b592bde21e874307463e6c01d83dd22d64284798892311d6239c96489070df648243bf920f03ce03f41514923a142010465781cd03c6073c90791d121c21974ae186810d960c1c4008ede887b0e8c7cd803b07ba45ac14c860b087a555c8908233013a2bdc904855b0aa2038c08484d501663f7c0b1815f118a4b242f888cf1216031c425817f2e6607344914af7813a00ec08086fb1aaa231490792d51a7a56b490b443d9f3600ec8b582990c164284798843d11d64b249668fdf0df655b490446fb820232f405e443d808232bc0e681cf241e438432e92e087473e6c01d83dd22d6484c12786530972302c904843d0e862bdc37d92130ca645ac127803b0532182c2a990311fbe4b3446688b107461ccc90b5031808a016ca85820701212bde21e87431f36484c25c865322d6093c01d826d15ee1bee07180bd0df6233257bd213097245ac12780fd15ed10f660592091f36484c25c865322d6093c01d83dd0532182c2ad80e3021202f47ef81631192026c09192c12b2a10f42de85f50bba25f4353931b0ae134f633d8d3c98173e6c90984b90ca645ac127803b07ba0a6430581010ebe411c05e921711924b044878469241e19ec8188cab1f3645ac909824f04da1ccc6055031997209b469ec20726c10f7681892011a7a3b2c8b5903124024b7485081e51e6210ac1ee8f9b005e03e49098a3b11d64b2496680b31fbe02748908163262e0644025812929d140c681892091d9645ac7cd90852426466c3a191a58efe1dd49078c6f242d466e7cd916b1d9640c4842921324120f7401780f90532182c2a884d52336555c8908233013a02cc46292d5119e56b490b84ef1fbe014c062519b9f363b2c017916b21423cc40f2865b249623ac96492cd01ae3f7a67fcf9b005e45ac07c90a11e62079432d8cff01794216904802f01f20a64305824f0ca612e405e88c9118a233496088cf1162269c1d1920f242e1de42a884d509de3f7c029809b018940c6b6383dc9643001c5c243dda2d63e6c76580f90532182c59083dd2412156c3bf87750e86483c90b81f318de480496e90a11e6233268cd8cae98df07cc07c9591224200bc236864d2b563f2c4cc90e111825b041388fde87bb45ac7cd80f918de480496e8667286a4284798929300264cd41ee903105da421480f4c6f88d650ea590cf9b1d9645ac07c82992426093c664874318de4824590920125ba42840f28a3b2337239c48382a296430a647658cc9049e00bc07c84310972194c59080bd2e5a233490788b10ef20e8c90b4c6f9f3645ac909824f01f212dc99a8b2104da11ac6374d5588d23552823c0bd25965d1a6aac4b50c9a56526a6c64909725df26a1c967294534f64df94f528693326305855b241203ec25b8b2d0a422c8265ec4b7096a484cbd69200994b12dc25c92091943121c9004c9f84f23f7a637d2dd2401315e19b8b5a97832f045a74c4b8116338c36094de89bf16e426f4c2da73e058a14ccb2505312ff668c8d2708663442210d58721c10e1669e8d430a2e353214cccb3053210841c24bc197822f2a595cb4f00e22d1250fcb510a322d3a17ecbd105fa2f1a3ebcd5500b235ba1c2c3852666545c450931724021f5c6408c2c8faf545c98b920118de34da1c2ca1f16560e148b58bfd2df647e45dc967906821f5c5b74bfda2d630d4b3c83f9068247e43eb8bfc870b0e146258c349657183450f47d7861a1f5c8704a1f96ae469c92b4421abfe0a6450f8b2b114a10845039533235a2fba595c8a516ad287e50f93450b86108cb44841e943f0a6462b916b140e2cac50f4c578532281c8b58ad5165703f47cd47d783b6073c0ec920f0fae428250fcb3b0deb016459542998dea0a644d08a1e98970fb49bf91f8943f1bd414c8a1f18de3202621cc4b1886315a640cbb300b22ef2637c17b189a00346504c4d9582016455b4a1faa2e1864b51919a8533313450f8b572df647e41f68bb917d645acb3c829906822dba50fcc4d1046504450f884b0dba1eac3d8871118d75ba46bc4c4dabf22d5c50cc00d24ad1bd650c89a1143257fc37a4a85989a31642198c448deb18649a285c3262e48046358c6f299e18649a285c3262e48049f08cbd078647e4a2385c3208e123c8b58095150a1bd49074c6fa88e32048b54b3180b22cc2635d3e1288e4d1430c97c1091e469250cd5ff17d64704a308b572b3247e41f78c6b22d6108c1a18c6f052228646524c6ba38251845ab959923f20fbc0a18cc922d6108c1a191c318d60a4464f8a19ad7e597cb998a18a387050c6fb51ad828637dc5cb4cc9a8c233b48b5842306860ab464991ad05225b74b2f8cc8a3832d5c5f6805917a146d610d85f2a3570cdc20851a780b20034595817b1a31466e9008d3796a22d542198b4e9943529ca8b9345262e) (q (ReplayFast.packedGroup 6 0x358c82a90e086c310ec0198ecb22d6001c25784392412041c7cd802f017a2324462898d117e4b542448497241e07cc2378b8506c21b6a24bc007006610ec8b58ecb08723e6c01784af2412041c05e88c9131a231496a8489092e4484abe86250a66438402a81d9036514ce3b9867b0dba19a40c6827f03f6398425bd275096309f441644978876001c019916b1d9610e47cd802f095e482408380bd1192263446292d50912233c12e82791fbe043c13980530136438406081d915f60d8428480c489133e6c765916b242e12348708c0b242e45ac7659209020e09741388fdf021e285426c8af88873001c25784c924023e6c01a80f9017a2324462898d258222fc96a89a7241e10e4870805503b2123490b8489224255f431281b288733e6c2649201095e1a040fd844708ce10e4310957d2aa6448221dc0331d9645ac9098f9b049e00bc00384af01f202f446688b1118a23244c688bf25aa298c89084af049e10ec90b848981f200bc13c8fdf00a609cc87081d900e510eeba5848d1236194c32890e1241e480490c81fb009a5b520c3d16b07ea10745bd40339d9645ac00384af214200cc0f2843b1f363cc467f80f9240202f426488c9118a4b2490492b3131a4b5448595930c3e18840c39217092e09e41398fdf2ab643820c3c0f9030d10ee765916b214207940198007095e484c1248a9311d64b242448f9a883332b493243a38e9e31ba14cc669031a3f42120c48525b908763bc8d3c816f45ac8908fe72b1500063278677016e264c4ca81a311ce06cc000924a84331dfc9864065806a193412094bb2b55014624696f90e3d001e7cd83a308ce001c900806500a2121c02395592412483c10c9021224202748b581010eca12dc85982a3121224144cb92d5043a188431286a084334284798800724020144aac920f1f360e8c243920922d604040f38765199102ce93b85d880a3001c9008065043201348b5902104663e6c1d18065000e480410c804d2042448404e8ecb22d612dc07c818d005e10ac23382992412121490780b3119222fc4fb80770c96014490c8a5d259d0a660328ecb0432001c900804d281245ac25b8f9b01f20e8c2e2818d005e10ac233829909fe1064258890b1332483c24d843b0eca117c46486a5259e22fc52e8b85241a1bc402a91d103ee438225bc1cd0de112c67658f9b22d603e400392010432013401780650746119c14c8419121610ec46488bf170a015437881fb21c110ee05e851b054508667cd8ecb005e001c90083a308ce42848b58f3101f2079410c90a12496196490c8a5d203e1e5494c8160883300bc96488c1164202ca1b0c02f21825c541204065800e48041d18f9b242601942439559194a4824907875906c245ac3c68101165a022c3fd4361a41e484c90487591f36428412a826d0f1a32e2032d213000e480421583a308ce3e6c765802f06c20634026940922d603e412784191fbe10ec9048485241e07cc3ad86491f96438403292cf28b6028c134927888773b2c7cd83a3000e4804909836122d6093c20c8fdf01f219bc0269409031a00bc2158467096e02f446488bf09e649e40e68269170a028c028945b259d109e11792788833001c900866f009a3e6c01783a308ce430446488bf2d82073427943619d9600bc23390a104aa45ac07c81e51476086647592c911821062003c3a31f36001c2b8804522d6100c9098b8d0746001c23385711f3645ac2019213102e1244907864d09fe00ec21382990c1614cc8908189013a1bec2fb82191fbe042449f92170e9e1b5c33995ad058223f44cb92c1255656ac34e843b0f8207c43cf93a68433193404e86fb096217dc01d8e351c724b3446488c5131a4b0496a836f08760874ad6821921c2177436c921712f609f44b8836123f114ce3348045031a555c12e8533034e01b404192c4902f45ac7cd92090202205c11790b32bb6555c907878b1aaa09e404d8fde902f12d4080803b118602f4310864d118a483c96a974d092f55f4890440388ce3294329890f049e100c40b88c30df603a44d19209013a3f7c24b912095ef485c32dcc9f224115c60038f9b00760e8c23382990c16428432d8571242645ac79888c3241212449078caf03ce23ac47692c912f24b34ad58fdf242e042449fc7752971230e01d8101096a50f405e46fb80764b0c21c4571a14200ec2338ca5121e095440b893f1346233405e80bb013a026c8908fdf092e03fc9044497892209e4907891b242d001e21883a308ce3e6c765916b01f21bec2019213000e42ccaab8743234a2bdc24b40079f360e8c233916b1d9603e401d8571241e07cc32689f711924b340598fdf000e027403b9121118609e44bc95ab242d27de0f98997117e56ac03b8241242e1b6e02a8fdf04fe43822b8cf9b074645ac2338ecb0df632f427f80f90806484c334818d00760a6471b8e351c7238ec347877f2aae448404e80b31192231496092d52afa56b431086d90db6485c21c843b0cf617dc2db85dd12f625f44c089710d4e26cc0a0876902c2048c2b8879d109617b49ac97b90a6a27da65ec4671d9603e42019213007610c49048497096a02f446488c525824b5421c86212afa4484aab8af78d82554a201c03b049e12e4201890e8df73e6c8b580f90076428479881e50082575c47580072b6d0f7602481628747) (ReplayFast.packedGroup 6 0x430caa380568137026c0728d4c83a7074c75046d583f207dc2aa46d381e23f3a34ecf630cb7039c7e7465980320044049419b8f5a066a0f1c4d903c51956b0084388ca7108c2b746518ca2073c0ed909a8ca3412c0f390dc800342548f9800121ad0fee1fd979b186d189693c97908c4347f47ec958721b1187e6788c308bb31824bd14571a74a49c22aad5eb083914ce140841e887b0be421e44d9820e03e47c844b784ee107a003c0071d8603d47364497a0963f0484d8f5b213d10f633b89f2887716ec25e443994f22a8c43d8a9688430814211441594fa2a6c53a887515310e0602684d081df038407783808807168c2f48864877f04c41df43f5982e565a1d1cc17011900be017807686fb0f9c4b7436f94ba20321aed56f02c50c5e5768aef10e62ba2152cfef0add07c642897332d91078e72e8101000906de07c8ec88363051c09641a587f643e20d0c6190129067e4798ed9102a166c346418783e6076486e40ef80c60382063cb39167e21cc5a040c58b36203205ece971d923a341508909120a263496a9296817702ec76281ef239102ee0f981f11d6902e6137841e816f02dc74081f3213502de0f381e51d8902d60d081e5039e3a3204cc4670aa902460fe842280e719cc33c90dc80cb102c4ff4053885a3c2a01cc467089500ce2368064800f041c0778fda800745ac019800300a648240398039008a19a4048920f0eca001c11781a7039a07e410190e11f3608cc08082791fbe0dbc0d18905054e09dc1fa4007a2d6014c9048091241e1d9401c8073000600cc00384af1f36040404c9121013a02e446292c925aa242c49a82a3039a076c0f890e123a2017cae6827d060e0d7204cc669008a097413c81a71fbe07e42104091887200e679890a122d600e490780532412001c25780c480734284798916b000e00cc0018073013243840e78053241212bc04891211f3600e408080bd1192231495992d524961884b2140998ee619ec32e86dd031e0804730827f096d02460398053241245ac00384af1f3600e408080bd11924acc4c682791fbe09cc87081cf141d01ce001803300e608bc7a38f3080e7014c904916b242e001c257807322423e6c080809d012256b2039c073000600cc0229020812306c447f407380a648248b58007095e42840db90a100a648248b592170eaa01cc7ef80f501225614870409180a648248b590a100e63f7c07a92170eaa00ccae18091016e0a240f1830d23a1024690b916b1fbe014c90484d901ea1d5400384af04de47e47cd809b0172231496488cf12ee242c0638721077a0a92039c053241245ac90b8755000e12bc03990e1039e3e6c01c8101034a02f2039d21722d6001c257827122423e6c01c807280a700cc0298003008a2e3400180530cd200cc02280071f361324900803b22d612bc04c92170eea1b741b0920f0c9a02d4890809d01761bec4648467131a0244870836f087a3f7a048c045031a017c0fc8687012209f4297882c816b00cc0298099242e0d8490780030cd201140038f9b0992480401d916b04ba09e40d38fdf03f24b3418b90e08133000c0298669006601140038f9b0992480401d84c522d612bc71b8e3b00e64484371974d04ba483c0d3874f039a080c0c3837d045a09d404c8fdf01d25622039c09d033d014e00180071e6242847cd84c9240200ec8b584af00e6483c0298cae80e7000c0038f311f361324900803b006645ac25784911246014e20a88ea800745ac00384af242610ec907875b0c92014c9048f9b049e0404001921700e643840ed86772b0e02d432d40038c92246c82389a3000606c696480b880e7484c8b5827f1fbe09cc89092c700e5014e909843b241e19248b5875b00a600cc00384af1f36093c20181b1242e3fa487081db0cee02d489082791fbe03a4ac341b1a426001c019805308763e6c201916b049e483c3ad84af0da619cc48d899d134622c40d192d512ee4b2448683a321c2076c1b7929703621c741508fdf22420eec8c943a3808a001c257805f03f20e8c0488fdf01c6026c05c4403806645ac2018ca0891308bc95c443b80a610e665580328747016c8d34361892208720dbd20f018b3e6c0808039139232ba05ac6d528da5d12029d21322d6014c904875f2142092432a8007095e3e6c0808039017a411c46488cd242e4acc45891db0df2073c36a80b521c101ce36a92a52099014e909916b2142001c2578f9b04da014c8708073241e1d6c0f392b50da61b5490b80b584e64482029c03922d6092432a8007095e073c54988e511d623b496a92c91162298c029407380661244850916b0492017cae1820116be078c8e883072a96407a029d2cd2e962bda019d16b000e12bc765803308760d840299209020e3e6c1198073241e07cc23780b51fbe09c446590e0816b00bc04d81b72d8101ce765800722d600cc21d8361045e014c9048f9b005e08cc08384af1ac6438402a81d9018a485c13c8fdf013602d446488bf00e503160ec8055000e3e6c0178107095e1d5424688f111ea068c4c888c1120a02d45c282a7013611ac7ef920104ea4adc10283f480a708bc334818d000e12bc26492011f3608cc01a80f90dc60e8c90b877504f23f7c029809b016a232446292c1119e269c907867b018a135413b882c8747001c7cd80f90992480401a83a3241e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b620dbc045119502f60288e7d099619a40c69411017a06dc02282a706ba080c40787ab05ea1c040cf86370ca90d7602296ec854f1c1c7e641b79cfa132c02880bd282219a44ff81870ebe08441a081b7054e0a14a08964f164a0fb2153c28711560a14069939b07d906de4ff8e7d0996014405e94110cd206340eb81b70e1e1c04a02842b28123b641b7857c836f132c02894111cfa02f44ff81d7030e1d7c1088669031a24d47e69279002e06dc37f896f24ce3b64401868d2e4a118454341d783c6264c4a741b7a8222404a0289cd036d061e0eb8187218502f60289411099639f405e8287054e1c3c1ae82070d861ac41ec830b09960144a0880bd054e0d7410386c30d6204541ecce7d0e1e19a40db855b0c7e078c4c988ce86bb132c65580bd00a250443af8e7d099619a40e9956f1002534a153c0bd050e0144a088e7d099619a40c681992bb624d450781cd040a1b0c35881b701c6035c036912b24ce50242a889930aa21f0416082c5054e08d4205910e858b457c25a9160858315447c78f911a8a23520dbc669031a06dc3a896010dfe156c4bb41b7831a253c21c81e324ce156a05ec0511cfa132c35f89a280a3132c02880bd1fc2263205ec0bd0996014402289ff1cfa3f3407cd2e50fa61f3c334818d0e0223ac063d60107be29e205ec4cb00a227fc73e8669149a15ba04ed1670e9a458a028c0c7013a014442980bd0552061c1438a1525ca214c73e84cb0cd2063406b806d11d64c045188198818f01441ec809d00a2214c05e82a9030e27fc4918a15018e03e474b82c11d8902f686190f322ce3a848b181d70e9a45a2028c09d13fe132c0c6856f07de014407180bd030e0a9c0db82a98ea61d8c90541b7830e0aa4246418783ae061a05ec2870ade430c0eb8b3501ae033c108806d0b1101464ff856f013a39f42658669031a23f416281cd04220bcc65681e30a82031c3a980510e1e1bfc69a8fcd0b361674af6409d93fe132c05e809d08423fba04ec4cb13fe027405e835d036e038c0c68e7d0eca208c10288f9251e135429a806d081e23ac0cc82a7854e1d4c88f82351f2d0d760e68fee836f02f404e80e313fe39f486191671d423d8c7f781cd2b4623d4460802f08ce5acc33e92e4817b27fc265856f017a108459a40bd9cfa132c33481cd06b9027604e84cb0842298a04ec65310a6132c5318205039a27fc73e8669031a208c97288f90f9e06dc05e87532c02447c7cb91cd018e1b4404e823508164b8a05ec923142a03e474b8eb5046a102c05e44d5a5ca16b42ce818d1fc612544759278836f430c87991671d4223fc33c95a30dae1d44b0088f722c21bfc494855709aa1c92063c1b71f2d01462b783ef11fa155c26a805101f2031c05e4653899627fc53182050ca5298e4ff8e7d09963fbc162c8fd0ade078c1f782c511fa1504147829b03321c3c2ab84d501fa0142526c42304060d724c6c4cb149e39f20c3c1871d190b0604e823505810aa615480bd1212263452690df130a482a527c66906b92936ac89038854f0a9c484898d201a08d482841d383a63a3486881ef218501467cb8f3b1e9a397436b8050947732ac0f1c1e31d423d8c07d9160946308d436890bd223e459474b4a159f2e3cec7a691691cb923fe47f90c2941f331426549ff9392132a4fbc1090f1512367b1848d1e7527264e48e7c93eb040c72e49c98e0e19a4455816293471c1ca8d499da95a2fb24cbcd110a02348247fd0f322ce45a475043d987b20a12457d301115d23f647f88fc932725dc3a8c7510ece459a4bbd1610ea6481a063c0c70162205a4b7c6ff0e16499c76c80c5818a1a324a7d459167124fe65995f8926b1eac953492396362cfc4408b3892371a3447947f395d61fcc574490fa6ce4b92486c6652eb11fce43b8aee858b0b143f943a380860e8a485cf852be123fe063887710fa2d0a47ed4b5167523b63548def278519468b090a921b503b632890c32a8e458a05ac0ed016a430a475c70d1d9911ae2b7846b0f8214646a486af11cb23cc9e147658eca239443f888319212396647888119291d7e3af88e5110621e464948e5991e21ec64b48cf967227d446748e39002528a467cecd28b12336157800f2ed502ee05d9163229a07d475040b7816e41ac75081ed22c507fe0ff84228da73a847e7914d22be458c3f29062800f001c3698ea09197565c47148c98412108a462d753083d22beb4c8864891b22bc72e848d1f2d15062a08ea08da71b4c8b048c388da253c4d348bf9046530a42bc05d13691ffe02296d48fe731ec42b8a308a8303dc7b14483a2760be48ae41dd8fe61ffc241809483af15040ed81d91d89074e0e981d903ae3ad20e9cea103ba4532076c0b503a641aa017c055005d039e0738ef501da3972458d6011499215e1ec8a8a858b0b1464c88771921205e6ab8d5110e635623e0cd591a3621ec6a847ad9a3e34644398d1c8ef32c7458f887316311d9663d8c7910fa31f23afcc7b18f221dc63f436f9ae20dbca02446b952a29dc43d8aa088d311a42354755a41a4962237c6092bf105e60bc95f888d711bc760446988d211ac76247219dea3f147ee871d1f811c7e2768f9486730ce45278bbc81cf039c07b8e6c8e3b19dc327869f29ae563a37dc56110ad154e27e84dd0aa51be623085528db709dc3f146d984e6) (ReplayFast.packedGroup 6 0xaa61628f62854347c47c684b523dd08e62a08433198e2ff2028ce7d00a2089e1ee82a680a339f4000877501660142110c0ed0e3a5532105c145198103a61189116816710b4217910080a339f438387050e0600043b98051041e08343ba86dd0e661cb426581911fca3eac9ac80b306823b6447988d3101a32342cf82270ca20aeca7240b38aca1c0c0c893590e0e0664382820f01d2021403f8d95032202cc97440e98a82066405480b1014f1c9477a40578e061b744724051800239f43b980ed00a21ccc0368e7d0e061b740c88f990e5a2392028ce7d00021dcc076870703321c143818f990eea1b7411c87330e5a01b463a8a4911c9000600095ff0002100c30380511cfa015c12e92f110460f8c9744057800201449788275000239f402880a7039a442c371819125ca23ac980819909da199402b954c814f0f640009411054a03b43b2405780ae1f7c12240738cba22ba029cfcf01d64582020c191121e273c217827500a5000673e80510dc60004039825d014e010473e805100e609747d140419cfa0144039800104ba1b8c0538e7d00a201cc00083d92aa601043718191221619f473e955311fa3f8407340738002010402881910416083c10682f300e601fc07481091fc6559a074c00104160104106820f00e601fc17980510322442cab3407381d20f64000820b008208341a182f3195a027419e8b9900a20fbc47e82a1045e03b41108275057e0aa40398f3b1f1a0be47bb42a98906430a150c0e90002010411783ef013a1084154420b80820f6404e80ed16e103a60008e7d00a21b8c1c440a781462312000ce7d00a2019407483d90ade39f402881910dc6010404e8439014e1be41a081cd041e1b4438787c104160424117822101ae09d40698d331852000428091f084170884145964f07d9015eaa6809d0c8e199412283a3033e430c02b8fce833f091c24b40e99cfa01440c886e3008202741ec84390ade029c37c865b01d2080c24640e987b239f402881910dc6010404e84390ade029c37c820b041e03a4051805b05421c343878ed907c235c40cf88f310190f8673e86e303221c3476c81632f2e4f3446885cd2a26203422e88f28543028c73e86512a7903a61ec865b00a2010404e86f9039a5c6c1f0822f0e4203a479d8f231f26193c02b40e981d20a82392cf6301ea3e421f0c3d90ade24d40cc8051008239f40c886e3013a10e437c865b039a0a2c6ca84d52a9a1c7c4b7883b07c24ba238fc1990e221f0433280b10e3b0e8c12243e187c257e237cce7d0ebe03b40c3825d1975082e2d8820a8cfb0d0c053c90d014d196e4a79459163221e459e406584ba19a481088ab00220192328d2632bf115063d68bd710ea21ec6a9448d8a8212344fa443d8032518a150c0ed218641ac38e916280e70a8448492b300e632bc8259095087a41f2039d20b21ba47cc8d4807305f227ca223c0130579108607e865a87473cec7ad8ef487133f1c20f420b8b3e16bc48d880c833f1a3424086f8817b2b84577887b15d1029e0cf880e8083014473e8041014e02f410584212aa5082e12e865d0ade13643589552817b1c1473e40a780a239f4020974d2aae1dfc08a8e7d00a20104aab86e304ba029c05e8205083a5d4c0088fcc817b554c73e40a7ae9a1dfc20780a70d7e02a63bc80bd10ea220459e40a784ba19740d38011009201969cd953c8083082c02088c900ca39f438780651cfa082c02083d90152029c1c484910aa2042422384230cfe200484340a7aab23e144c980a68153082caac8e7d07b2010410c8993014e55a421188010746534a053cb35102e19f432884b52e910196105804111920f6473e865d00a21b8c388820b0082066426a8d9503221c7c03280a9014e4f7c39286af0cb11c9648586cc8e3f18dc03689310d9111ae08080e91fb50f6673e87070da10e2620f8e0b02210aa67b18f971e7619f4baa8ef480cb1b8c4624041841639f432e80510dc60644154804100ca1ac41c4810907b10e263588e7d0cba3f8c47240658082082c1c48e7d0da21c3caac865d0ebe5d2433e80650922154408486c90cfe13f42f7963480cb264c32884b50f81010610583891cfa1b44387955900a208bc32e86e304323f8c4c9894f08d6194484c916123f61d7c020820911ce01948e3446b8f82147423546d19cfa014433cc6e307bf057cabc952087130f7c154ce7d00a215bc33c86ad071215bc73e870703323654154467d9ec63cec0e78f228cf33e646f28e7d0ade1c1c0cc805109aa0aa6a51957910764ba2105c20b0552238c21144d59ba238241238d928417135405a82a91cfa197402886e303221d7c358820b0ca718fc32a420b80a239f432e84d5055202d43af86b1041620040c893c289b31b8c0c88711126a195493344d585520f7e0288e7d0dc606443bf8fe30cba23b2154c05105520f7c26a88fd01ce09d420f44d5abbe107a1efc2a91cfa197402886e303221dfc7f183df0d5a082c3228cad05e5103e20784d522c2136476144d581f60404750448d81fa15021efce7d016a0aa40288a070e0e0c5c1ef841e881f3d8c26c8e5c87bf1b8cba980a301cd0aa673e8051032215bc20a80b51f321ab438f83890ade39f438381991b2a55e497440bd968621ec59d409d85520272028c051017a519c4c643d9a21623921b7c7c71162)) (q (ReplayFast.packedGroup 6 0x1460008e7d037a074c02881bb031e442c2b7893524ce078c26586e309b223cc35c8667121a077439381fd09fa043c26e855083c7063c885893524ce19a40fd81f903ee191408786e124f2078a0ddc00100a2442c0dd818f0b12108a0f1d3db27ae58b2028c0011cfa09cc02884ca83bb166c2d6811a83a700040de818f1cfa074c26586e304e609bc88581dd0ade078c047820783fa042a0f1c2010215077620e841905e5074e00081f90215023e479880e80a307dc0fd8669037a063c36e86d50ade203c3d58384800301440008731011d03b68058e7c816b014c24880e6811f023c05a8e7d01da01440008e7d040e39f400080511aee074c33482770995074e73e800100a2023c0f1820d27fe5ba40ee81d300a60be41108aea83a701440478e7d00021b742ab8d710e7208840e941dd800239f4028808f03c64ffcb7486dd0cf607740008e7d00a2023c0f1820d0e7e155a106ce7d000201441038111011e02d473e820d01db0a940768764841b023c0288e7d0002078c103820c83c71c2c3878cc503c6132a106ce7d00020144411820d127a4ffa106ce7d00020144047820d0dba1c34b74873f18d61eac1b0420dab823982103c73f0e760a0413c80898112132a0f1c73f00da064436d41dd816623920d4cd451a9235442808d5c833f051c2f9408f816a01440008e7d0e7e1cec0d4819f036207742ab808f00a60a0404441dd8e761cfc36e870b03ba0224416819109950776387828104ee0b1407341b1924606c443e947e83632c6443f8b3a833f0004028873f00da1cec4118e7d0dba06c40ee886701121f3c265819104f220b493284ed0cca066417c819e83bb0a0408841b18002014439d873f1cfa1b740d884cb032209dc416870b2c5e195a0d8c00100a21cfc39d8e7d01120a047d1870f2c6106a600080510e7e01b439d8e7d0dba35dc13b84cb031a055633488e4816b57fc02840a78f9210a2047c4cb04f2014a044c6dd031a19a44164051816a029c02880890002045410181dd01120444028c1a9016a029c0448e7d0002014404580850406132c36e808f0e1e0f7a047c4cb0dba5eb4ab483df2c6a06c493540519cfa06a405a80a7011e083ca84865700a2000436e815509de1d0431a81e30e1e061a0f1c06d0dba4ffc1b0855110061ecca04913082ab042c04440a780a2078c0478089035202d473e80010dba2434108820d101e4e2c03f808b010a20ec3d987ab25b63c748108385045e1c3c34188150b2e16642cf820705f21f04154863701c6073439e82a3058224144838991014e0a0406984f10f6a0a840aa83fb1731029e31084b5014e3f6a103c05103c639f404780b5042208340d4880f1e3a1c3c00086dd121a4e2c3d583850112022c39e855083c706a4a3380b4811f06a405a9467011d047e08f82bc811f014473e80010dba19ec05a81a90cba078c10384cb0322023a0f1c0511cfa000404486dd0cf65bdc3a0408f926a0d72044c1a9016a519c0d480b500a239f400086dd0cb6022413c84cb031a19a40f1805b04060114103880f0f560e14341808f1029078e36e81e309de52e43a08559099219ec2e697248113014432d81a91cfa000436e80e700a60224386870f2dd208646b885570e7a194c9aa408980a2196c02980e7035202d473e80010dba066449a821d0412080c26584d51b2a06441d1870b098a0e1431b873d0d06156404480830b9a203441d85f302aa4ba21d1c0b500a2196c0738e7d000206a4029821d04060664104954d039a1b7438f82970d390876486821d1e3a083210ec67b0d86087426c84ca871323cc40843858caa23921aec6550d7106a60d480510ade14cc00041a980a215bc05a835d1fc201440d4856e86bb0144073810b11f9061e6a18162816b000405a8533016a01440008e7d0ebe07743348385030e01140d3825d06b90e1673e86dd0cf61d0406b84ef1476196a0eec279099502d673e80b503ba3d4c37841dd80a207740d4875e85f30be43b3876122c507760ee80ed1cf90dbe9ac879b24c90d8603685511db210a217cd1610ec6480a122cd3b0709077605a824500a239f400086dd0cba19ec730874124a214d49ff80b32dd2239205ac0511cfa077405a87f32016039a05ace7d03ba19a405a822083bb0be40d4c1a90001074e1b7880d0f5622c447941a9896e132a05ac2f9048a014473e80010dba569433d8e610e82173422d92751d1607741b081d3016a1fe40c6955703520fdc141800f00264d941eb813e86c339f400086dd048a569433d80510e82398422d927503ba039c3f941dd8cba086405984f70bce17b4472884b002a5ed40ee42f980a239f43af80ed00a2196c00082f901ce0d8402942f99cfa000436e80510cf61d0473092750cb61d7c05a821900a5091673e800127fa014459a80ed949e03b2053c03b2cea12d488c899f21b5014e053846b00a508860768187008a13ca028ce7d0e0e39f40288f4705f1067eaa68ce101da0884122819f0fbe192c36c8fce85f300040cc8ce11cfa1b741ef4227a23608d47c94051844e39f4000877300a219a40c689a304220bcc6568faa844f000473e8773041e061c0cc80510eea1b743818705140e3384aa6840f032227a418b8ae509563b6455d90d52d462b8c234945080a3000473e805104f2089c26542c59e8e132a15dc18d11c9) (q (ReplayFast.packedGroup 6 0x1c13f809d04f621ac029805f037a063c73e84390f661eac933804103ad014e0008053000d017e000800704e2074c02f4089a5e215ba02fc001000e09c403480d700da09ec0c78e7d00be1f8c3348c8480bf0004003827100d2017c029856f0112272410940898002001c029827100d2017c0c781bd01ae01b473e856f26a632b438381990e0a06e413d90050d82272c0749677047101a60fc84ca80bf017c000800704e2074a02fc001000e09ec13f886b00a6035c03680d3037a06e4138818f1cfa24349ac805f013a084c40781dd011e1eac37f870102a649e43e08c2927b61544150405f837209c480284ca80a709ec20f40419d225012003ce7d0002063c020800700be01a4073805301121c1438380b303323e642a0828f01623d8a044c0011cfa15bc04486692bb21c0410680f880d302a405981b080bf0004034805300bd01a60468053000e01a402080e71cfa57fc38380b7062d02360008053000e57fc02088fd01ce017e07680b880a7000400380690082063c73e805f03f207f404687050e0e02cc0cc8091083a02a42a080b1083a014caa68f251ec61dd4a9d8293043a3e5a048c26f09950236000805f03f2001c046856f099609cc13792f0811b0004048805f8002001c0348041031e39f402f808d0166039c05440b38e62442c487408d8dfa1c1c38281bd031e02340fb82f3099632b4139910b26a5023607381990e8606f40e682130aaa1074885878b04de0a64748821880bf001c02082a5000e0104aff80e711f9015e4868ed912c5001e000804100ae001c02f808d0086058a003c06900ae001c05980b501ce442c0208001031e39f4383890f017a02dea8d80b6816b02cc02b80011cfa268c05c40b381ce001c034809d00822afa003c05700d201040008e7d0d0e09cc05a87750e6202cc00380bb017a02dc33486dd057502ee0008e7d28c2072c00786f1099502d600086871cfa1b7402b818f016a007c31781cb041a518432940b5800209cc3438e7d0dba063c0aa84ca80af39f4000818f00d2015c05d910b03fa06f40fc80b4817707e413984ca816b023c37184ca80af39f4000818f008201a40de80b500ae1e2c88587030e0a1bf42ca80bb26aa166c2e689bf0aa5015e05a8001037a063c73e87750166015a05ad467008202d4a088220816b000413e9467008235dc1104069808200040c78e7d0d0219740ff80690ee6442c0db81e70d9602d415141e780d2000473e87732216079a0dbc0691cfa07fc0008a6b0cba1bf438395c5001e00640d38fd5099501a673e81ff00021a041a9865d0d9201040c78069036e442c29e80b50cb506de34083530cba1b242e6818f0dba0fdcad2820d04fa20b43298ed926ca0c4c0db4069800239f40ff868106a6518403495c5003e1a041a9865d05820aa446684ca80d3571400f868106a6197436485cd031e1b741fb95a51db201a20ffc0410002063c73e820103fe081c3b9877f0d7e442c00382a3921e02a2103c1ff00020804020820705460a9607381b08547442c00082011cfa19743408041031e14f4110c0e70cb5081e0ff80011cfa1974340818f0dba08820ffc1ff0001079e32e818f0dfa23b205dc8f30e4d022630380012bfe208c6a7808908060df4a0892e50eca0a942ce80b700be5bc2044c8232bfe000473e86dd04fa08346bb886709da1d943ea95cf016d010602080bb198a02220eec6fd011d02eeb0f80ba817302e426541b7831e1a0436485cd071102ee15182070082000473e80bb25e20df413784cb282203e495c92e5001e1a240e540bb8546081c88580410002063c73e856f0ebe02ec162809d036e1b8caa98935068a071c3e688f30c8a499c08d872703ba173427e855103cd06de73e80010082081c88582a30ade02ec16284cb05120c34085805f03961a240db42c5831e1a0432e8801278502ee15180410ebe15bc103910b0002063c73e890d0582203c05d805f0ffe132c3718ed9102a565c021926b0cf1079e0f384fb03510b06486910b031e1a0436485cd07121c043718d6309950a8e00080b90545079e8b0909903ce480a154c6e3031e1a044728352854701044c64227949e132a103c041000239f41038775021e09cc80584ca840f000413986871cfa1b740c784cb0cd2081c110c20d0ade194c4724207800209f420f40418082081c00041a5932e14542818d0e81d3425c074915e80830884000804103f2022673e819900a319e467040419cfa01440448221084606647a78743039a038c08794650efe153410992dd0da608640208e7d0dc64b74000818f037a09bc14c808f034a08e48ff91fd238a47bc3f2821d90aa34e210cc6d3044e086410e87e508162694151423997fa08e468b88731a290a8e32686a50d3e11b43398ec8843308647c74221ac3e014210ed1cd1f0656448874219a3fe564488b41bb806a20ba044c00104e6132c0288e7d00021dd40fc810e80a30144044800125e209bc0dd81d383ee132a0ddc1bb1cfa0004028808925ca1a240c7910b0f9e499c47581990b5a1674411970b25e25044071826f03a61c446b584cb039a00040fd81f924f2027424c86d30352154476191fb1fb6480c019920683a719a4276866503a50836343818f0e7e12c2044c08900a1078e2518d28811300043438e7d0e7e09cc13e808883a71d5465a41bbabfe) (ReplayFast.packedGroup 6 0x6de059886f003a4ccc9908843108a20e41d781b701810a9e76a87f0803b051400e801f270500760a29383087a003c00e805b0ae10a86197841084fb225c5de408982ea0424044422780865242074c1430b2102ce05983ad01d2039e44d8bba816702cc1d680e910de225c44583a701ce089cb1d80b6844f4a145de8bbf17662ec45da8f09173d039e07380b381d20eb40598227112e4c440e94227844e0eb4074886f0c16225c0464227912e089a114cbbf043a2acc5df8b9f103a09f2113c3af044e4c841d680e9113621bc422888b0af22dec5dd8ab3177e2ec45da8bc312d9089e1d680e9177908665ae805917ad08061138d2c83a74a7c92c40f398fa00345fc40b3911602ca05bd0a7177902ce07483ad11362eec44b80b2816b02d4bbf9776816b040c07980fd1c9d02ce0598201075a02d2059c3ad01d221bc44b80b3250a045429c80b6811f023c69c40b783a62ef2059c3af01820e9c41c88451086180c05982290af6055c10c89b88167226c1d68201108a20e41d383af018221bc0748843112e0d241539279016e0aec37980b302b617bc2688bb281670ebc060884510de03a41d68897074e02dc14b8201113620e44218349069e0a9c0fb818d0c06055c45592530fda305c0248ca30c5208b409b812d0ace17cc0598613044209fc18885b309ca1d04bc040b7816e0a82153c34f291a03044dc8191069e0aa40ad814906ee18ac319863b04361b142e493210c2e3b5c93b8137183a09d415386f317650a9e15380b705770a5cbc142a993724ac430181570fda17cc11682a50c5618cc37986c526422eca153d229235e0b6481942a59c22420c6cd427f84fe03f40818e5e85474c845d8429997f256e4636427f9eca03dc7514201875a03a44378201053209fc4228839112e0e9c1d781450762075c9d782a1963e2c2458e8abb08aa4e520ebc0c10c063fc42bd81d684ff0ebc13f80c08427084c07e81031cb50a661d38201075a03a44378897075e030413f8299163e34e40068c3a85330ebc060827f075e030444b8845075a03a4437839107623aac10a827502162c745668b092d6a050c147c81d097d09fe14b821284fb2d345d88bb504fa030c2c9885884fb2e7c5a68143169a2ec45da8717276508061d3820102ea496c0a2884510720ebc060961115064ac4052814502b6322c0c68049274907fe0ff95c719b502de05b8b1e84334ac47f84201875a03a443783a70402210c42283af0182224c13f827d1a5a30ec3d3800d04322c7a13fc3af018220e442288430c0615842e188ad0af602e473a8229191633bc0259391224e22d213ec7bd0fb6089cb3987a7137a08648ac91e914b602dc3a58c1f103a55d211cc14309c205b205bc0b7159908061d680e9108a225c1d780c11a7230e467c83c30402475c58e86f301ce3472100c201229d089e61983c319e507fe66881fe84432efc10ecb9f07862d320fcc1f916b5086675e810322b1084e74f80f71ec1083607b8aba82a317040a841d3977e2ec40e98bb4840f053424e420182063ada0ffd5b5182907e65fa83c3175905560aa8bf083972d640bd8abe82d7036c0c689b88227072c63240e981d2226c44b888b074e0ebc5f88bf5175a03040b38b9b2622226c44b8bf1052a222c5fa83a7175a0edc4378b5b00a62b049428bcb01ce2f54379851702d626bcb2a8bdf01ae14e4089416b903a296c0b5885d17be1c4c06b85392d2d074e3de8b6681d303a444d886f1086211441c888b075e03040db81d283af4ac464541b783ae0e9c0db86f303f203b63ed80ec83f305141d783a70fb60fbc30181ff03f215ec7f892b1016a322a0ffc0b523d107e60f381531e79079e3d38be883af0ebc1d3839103ad07769888b9883af05143018bf317560edcaa2833713aa276c4c489332eea10445f2857b1fe24ac483041d3913606c20e5cc59086e31120d8c3a7111621bc30581b1036e01645ae833702a62d2a0dbcbd717460cdc0a941b18c1621bc0aacb5900b22f4a0a9c3b7074903a6445889b10de0e4442283a7075e030405c80e92642040619b8bf317d22ebc5e682950f4e1a543f483b1223a0eccbb08b9c81d30ebc1d380bc81cf151408a40bda6420e4405e80f901ce1514269808904ae49e41d8906101d203eeaa289db126646aa07cd3210fb60a4c07483b72a8a276c499841101db4c44b3540e9974e2eac5d083370f4e1a5489287e9174a0ec4296808881cf2afc5588abb156a0a541db83370f4e5e2a05ed4ab07de02f405d800d169e2d64a448295224a2d4a05ec7db02f60a4c19b8b5525062d2c3d383b70fd102ee55f8ab115524cdc55a40b99072210c30185c31cea08a430b84c302ae3fc205bc3c3161102d698883488167041475280ff1cad027607a81011c9d024607d8ef2811f30ec02c8d1e811b32045a64089acae496a034d3a30c2d017e560805382f62d6a020cac100e22f2a003cc4d1551000e00180018002001c0208e7d04e2089a020c007000209c40348001000e09c40e98007000209fc13d80530082017c0de82710996073400081fb1cfa19a404487430002063c4e787050e0e1bf420a80a90a820664322829901621e3ca048f4d1f263e3c7cb953b03121b5c2a440418002001c13881d30002001c13884cb1cfa00040c781bd03f601040ee8017054d010600081fb101e)))) (q (q (ReplayFast.packedGroup 6 0xa36304898684fb0b8c6f14229a42a3c6a0ffc7631eb5079e66a8e00835b06b454440db81be01b406d41d799c254f4128400190de0002093c889108e1c0c37e8126839721dc61d41b7851a0a820d8c7332305021e2a680872ca5061652a8a51255505ce0bf8b4a826b093c15d411398d245dc8bd8f72820338947178df281f31a1c3c540e79eba095483240878a9a021a060c5c71019014eafc8027875a009ca8b805281130d240e98c8a80a7039c1d780c10112009c02980f913422ecc5de8bbb176e1e9c0808ab3250a52bc4ac8bb11a4a2ed2080c6f30162147c96884c081f3039c1d780c10112014c9c4970f266626845d98ab3177a2ec45da8bb7016216ec28c84330269039e013951701cd03b61a4966b1915039e1d780c10112009c02980e701f24a84b9b860b022604040b99285295e186c4ac84ff0e2603b437997a517ce2f2c0618bde81db2fc45e48be502aa03b45ee4173957e5e94560410195524a14080411397aa2d4455b908d17a503e69c4970f26662aec55a89e5156e278455c878115821e9c22181690e261a3c487878481cf044c4d0808900a65cdc07c80e702f604065ad8b55169e04045ac4113875e030404480532e6e5c3c99989a101ce02c40bd8112826b1e9c25e411396b62d4c5aa8a1f1a6e1e9c21d410190fe10da07cc0270c3103b621985b908a63712061c4330bf2030a044c02725420222073c17b16a102ee5de81cb17e102260138053011202ec97d94af2a2e186c27f83a7075e0eb40608bf5250a2f540738d2b1a8e359c6ad91131a05039e5ea92850bf22fc45ef8bcb08661c5c37980c388a6253205dc0bb158202261d680bb00a6009c06183a7075e0304073808925f603b45df887f17e503b643a88711775039e073928525f6545c00680ed17ae044c63140ed969a1ef462b81d72a8a054c4ea893b18a9039e30580068187009c9a281450b3e05c40698089804e4d142e480530b8616d405d83a71586022443a8ab281132acc3de8abb0186022455a40c3a6e62c2a05dc3ad01762ef405d80270c322ec4b8f8053176614642dd8433075e2dec3d380b1097a4b445da86f326c62eea05dc0e300a6009c05d83af00be2e241498bd50c364d140a2859f0b861724224817117ce2f2c05f843322fe072c5f8853717be114c9c3927281770e9c029802707220ebc06080bb10fe21d45f98bd7266602c407c85c10a32545c9b181e717d2533c25e8be0817702ec5eb80b10c364d1427f85b50b8617240f38be90202533c25e853717c102ee14987bd02f6545c30c80bb16a2315c5aa931d169d02ee9a2859f2a2e1864a55925b076203b43de8411125624bc52d89892a8a3cf43f54089866e4c72029c02729420eb40298ab3004e4a84029802707222b041d383af01822ac406180bb1586022455d80e710fe51dc55f40e795524edc4a98aae817749bc55a85c110ea51dc05d40c3866e49bc55a861b268a05142a1859f0b8605cc55f8abb076221fc34a9432817b440c8cb806984863dca029c0272542014c5de806901ce2d3405e8bb501860e9c5cf94c512a62e3a073c069004e4f4a034c06900a62ef4013926f177e21c407383a7017a08a2073c7bd10e249bc5d8861b268a0514296859f02e62ed493883b108a61c5c23a80bf09c501a6013805328ee2eea029c9a100d2009c937874301ce27040c2813510fe014a09ac17b0e864a0c62b91e512a60d22073c069004e49bc05e8bc3053a072c09a80e702f606c45a9413580d20a740138135036d072e43f887917e906de75780f71ee506c65ae876f16b5039e0bd8b4e80d32684073818500d2072a0c2c089004e186c09a81852cd654b410940e781ce268401381b128ee2fca0d8c02710ea51dc5f840f9979a21d45e540e7804e0e441d383af01822684073817b28ee2d62073c61b268a150c2e18bf301f22fc205ec027138502ce60981fe8113009ca8b4069a8ee009e01380690166227c05e8897250a2ec45d9886f0c1602345de80892c760ec45da8453111658ec5da886f177e1ef41c380e6804f222c01340b98d2e0992013c0bd113e009c3ed827c804f01a405e889f10de182c013808c80d302f444f886f0172493c2a285cb00d202da05cc88b112e226c05e889f10de0e9c05c81b1177a2efc5dd8b9f176e16ec3d395310d2a0a8a0d8c0bd113e02cc5a68135a642007205ec897113e02f40d8813510de222c5fa800d16b904d60d8889f016605144228839074e04d2034c0d300d106c64458897036e0e9c44d80bd10de0e441d780c1058a06c499080b902010b1605e8bf4836f225c013c0b3003a596403688431072009c9cb40bd91360b1494280bd016606dc1d38845112e0ebc0608bf106265c2429c93bb17962f545f385170de6502a189cbad17962f7c8898bd4836f0b1442283a7075e06dc06042f9903a0da2162c0bd112e20e442188530166180c1628ca300be009e0218603003a1724b2c93210c2e121c2408e75025a1fb4013856727e61764319863926221f62162c0bd112e4e5c02f42c18b4a49c215dc25520d90aa66c3823b1b8d095e39e94fa83af3084611931d184906de2a284d304ae49e44dc40bd836e21bc1d3884511360ebc06081b1017202f20dbc3a710a61f6c0a2889f016606dc4228839026b0ebc9888135069259ac0eb4135828a13340ad81350bbd) (q (ReplayFast.packedGroup 6 0x1efc1b5c5bf09450d2e1d5888d057506861d581a111320aea0d0c04107565724020944703420594a4041a18082511caff8165008214941d5836b06962fbc24e870f03425d74b34967b24d6213cbc88ce519ae048c3ce84310b765ad447d8572869705f41a5436b869657fc1d5804102fa0164b34841b084609942488cfc86970eac1a5889f05750d2e56095ff293201041ce83ab0836108c132852502ca11dc2df8b0102ca1064a9942658e1e057cb3d926b109e5074bc8826d04d20d94243848504ca5cca19ec14b07150bfe020841a85770104211426584de084211ccccb255a0dfa0fcc6b127f107160418674837f17341eb406f8f9617349a4404187520104b5f9635028e01bc1a188992cbe107c3d985df07b101be02096350bca0ea4b7496bf2c9e01bc179833d037e597c2ba95ff29e210f4ab341bfaaf20ea4037804105e6099476e8a07111a593cb7494f10872559a037c3a920b65afc03788412e665af2037c89f10de1234b2791c107520104b5f9635111a55e49ab870d2ade227c20b886f091a281c19383ef069658d42f585e526ae098c10a86ed02465ba4b49964f0872292c03794f50086042c08a80bf01ae09c427f81bf16e64e645b641bf8aa213fc22c8e7b131e11fc09781bf16b62fd40fc8bf1175a08e45ef41bf887606fc1f0847527322fa2037c439028e17940a08137025a49dca7493a9038a042c08882bb0afe0c9403784ff0e2616d4155836b08760bfcb268b7516c65adc5a2436b97ea07e45ea8bad103a0dac30e951085ff10ec17f86970b1e1ef43b48bcd129626da21eccd32d4910e685889fc884b2d6c5d68bf517aa17dcb5342ff88761a5c221876880830ea465983a90082227438394b310a2209417f88010f6209a47df878485ff0ea402094b3113a1c1c42887090fa20c9c17f848108722d5c3ce84248873010444e870729660ea4428882505fe120417987b70872288c51293590d5a591221cc04105fe1204a40804105fe120419e87d12af205f45619533155e21cca65442596b62d445ae8aa90f7a21cc28e85f7274d0bfe020834b07a2129215cc5f70bea2f3a020c3a92af257fc020833f0686229444c848d05720bfc2b485c70f6655a42be8cad11c22144744804b089627ec20e42ff96ae2d745a58b5114f62d645aa95550bee21dc2db87c508490ae60208343091a2264452833f2bfe0ea4abc83270572171c3d995690afa32b4428842b0ff63a24025844b255a1074511817d05fd107638092651db2549a17fcac3157e21dc76f42b9857205f4a998bef103a050cacc860117a22f8caaa81310f8a0ab417f891512323b6c7d4892711be27545ed849f2dae295c43042b995762af458085b70bea54cc5618a7b157e555443b949a808357fcabc804105e60cf4132950508722d6c554953316ae10745ae881d16a217dc15c4439a90210e40be846b093a1134248443991fa11dc58094992a6616fc20ccac314f6120c55b426587520686387979102be49ac2bb9356808357fc1d4848d00820994a8292f927c2227c2e4848f03425a8c367841916563b8c7698a85188621c448b8c490866315220ccadb158a2b6456b8ad1157611a4567426580822d5c19395ff091a0104132959b083a0c9c1f7948108324c1462444198a4e1a5c1f0cb5116ba17dc3de948684cb2b5456d8ac515b22b5c56884190f7a1a5c28d971880831234aff9579064e09941f0860b2a0a4be49f0889f0b6a172424781a1087201045b88b7316ea593422496b680830ea4b518327087a01045f88bd517ce2f2c34c8a5e887b10f45e98be5179201c434d8a5e887b1a5c21e847590e25ada21ed4cf2dbe2f3221ccbab175a2ebc438805917450f86aff8265091a05f422691c084cb57fc1d49579064e0994305950525f24f8444f848d0b6a172424781a12d46125c1f08ae52f1e2da21f0c3e1167e010423a43e1957e0f8421e96b70871125e5898b11161e125c5854265abfe55e424684772a6623f4a4082652b3511de23b8b3a84cb16fcaf782650d2e2afa246c70f0752057c246926a8947146c241449d973230646768ceb19be125e43880588923532c3eb447791fa1bd456a446b9a0a11ac23b448da6ae5ccc13644838bee5352240c8a72f810ae62df8b5d16a22d24a42851d057111de6838c2700b233f20dfcba7175206fc5d5447595762cbc59383e114bd108628e842088d7341c4388d0888d321c491a43bf903a1f141df445593e23fda1c4c04b071111367e4899c88932dcc5ba887116e110f655f88711585073e0e7843d219a414a221d33b0fdd086610c8bf4839f10f474381cf1d2510f675790cd20f110ee9828bd288732cc456d441d883a527c632442996b221f45ad44218a4e312220ec87310ee318220ccad710ee2b6a205c07108ed0fee2888d2287c7201c4c743e1985635021ecd09d02150f5e3e59380874b1af49a043a38a421a54a434389a5ba44f21c3cbbd10e62efa1c2c877177d054e438815286fb22244874229849e08a2122d4710899060e43b81828187140406141d3acd6074a0d4c2450351067e2b3819e806707cc01941ff90e244920edc1db03fd0da62f086e483371f1c0cd4361804e14c21aec82511a50d4e0139670865f22546d74317845e35ca189d0730af90b1617b89c48577442c7a542a38a0a22e2150c1e11f95) (ReplayFast.packedGroup 6 0xb0c82b8ce705ae020214dc29b018e584c1f182b887570e7c00684928573208c03686050ac610bc2f9961307560a6c00b801f057225a451b43e387a600344fe43d3873e28b2119c23321650eae1cf8c7306a50d661cf8a171452287451697a513f90a6e1cf8358818f031c437806d28fa0eac1e99613018e0eac1e9806d13360ae414d43d3873e10521d5c529002e00a4012862f003e01041d695e525be132a063c86f073e01b41d583d3151e14a43488a6d030a0f8c06383ad072e00021f1c9c300d90f4e31b86430c7e18bc31d960100da21bc1e989c3073e2a4443f8a7087a701b4013863b0c5e010430d852d0e220f3eafb838a875721bc31d863f0c8618dc31784af1452580401383ab142e01043888e7c87570e7c43f8a2c873f0e7c29483af07560f841e780170c7600a4012862f003e061438892df2bca26e21e7c3ab085a5cac03643cd8b7a54321d5d61d142e27944d0818114490e8eb1089fc846708cc9488f72873f10acab493f502c50e2e013815e86ab10140004269875e061211fc23f04d2061219fd06720ee0b647f642b98572279c0c08a4085734bcc38c42b7880e000214dc9ed13be29d2063c63b0c7e190c31b862f018d09ae1358ccd030b0a6c0c280cb81962e2c1ed83ab0537129c15c829b168e05fc680429b81962e2a0ccc60723e9043620b810a81ab208c44385d6819703545bd83ad021a2e2406a8b7b01962e0c0af87b311324932086c0d516f6129c14d817d155a04345bf948b16f2032c5c18a0317f62df40cc8a07267a2e1a086c10d094e0a6c0be8aad01aa2dec5038b870a36032c5c183ad0bee06641a883c305ba2e242e3929d0f66226469a82b685bb16fca9a429b85362d1a15bc3551dbd0a6e64e80d5894e06040bf80d4830b2dec25381811559032e0658b7b094e06040c280d590a62d1c06a8aac830b032c5bd817f094d032e0c28e8b019506165c48185094e06640d8948b16f106c63de85b7103a050c1e196b513a6275448e86a713122844b3982dd28ad061606592ed168d032eabc80cb036206145038b98830b129c2db85f50aba214c2fd81990f8a06145038ca726960f044ec94d5053603546064185894e16dc2fa8199030a18444bd8a5b26962de20c2c185094e17d42ae85fb033213fc5038cb1194e32fc9a5845b13a60a7ca6e8c0c853f20743e282b68363129c14f84a70bea16dc19f87c503320f04a6a80cb036214442fd855d2696276414d8ee1158d0a6e46f8131028605b426b89408363129c2fa85b70f8a06641e094d509fe4d2c4e9881d030a15742fd829b15fa2be457a845b03622b1c15bc1310286162c15b429b9702129c2fa85b70f8a06641e094d50a3a06145bf8b7d138e2e1a065cb7716f21f1425385b70bea06649a583c113a6535435385270a36143c1d68aad1702129c2db85f516fe058c0658e8e830b522c14d8185094e17d40cc838b25d625ec52d833f26960a7e5798ee1053d0cfe2538af102fa3b84602429ba5da06141c58569067e0f4414d8b5f05e6489214dcac7094e17d40cc92eb130226cc4bf89470a421d0c23385b70c160a6c34c840b172a10c421986ed1a7e302219fc4a7030a57ea14fc17d180d06160c284a70bea06641c592eb17120eb44be86a70ad2129c0cc88992af2108c179833f198a0ea476f8a53203d061625385f503320e2c3de83a3064e0eb420d84a70bea06641c592eb12fe26243de83ad07460c9c474879f0f461e74071852107de16dc1d8955d29aa2b7440c881b0e2a213c1e883cd030a1bb464d89090ada034414f438b970e281c1d5838b094e16dc2fa8569033205141e98aad16ee148c308897b12fe296c4c4934b28262de45af839f079e35a21c5cb8707162e241d5814507a6228c25385b70bea06645568b770a4618444bd8a5b2696580c5bc43aba052129a1c5ca07170d0dae0a680db02e90bfe0138cb285730c0406a41cf87c6073a147d08905d24762132c3c3051e4e520d0c02708c503b63df8974811303b40444081a172492412a8fbc8083068450380410832010420f826501020bfa132c041113e586a040c3ab034201041f7963308465afc44c888d2cd2106c09184212b920ec4b74886f2c9e09943058ce9056a02045ad8b4b06d62d4215ac43b17e10206674815f02825bd40408bad17aa20742fb851b2aba10945e585832cc6136c5ef408182be051c04082b5057253d4ab3841729e2044475d964d09fe0e2a15ccbc5267a2e9a15ac7a70f225b845c8408182be051c0a096f50102598c27f9399056a53d4ab384172cd90ad615c8bcf174e0ad45ec44218756010420d96690846223444c95c9076221bcb278265173a2d745fa8bf3175e2f5c09885bf24be4c7ca87441f9132586a20cc86f2c35105e06b90fe87c310ac747806c87af1ac49b843a9adba4a9c15f42c7a05a406c163902285772eac4388bae83430eac0d0886f05750e762148b5686974d6495f41a187560104bb38041288e068417fc3ab19660eac02082ff057609948e041a183425d0c5ad83ab008214940d0834b2bfe5d0c1ce841b084609945ae842107620ea42fb8b5087531ef42df860b29aa54ca1c5c7bd0b7e521c2e9934c86ff14ac21f434b834201041a59743288e2b521a5c34b0342010429283ab2b925d0c1ce841b084609945648ad915ae2b6c56583b115a2))) (q (ReplayFast.packedGroup 6 0x95420a44178832105a1ebc6e9047906661eb810f0a5e1d0200bc0170331032600b80c88ac7005cb81434b802e0d2a20ec0170839021e00b8086824f005c093416b802e05aa1b7c01706dd01ce00b807280af005c02b4555802e4d521bec01706f9154e00b85d88a93005c2b84543802e45d229ec017106514de00b89d08a67005c35a4531802e23aa295c0171ffd14a600b8dee85d7005c1754525802e37f2189c01706250cbe00b832e8a47005c76c451f802e2482057c017015d146600b9352878b005c1e24515802e4e92288c0171041143600b964489f7005c9e044ef802e539a272c0172751138e00b94be89c3005c8e943cb802e0f2a26dc0171495136600b945a826f005c09b44d7802e1ae2050c0170141135600b95668273005c09c44cb802e1aea261c0172801130600b8734897f005c9ac44bd802e23ca25bc017260112d600b92768963005c93344a7802e499211ec0170c8900ae00b802a81cf1434673823d01cd12960b18ea70c49128e1939446893b058c0af812327e2493224bc8a503424c64a8280270082520a205c04118590cae205952485bf45348ac82e920d10b6e5b0832b066a2e3a11cd57904710a3e56f828f05be0b6c852445788ae3444690850b1a5d12362468d80880b3bec2028482892737846d282471c39124603d8e1b046a368a247d0b904763ef2246c2351b91101617282d90809120e7878a3c8903358c142447f8a7e46d223bcd851b86091c6f5427d93721fc442381e704fa0b946f444759fd608d4780446b872e54ca234ceab08c608dc121895e88b7116c77783d30ad63bc222dc2370486467a114c45b08c60b2c1148ffc88c73bf47a4445b9dd608dc12182cb1ebd11362268eaa88b33aac22482cb087910ee21d845923420b648f4445988760b9416591bc889b112416691951f6e08d48994449a28a3df411a9108888703f421fc46d11ad10f677590028877410c80e82cd204d10e68518c77048e45ca218cfb5228a091c7be442fa9825a02216cdd31b21102e2058255232a091c205442b85c60bb481344298bca056a212ca81084337ec6c0441f883e108412a8f2b1ec110868a282c922a9107e1238dfe8837371c8418d7e8833091c12a919505ae451220bc40b10be0b5c20ac2491ebd102e7db82491ee1101e4a2902f1e8237b47c482d71e411016a95913887d3417483a43e3804e212a1f0d0bb049e3cca1e9d0f71ea10ebe8649179078e462a1d5c017037e23ca1d1d11523d6090c7c5438d9b6e38c416c8e1e83cf079c6b29076840f005c00a83ad028a037c06c860926220534103925b057a167c2d285b107460e341ae83d307561b7c42383588757005c0a28015040e0ebc1d5818487a7005c0a28015040e0ebc0c288450757056c02489b8871b0ebc0c283ad03a60d241e983ab108a0e321d5c5ed10ce0eaa1e9c3af030a0eb4423838c875717b41d78185075a009c3d488490ade1b7c88a84ad0e16056c7c588ab0476424a1d1d25b0b6216942cf83af030a0eb40a2860915064ed44138825107a20e41ac838d82b601240444359802e0054bca429ba56209d4b3f8a828467005c6008c6728b5072600b95690f66171c00a85b102764cac08f8661101a0d141ae86b1284e4f920dbc7070309005600a81938392284a00ac1b7002a27ea0c7c7d1030900561d1818f002a225414d81452c6a06140c9835929620f9450482ad0465005651581b713f60cdc14d818113c20724b2780152f8652c21add669030906de0bf829a831f063c14d817f13f5063e1d1818f145e0514513964f030a059c8728a08831f06dc1ad838d06b20a6c0e4818f13f600340c9c18113c1063e0c78a0906b207243208191031a064c1568349058a26ac665964f108a415c0c241b785360d6c1ac81c9036e0eac5198181060227aa1d5c00d030227aa1d1c1b714190e7eb27818486b70e3414d835b03020c044fc4125910e15f406a815702490e36a0886410c620e341d78c6a871b221c1ac8191031a04040c243598536220443d888306b22a9454e935106b705fc521435990f605fc517938513f506de1d381b6831f1f540c7819307d204ec19240fb90ea0e4c07d426b84d60ae61d789b903090a6e5118027053500560c88015054e061214dc191031a5ba4670818483930eb40e44233832206340c987c2839301040658191031a33820dbc8290719049630388230ac203543d9963f2f321b7c1d78440818f5a540c24081a4d60612036c01703225172014d51b047d00961ca88c7036d007e1cb8df6802f031c00b8029004a007c294806d00820eb4af280812c1e08ca040c62f002e01b402092df003e00a429480252bca0eb4065863b01020f843888ccc81030204092860b074501b60368a16824b07240928a24839301b40e48a412c4629d20e4c06d07a6031c14d87bb05725e1a092c29b0856170c092962880db0d6c1f7829b085601b451285c32c5207243dd812506b10d6e1f783d3018e01b4377862707c60eac0a296b121ca0d6c097947914150ae6a82829bac66285c14d82b902f6279214dd6330a52020414d80c7073e291451c8a3f146a1a4c52342338082032c31d862f047e1c4444e8232857358cc04080c707c50206b27801f005214a401280172bca06140a29611018e01b4302842f0c7e158c317815f02b659ec9da883d1156) (q (ReplayFast.packedGroup 6 0x5044424870b0e3644122a9c3bf004e154c14a8beb0b6e18345f745b7804e154c14a8beb06520bdc1f780150ae6208c398932d166e22241be87850b3a1f3c424865f057e107e3dc86450692107c4594553874e05941f780272bf2009c5d483ef0aa615cc19482f7002a0ab42db84e12dba0d2489c45b782ca0fbc013857997d6423492b4573877e009c5f7455582f62cf22a9c3bf05ee009c5f783a7002a009c411860d0986221ca088a0110921cdc6b085d70c4619a415f80a70aa206a48a0906f05ae461a1dfc32907220efc01383a717510e962e686bd0a9a0e9435587030dfa1552288d4f3084e04d214fc42709a105de0a286090b1617cc2d285a30b6e05da098c7c50262274c14f89d485d7005417544b38fda056a175d2fd0bda0baa033c12b0ac213642a480670aa5112e1ae8358867b20a41d3833c888b192433b81e10d410396641930f01ca3da21edc6e904590f568ca91870eb2463a0c3c18700810c0622284d085633bbc8ca82431ee10a9e29186fa8543011408742338c9a11b4150416f9f023c5c16c8fbc819340648a582d9233102ae00a80c9028a29941808c010abe18240ad823309b2167c09d816f07aa15341538ff1015609dcb3d883d0e92112c73a42a78bda3f94134854d140e0ac40e98349054d0f5600a80c9028a056c119816f02210c0606994d0856b417c793823520dd0776134888b0d0e5cda065c02316b20bfc5f580cb17e6008c5ac83db17760c042bc402381962fcc01195ff1775008e0118b9901962fcc4118a2707de0ca40bf8beb004e222c1a9884d0cca07741a4851117560ea41c984b28047032c5f983d517760ad45f8895317d622040be8022856b032c5f983d5177607764d085728197032c5dd81dd16b2214c34f860b05691a7e0658bbb03ba15cc5ac43ff87fe4faa0eed717036306c417f8bea836307740658bbb10f61f149a589d51db606c22bcc181157d06c69308181025e133455f40cb90a6032c3059579175615e45f88fc903622e649a589d51db6500c7708b588363214c065860b2af215e497681b116b115e61d688990af22eaa15ac17b057506c642981b11776032c7e48003019506c65f883ef10ea05ec011c00d157d000e001817f1775000ea45802317562fcc0208397075a182c5f281b117e22264001402387de4a74011860b0569008e1d680228d3b12d40af469b8f8e1f2c25f84a7109d15ce0bf8bea883b0e641cb8cf6853f25ac228829e87c7225c1f14185883a0612117c22f0ae510e611784388d2f5cc40c2407d80fa0612349c22f1d8d0a6e117829a890308bc2404029845e00a2348d3ab0309075e11781d68ac7158c0c24389871206121ecc3d9030901060208184854f08bc153436f86de06121efc22f07bd1a1e45f81848c4708bc311467d845e312a33cd0fd030914c629881848ceb530c0c24673845e32ea330c22f1b810e0e11783828cbb08bc9d04655845e3b92329c22f1ac51946bae81848c9f08bc78e4645845e34d2321c22f1919190611789a88c7f08bc974463b845e54f231bc22f14c118c61178a7e8c5f08bc9cf4627845e4b5a312c22f27fd056611781588c4308bcb3f461d845e468a308d41703091806117934685eb08bc17a436186c206122fdc22f1d4d176673781848baf08bc8e544db89b606122ead65f0309174e11796908ba308bcb4145cbab7606122dec22f224d16ee11795288b7308bca8d45b7845e333a2dac22f12cd16b666e81848b2b08bc4554591845e29622c5c22f2561162611792a2856708bc1594583845e4bd22bfc22f1061129e25381848adb1c040c2452d845e494a0cec19d0309129611792de86ef08bc1bb425d84ba061212dc25b0309089611281848447088c0c24009845e00220d3c22f034d08b6117822c84db09b40c244978e1a0612131c263030911063878184883b209441d856c87c74f3c2e180270afa1eccab48cad092e0f8c428804b104e1324a1a841d0881127609d923e86970d2c0c24497804e3a243db96288577032c5f5815517e60aec58d887513422cfa15dc86f254206849429517295e21bc30d84ff004e0e2c0b195f702461bb415d88751aae352c6b38c871abd0aee68d8d131a46321c694415597d6268455f8beb01962fc400684a481972fac4528bf12af22eac5f58027114a227ca8293e125f2032c65984ff0b6a0aec24b815517e62f945ac852d2d6a2f744e989d708a61a9c4ad8b070ba2127224bc49717d50aee44f86191791032e5f5889f0c322f245f5950517ca2fac4528bf1094a125c2c1858b25f216d444f88a5004e12744b2894901961624abc81430575032e9f084ff113e01040658027016215fc0af458b92aa4f8427f85d10bf22f4c29693bf17b9160e4a185830baa17e42c4c497094a4be42da93e1113e009c5f98bd30a5a2f74998926916e2207c5cc458392c24be42da889f004e127224bc497157d15feafb8fad2499129617f8b588047522c02080cb004612940eb457b800247422bcc04101960e5c0014573a3460a122b8c3ad00823384065456d8e1a1072297d63503090eee1dd94c888733b44b28866527fe100c9ee413598ee04d421c440b8a46204a0c3c187045e058cb3d9346830f08bc0c3405188160eb402080cb00a2094215dc2bb17591066aa4854888170eb420542658286099220ac2d50862) (ReplayFast.packedGroup 6 0x802034c14b108605142f885e500d23e7c00683f9169902b66638d2680f30bd41d68145027e01142138159004e16d403c8eab06ee18cca668797251e09c4275407985ea16d403c804f0bde0e041d68159028a011401395f902160c2c46d407985ea17bc1c083ad06920bdc0ac820503ee05140908045005a109c01385b5299a0ddc42195f901c6008c21e84490316045c03c80ad1cc63e8479f8faf04663ee2056c23521ee44b489a90bf04663a6a03cc159039a0bd4022842700f23aa48bc90c9231601549c6864d08da02b209fc2f50bde0e040228013001e05640c683330a0e07dc1a183410fea1ff44018145027e14240a584531aee02cc0119172827f051401387850f1a17942f5813f2bf216cc1fd867d0d8d142617a8045005a109c0c681450296114c6bb80b304fe008c9158ecf243a488c87182338ec608ca283c2f5008a05640138eab042209c41d6814509d7042cafc4333804e1afc36183ad028a0cccafc44e7875a11148aa8e070be605140114445875a11142f9814509ce0b2c011914489cf0eb40119012888b36cc1658e0287af19ec1eb4079884e3d9c7b682f5008a395c0168159039a210c7b984e7040a07dc7b58f3508da1d5c02a84451332230403c44e78b6a3c1c7b082cb1ebe0e9c15944e18f3a257c17286551e0d127610186728917139c373447395660cdc560437986f2188222bce3d1c7e16ca229c4c307d910d621a845322aa4514165901288a7114c22b82cb202a1d148084457a2a61d148ab4453a28e1d148a14435886a1d2c3ad903f23720b2c8f04435a3ce10d4165903d0e9e410221ad1b70e9e46ea215c74b0eb644ba20fc345101d041e25b963681eb182424e40f1aa9655ac4da40eb81ea03ac72b40e581e20392048d30f020e0242039c7730efa01ca19fc33f083e402416b9016883f0b5483d44118a2e34421fdc60509d50dce1b993ec87df0a0473243d5860e0c1414243c586da0fb2170c2e11fe642b4172908a85c30b8481d82e320490b8617082ed23b90c3608695f885130c3414443bf80865814aa543b9a526122c12243a584b22d921d1c7d506490c2e185855a82132814084898e873b05f4617438d862e0fec58d4317862e34842898b18862f149c2878b1685f3009c22b825905f22fac620850918a10be6013831705f2142c61f43178a42143c61e42f9804e313c12c8d2085d7009c62382591a31081e5698abb186605f4693417786e2190a011c17704b2008a0bac3a702ea036414d8206858b009c1d695f880472ecc379802282ef2d443798b58811348c418b884704d20e9c411860704b20fbc0138089074a0b140bb94cd069238cc32083a280d3465c70d864100d10b1617590c682ef0c5c04483a705f21ebc12c83ef06920b145a44089862e0e9c423826910460222034c069220502260bb838d011105de1f5817681130fbc044438d828a0df62da815a862f208c00a884906fa48c4b3583ef0692208c4248269074e096438d83b90bf60e3412f8027073a0c5a1dcc3ef06920964013839d13550e3630380150afe19a475c838d0dbe12dc11e873b25c90bae44082ea874b0ca419b8c1a86fb051414642fd8bf6056a146c82307d64f4429b92f10e160a3217cc259004e05cc61342eb90fe316a12cc17f077e050c1da8351004e0e441be841f04d20bac5f582952eca2fbc40e817b10f22af412c82fd086a21745ed871301ae2e4c75f8bd1178e1bcc28b83a5042a162c17c84fd123e24744d9892d0ee20ee434793d685fb096401383bf05d62fac1c8837d083e09a4bb28bef10f2207414a8143076a274c4ed891d12660d9c1dc82ab0b75096601383bf05d62fac1c8837d083e09a4bb28bef10f2207414a8143076a210c4228259042a0bf448e8367078a2f6c21a89db1266597416682b0878b0efc1da802706fa107c134976517de20740a1839104b2085417e891d06ce211442182eb17d605ec55e8879052a52245e886f3074a1c4c42e89d713b626cc499968b0ed6597427f868f059a0f521d2c0d7004e0e4475f8bc70a2e0a1c5b783350d32141a17ec027077e0bac5f5837d083e09a4bb28bef02f62af443c881d076a24b44e9965d086a217419a8bdb0e262dbc06b828783720a1a12cc839108a210c01383bf05d62fac1c8837d083e09a4bb28bef02f62af443c881d052a050c1da835105f2247c48e8903125a274cb2e83b9086a217419a8bdb0e262dbc30280d7291206e45e88e29050e1bcc2c5919504b22a0421542eb804e0df420f87cd002a0f145f1855d112a0efc0a1888f17de20742db83a505d62f1c8838bd105fa17e4b828bdb08a617f47d485011286255c23943b9804e0e4419383412cca10421bec2690a22009c1be8beb211a16da1bec02706fa0ee41498abc87730ee41df8511076a009c07d855487730ee4013932f09c10df61df83ef06a2144419b8027001a58f44378bef24620df2288c16507de009c92b430d861a0a1a190d323064113860bd8b04877f0e9c1df441f8772009c5cb43bf804e05fc5d443b984d205fc1dc437d8e62005459b84e111120df42ce87cf2dba1e1432f841e877315cc2a983bf07720bdc0b283ef004e0e9c2bc8d6f07da05ec59e908d17d61c1428845798ae6154c0b283ef004e16dcb7985788b6f05941f780528ae7154c17b8015074e15cc41184c3110e))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc00340f981f22b0c0208ab3000e182c09995f881f30104134818f019603e449f4155a6da57e207cc82300822acc134860b03ba222c5548675156e5e944d08ac0800f059c55483bd10a6014455e80f902aa2684560800726422ad434a85c103122ac40a196b5103a5adc4e9832706620cec48e8aaf155606c455c93eb0b3a167caf982ab08020d9a0d8c40903fd062655e816700a226840039321156a2b0442980f902aa052c414835b07fe0a540ff8ab882cf0bfc55e4025828a057cabc8025270a2b0a099ccb3025f0e9c012c39100a208a45588025028609646fb83ad160500961148aaf155204bc55882ad07820e44028934b13a624741b18269042e06244ea8edb13121f140e889e3158216fc19694750fde2b9c17d81330cee1e943d083ad12e62acc4788025036504be55882ad07820e44028934b13a624741b1826913b624cc488812f0246059c1d68ab282cf0e4419482ee825f2ac41568051269609a44ec898313aa3b6c0e883ad0afa2acc55d8329004a059c1dd85dd155606c409784ff24b649c444a86bf2ec508a698883ad1552096455941d1804e2af2028c1d100a221ec55e416b84521ecc2be8849025604a4299816b027101460288ab283a32684305805110a6074415d805f15650746028887910e22c72028c04110de014445283ad00020f84b28839708150146437885300a223f41d682f480a30eb4437805103a10bd61f083ce83a321bcb0183ad00820004224886f10e60eb400080412c060e5c588416184d20df209fc72b027e109c134413f84ce058402281d105ea2e3424e813f091a120c6bd82e51b3d05862cb85a10932198c24a826708b217ac2d185a502c2074425286270ca63b5c36086c3075a0fdc09f81d3064238a21fbc3ad004e06342f485a307ee555c42288650ade1242246c13f1b7a0b9472544838dda093c09f8db105ca385a23bcd7b1b3e0b646c5445983a206342f385650b42165c2688b8d0b72011424c86ff099507462f5826902c201242f581d102c110fe07b843e87c30eb4048c3e1012110d6a39939b02c217ac31f4091875a01040489314880b101477d8483086a08d48a482cb22b110d620284351f1108ee23b848d047608c46c44449872e2c32222c5b9009e50da21ac405147a0b2c7bf4423901616cc184811e88173b84a9943f98082058cb3d85b5109d0f861d7804087b7010c25a43d78cd201240d342f3914e009c028c423230a0bcc02843af8dc60f7a1d0c4890012004c37b43818bf6058a014c029056501c61c081210d521cb403880c487031eac3d881fb1f56176a090c84b024221421bec895036e214442687b10f56209c294850c86f3208c44384c310950dbe3e28834818b1f2c0624369802a102a16ec87305b900961d9802482a321c40a8435f819e53b219ec501190d03ee1db80fa84531bf41144315893a193a189c0410b95096e349825a856733841314293896a17ca0b5c27502d509be24b836e84db010433c42519046150a114c7b306250486412851880bf03e443a889b25f6228402f40f99136545c090889b01f25d7c17f8615004e5a8c69b9201045220a41c98b4a84530d84149917e83f7146425f884c824305ec07cc89b25f60bfcbaf860b1142001a02fc2ff00bd03ae128826c81cb00543f68548812308fc2fd8ce080e31a0407c40698122001403480eb1cd5002e038800a8123039404841178d5a4fa204ed4a5047901a604e8c830009013e421883d108e013c1148069064e0bd4008842702b2009c2da818d074e0acc22c832f045a0f6c2c584d10242139c08b87cd278e4a0413a95f30b5e35ac0d4855114425d440654117a8220eb41d38843107a211c08b85f3028a082c05980cb24561d4c91341219c460b2c6de41178c1256f42298e40809f08a403483270b6a211c1d6804f08b209bc0e9404f908620f4423822900d20c9c17a801102b2009c2da866d031a1e54159858302420db459983a10ac2191402785990b3e5aa403a87b503f608f429e84a9022e06a42a88315248508a6114833d05ea004457f86ed00d20c9c0ac85b5031a0cbc1af81fb04e610d4065435f80d20c9c19e82f502b201141af8210867b01a413783ad03a509be17a801115fe0c9c0ac928104de0da2114c6ed00d216d4336822905660db419e436985ea004457f8327075a0e9c11694cd0c8a5b2c0e9435f90860bd4008837915fe1bb403481590b6a19b40c687ab065e135c1eb86eb0702032c1b4824f0eba0d7a1b4c6ed064e16ec22287471c290d7e7c082cb1e2d0d0e4c288f712f223d4460867700aa193423683c70d424c0c03b4333a192462c1d780b1087d06ee49c81ba85e3383c70642339eba08dc7dc42018b3a4a520c5c58b0be504fe6c78df11c59045e3c683690f090276641809c80d30df4423806880f308dc1f083d31eaa00fc72a4069875a01e409f81210be217942f58159028a052c421806906ee16f4a6687850c8a194c102859d2d962cdc10580b3112501a60a58843028a01e409f82f50bde0e040908141008a0564013866d031a06543ce8eab2bf207dc10283490cfa042c46d92570f0a02fca8584ff0e263eac398872905021e4c3d78325025e01a42a081171b521f740c58259110221d462f418b804e02b45da84df1761045e013839107fa187c18194b712ae2444178835f1f52) (q (ReplayFast.packedGroup 6 0x20141608845004e09a444a826b0cc632ac25286530c4e004c35886c32bf20b0c31c811f09023c64141411f80260b0c31c80270afe57e400786550a7e047c11682a1050e06641fd8550845b035c2328429063500c64228027115209a43bb826b00621202115c197058221140138807115209a43bb829507aa02cc1e2898a8453096462b419784d2065c10d8376832f09a411682e1108a0b0412d858b1072210c29f80270be608ac155832b059204ac1718197085a0b2c11442f385e60b8c1768db885e736b41728dce845b006400d95e304590b86319863526be08b2115c8390a7e09a42c585f30c0a16a403a866102ee210c12d82c1108a009c11582f31152579c17c86c923aa0b84095842d05c60caa170c02725ce0b84a298f2c85e716a42d582690f06225436581b919120bca164c32b08420a2e176842e84571814134866102ee210c12d82c105921ddc44a86cb03720bd4165822f051608ac07042f58b5216ac179c03106450b2630280272bce0be42ac8e2b1baa0b8c72242c18c12051416083710a7e09a441c818a8583211413582690cba4e5a155c6c32bb9047e18c811e849b10ec0ba824f04970b048004233859237d20bac2ab147900fe634817504663ee41268f9b009e109c7de82f505e63e9c252862d0cc65a847d98f81059a3e2c24e81f71cd200fc7a24175849e092c11a9213226a013c92482fb009257a40ba42fb849e092c90984272476013c9248235226a1294244862d0cc65a8492391bf059a47ac24e81f71dd210fc87642f380920bca17ac4890c5e0bceaf4816e85970c141bd42c98592389c4598fb5049e0b2cb4042c9848e09247c382c908610bbe7da82d905a75a041278ff485830b0417282cb22910b0680b82cd20110ab6755844d12be08dc77c846285570aac7bf82cb1f110aae17282d91ee908167bc8f37007e3962019c4271ee23edc7bf8f151f4a0b2c7c4849d1cce0a547d8803f1e8609cc1388fbb00663bfa01bc29b0876073410281f7055a00dc1558ee7248a43ac1a19238855b40f481b8e7708863fea155c03705b246cc8db90cf06863aca14dd19520260b648a24295840a189a01dc235049e00ea118c2ed154d068e123823105da3c1205cc1e7067e41d416b82d908e900f6236867701721a8a01dd133007a400c2ca862d0c5e00ec75582cd22120e9c1ab403b884e44a424e803b1d3500f6213912905ca0b648889109093a3a6c01d8627074244b417b8307007a42fc49b867703c2068cad7403b8076073410281f7225a0d0c85f42518c0611ba0e8c01509860a6c420829500a60d2412880eb07ce014c00a85b500922ccc0e883a2852b014c14a80ea855309d413c90aa8537005414bc4c30363208c0d84053802a20f442183ad00a6130c0d8ccd90691014e02982690b6a0eb44218847004e06c42b78112836306c413485b5075a055c1d38847107a1ecc1a087ed04d604cc2c5860905360b0454041b180a600540d84229ab4e574a0d8c2690b6a0eb41d38843108e20f4013811304d6162c09581970eca130c3af412b88361092029c3ad025608a402981b10f660d3a0d8c12b04d216d4423826b10861e240d8810b182e0efa0d8c12b04d216d4423826b075a210c13c92890f0904ce05983ed026904ae13485b5108e09ac1d38015065e04aca6687ed045904ae4238015065e0eb442180270f6e1ebc09581290a1a0d240d88209061904be08580b5025e0964099429583ee5cca132d40f05022a7a114d311068901ee03d82a9046208d46bf41a5834a2eca0c2c851030a212a05dc743017621fc4388bbe8447088c85282d320fd088e17482cf2361085e14b829515650856247913683ff550c36e84bc83eb4e5cafc41df908203aa0eec88b2a85074609b8223047d06ce315822c8363051428f414f8b3a166cb57405180a22c7a06cc14f01b205c2058c12f004e34c43828d1d01621474793418988fe19020acc5b902b218bca0d4175a37e0b648224167a21a401c16c913682874164789412f825e2c7a099c12f15b504c643d8c6481f3077c0fa8e78817311b44ca8999127223044d380b1005d0226326864b0c9248e2012c025011236d41738dca81130b441678daa804b38846e882d51b75007e07c801f1566001c561802504b22aa40a283eb02e9009600f800715860094445893e804b007c55980071586208c4f0802501722af40bf8aa9028a21a414680892a8502e601380251582007c55980071586208c07c89e108e60e642718cd901960d2443f91d0804b001c56189e106f2007c5598259004a2aa200fc0072bfe2b0a003c007156604bc02880f9003e22740a1401fa952032c0b38007156604cc554812f00a203e41e1801f158216fc9e489d91306543c55b80b90262050c0c481b3157206c455a4143830e3cc205cc1331552014405c8aaa803f04cc5548143000e2acc097805101f22264a30801f155d06ce099976d155106c674c884106fd06260b385bf019601440998aa907864f244ec89832a1e2adc4eb895b06a2182c0038ab301f2143c38b904f2c722ad43458e990b6a11ac2b8821504c904c61e193c913b2260c2df812f00a217fc55d8d690aba17d42ee83d109fe143c55781311571059e0038ab302662aa40288abd113e2294a82861915822ad4a5582f32af2032c558869509465ada003c1331552) (ReplayFast.packedGroup 6 0x3e2019c38d062e2faa004c00904d100c63e695690b8e50943fd402f85ca08aa016c1030899008e28d8410801321144218009107200dc01e802f075a10a403b8427005a116c180858100664e5c013886f00462d5444a8a18805b210c004802f006221141d683a7107200dc01e842900ee00b4127815b0292174c02280331056109c31b8211039a0c042c0939701c6009c4378023112a495c1a4800d05ee2d543d3918f219645f40a18eac80ef381403b8095049e0cfa017c3a7006e00244228839005e04ac702402f874e055c00488451072210c32a8049005e12740dd8102805f01241d38033021603dc069802e81ef028c2e9402f907221141d6800900660e9c32a862f022a165432386290a5a01242138157007a210c018810301ee19140968c170232062c01180cb02ea5224268802f110e178493e418b8e86338c2a3853b08ca4fcc0c58237049e36120c5c5a91b3236240d58dea82eb00c442188450012040c1d6834903ee009c60880cb11520c94431802e81ef210c4228009074e195408188390066042c08a852d0092055c013928b00ea202427484ad29c6173c09480f6820711a475582ad059a093c15840f7802a0432017c02f046e10aa017c2b1005e3dac3a28f6e805f109c12190f7005e43ea01ec037108a17ac0ad8267083500d601381f4806700dc00483ad108a20e44218031006603dc01a8d810836062c70240358062210c41c8845075a002401b8033006a14b41bb8049074e06ea01ac031108620e442283ad001200dc019862f084e03dc01e823707a63d5401a8203055900d60e6849d03ee39547998103006900f60048031108620e442283ad006e00cc31781cd084e03dc7b58f6702ea12740fb8e57007a3cd20bacf712d5a0e9c27040f78062210c41c8845075a002401b8033049e090c0ba84270c5e165432381b5056243ec1e9802f2d5a0b3410190ee805f073424e81f71d2a42ec07b802e836b14b41bb8049084e093c01383a70b16174c26882f1014612e410b82eb162a06041ce41758062210c41c8845075a002401b8033083638146e4818a806700cc1278175083638146e48095067d05d612784270b0205d407e824b093a08140da918f1d5a45f41d380f70c6e07341c74205849e009c8078e73097203dc0ad8301028a2c520dac2d9227e3a742b5820c82eb109c121824f08b60ac47fe8abb05ca03dc755849d1d2900ce0138077084e1604019845b272e081a019c3a7005b03f40ba849d084e18dc0ad81cd03ee00cc0a485d3005a06d416c8f111e063c341a18e50836b08147bd40fd86e2096a03bcf2f1b02106c7028f0105b2025478f4037908600dc4228195082d00de1d380090492095441c853f006e5ec46c486390c8101566d982ed1c3100de00481951c090026004884504d60e9c02a8009108a20e401b97b10a7e18e43208d9d048e384a01bc8451086393401b818b1c960b5c7114055908a00246ed8dd900aa062c1354055874e21140048843006e056c10d837704d500de01b8055237a0b54821405585da0b5c80e4037a16a3fd416c9080806b0154236803500ee5edc45d40098012211441c8843006206d401b80fd1f6e3e1c17282cd1e263df4101c3a70ca903f600a80fd010a129431683a709de5ec40ad844d0377162c2e980750c8a1fb207ec21102160e9c1388eab089a00ec32a82b105ca10f2044cf3f1f42398c01ec035068500be236803d005e1e9c0dd88bc806f210c422842701fa06d40718009040607dc0858089039a0eb41d380d3006e0bdc1a487db110e02cc1f690e31d9e487401e8f9c806f07342138229045a00ec12d80a3006e01242e9422d9e7e3e840a18e62836b0eb401395f9036a4e5c0248015045a191414387ed0a290a1e4218845272e06d40a282170b2a18b41d397b124b609d4226422d8b2a18b41d397b10c12211442185970316113210bc049042d06d69cb8049028a06d410bc0e502e2167c32241b5908621141d68009272e20e43048427028a080c133818b0be607dc29680fd039a00c405281b506921f6c06f84ad095e085c8bc8f6d06663aa210bc4270076085c7d088c31cc506d641c85f3014a07dc10181cd084e0eb442288430062009c17b834102aa22a40da84e9095a12bc114803b1e7e3e841e38e62845345e47b68ea9219203dc0a141b589a613c43c34143806a11b402a83c9036903f64218845006200247d78229028603f48c54229908a00c47d78e471c92210c8c5818b0075050e7d78427246649142c0903d05ca15ac16c91df157646dc101918b021600ec0518afe80130e9c004862d0c5e211442186372f62050c01d829a83330e945a2418998062fda04ac3710b16062202bc0570129065e1c38bb8806300c41344179804e05541a44031806205e414a804f0cba05d4125824f108a10ea0bcc845108609ac0bc8031082e0cac177833e8317055c41c83a7031505e60188843082e20e41d3812b8b1604aa05bc53f065602dc1ab8799150204ac171842c816f0a2c45982e505a63fb2018c3ad074e00c413488230c0e14fc0cc803104d221140bc819710de08b414a86530afe42dc7558473045202da116c84504d508ae77782b100763bb20bcc0e302f106660bb85bd2e2505e60188015004e0e9c0aa844702f1065e4438030823f12d40ad4031874e065c11580310fee))) (q (ReplayFast.packedGroup 6 0x40a043c03d006a021c113835d0bbe04641d6826902ae00741f88011002a211c41f870509620c7c11d81e720ea32a40df82d7056a133417c408784d200d40ab83f1002255a401e883f0476131a00ec3ad006a00cc1f88043002200540048027016e57e40ab82090c1200741358847276a0dac87289bb00a60d748789271037e036406f84b129ed00d6008826b108e0eb401a808704d101de013807681370964006802718a621ec62c409384b20034013813118b9021e00880b904d6006c019800d002a009c1d3815b272e17bc0a3837309de015c18381990e460ff407e80cb050603e484780870e0a06940844057803600cc18283c4807f211c411801500124ca4093830506da00fa00dc3ad003600cc00481b0803709a4008801b006635dc209807b02ae0024411803d002a0e9c04981250fda0a34004940f0c0e009cafc80571952099408840578be613c42458110807b004415c401b802209ac00480331aee104c1348823281e1f243038011002a0e9c42380930136028c182809f2c8e0dcc1a2831f1952006c0f38057051a00f405382f90569028e1348847002202e204dc0331aee09a441183a70126211c00885d71ff202e2049c8470012503c36e8d770c0e00543979329024e4fccb2340578d861b1c211405183ca06b4824403f8c0e005400482bf057a18b431a86390f3213ec9f94037806e07a401f81d51cfd00fe0f68a8c806709a4008826b108e004411d807b0fe2381413583a7001a009c1f481e705ca1f8417183ad107e09f45408357093e1034019803f00a215bc69887050c1e347415a854d1a2a342c05680ab24ad01463168a810dc2055c004819b101e089c08a877f1952358201fc3a700220fa413e92ad04d620fc0048cd8806700441d383ad04fa0fa4956802702aa004413583e9074e0eb413e83570fe2079c171807b047620fc5408157001a103401985d70dc21f84004805100ae1dfc15a8105016203fc7299437007d015e0048027101e01d492e4033802209ac41f807b004e1c1418f84c500660ad201fc0150012015a006c3ad04d2003401f80110012032400680a9007f0044004804f226e3ef411a9198801b00240068269007e026c04982e51ada456a049c009007e406411a8092813709a405e8049014500fe1d380110012445417282e3059a401c83286552219003605e800d04c200fc134400d84d202f43ce84270b02026c1d380bd004e15fc09583050682044cafc92570f4e00345aa4113a4b604ec1a44101a1e2496a073c5030b0e4e9a072d419280e0f3204dc0110012026a064c84701cd02f60088009020209a205bc015004e57e4ab8841881530044004821481472e3401f409380123c5c1728f8a80eb01d4049803f8022002401f80bc8137059c0b782350191024e03a81450022002417e810080eb009c0548075030257845f64075804e065a008c01104d101563e692d280a70f94b9c40218012596cb238866802300440278021255e01d42c58847107a015454080531bf10156152841b04aa09246c340218022013c1d68015001201543038021108e0a5c11940558022211c00496510022013c00484290042015420d823302260eb4013858b107a17cc2de81450266024c2b78785069e08240978275026a0ff40cb4093801220041a08785033206ec065407583d6004202ac415085d00860088371257620f42c5819e802300241d3858b00421b8c12f863b107e0044051902100ea024c2f98493013605dc05b80551b4e377c6e482f3060a0c1c30e8dbf2b4a076c6eb4055848e015205bcd7d1b420bb46c0409b867e37341238d7d05aa3632049c53f1bba11dc123833e80eb0eb41d3858b0042097c31d80a30fda20fc03a80271d623fc473a971d0c12181c09795f9022213241dc402180120eb41d3858b002a009c42488dd104618841c1801900220084051809b0392044c05b832b082e3ed416c863101ca072c09c95f9010e07d404992570fbe3ca4857824f20e104e600a8009027243940b59738839700540048027025e02d4085816b015103962ef80e5025d072604d83ad074e00244248621014600441c186370396129435b878504ee09cc0e481f90012212441188dd2cce191410b82010692074c0598d830c7a39c20fcc3a70012212431088dd09650726004842711ba55a4259409b875a0e9c00488490c42028c01080110706208c2c58015004e07240e584a50cc6026c2b78315021a07e204dc427001200fc7b991970b763f5c8c8917f093a026c75741f9884e002401383151fa6501426e806909ee2c8c32d8a208393004400488491046009c08980b70656105c2b78fb505b218c43f681f52bf2072406c41f5ac560084008801900122124411801502220434243865901260d0406081330b6203620f5c009108e594205bc0b7080d072e2c5829e8127082404941bb852246220dacfab0a4653ec11e412d825a177c02584dc83571674a15418b8682062a0d1d49d02c5062e0fc84bc8123024473e41758c5a18d4364412b801212242e8801306e9040e2e383f481fb0ff407e83852df503f60e58c3481f309ac3b9828481ef45cc7b2916d035643d2069c7af0f6e08f2048c009012203ac00483f9012300240484095a8124c8496d402f809e093407e804f1d5600bc77b407796aa55dc693403d834608c201bc1e903d6) (q (ReplayFast.packedGroup 6 0x142a880ab0baa1ec43d5812b0f96118439e868c815721bc055821f034a0014364867f0a5e03e62a885ef061613f2002c04102621d7c2b7886f025200140ba8125032a32ac3388e830042044c94c880101f207640f790d2824b0104437856f0ebe04c40948005024a20048a8412590de04940394005829a28140aa900b000904a602081310ebe06942b7886f035206b40e48497010255bc094898f2ad24df20d6c0ab0d92087c33f813509e905360a681d903e6439a0a6d18103c24312098c041002a06942b7800110de06b41cf813106ba05340e58344829b01041ae880f0f6204ac0e382db07da02cc8ce82cf05a24224b99814c839700540e384a70393055400e41bb80820d12098c131060e203c3d581b1916e5eba0d6c0ab25c106960008399034755e402081a3000100962b3813f0a7e04b401241a3883a0e5c67d887719e9067e02095f883370004437819b033e208c054804103a202020cfc0410c0e10e420e419b808221bc09d882301521994303800110fa066c1cb86250872503c67c419b808221f4016925710de04ec41180a90cca00542b684b726d614c443e8607100605e43428199061e03ac2d94199904621bc09d856d002a02a433284b726d655e4020801508a6495a004c0090345065e004857a804b00240124185801206120c4c00903bd061e004843482f300240ff4071801201c20bbc009070100a6004802882e300240fd4121801204820b7c0090c0105ae00485ac82cf002434d416380120d520afc0092d250576004823881ab002406a415b80120b7a0abc009051d055600481f0829b0024163413b8012550a09cc0090d2104d600496f4826700240eb413180120ea2097c0090ac504ae004834a825300241c4412780120f62092c00924990006004800082270024a69410980120f7a083c009081d04160048686820700249ab4101801209b207fc009195903f6004852a81f300247ab40f7801257da078c009095503ae004872a81bf0024bc840d9801240d2064c0090c21031600484e2817b0024b3c40b9801259da05bc0091b2902c60048312815f00249a140ad80121352055c00909d902a6004884a814f00248af40a38012213204fc00904c5027600490c28137002475040938012483a048c00923f10106abc8009030e01042b8809100123f0c31d409180120242044c5cd0d5e113a043c07b066a088203dc29918e2062203cc46104ad01d62f880738012057a035c0090565015e004801506f1014e004800110fa0e5c67a404f82961b7c08340458012077201fc009047d00f6004869c8077119c1b240358012330a019c0090b6a0ebc159402fa4ae00b60048cb28033002426a8129003201aa013c009109d0086004815c803b0024075401b80120ada009c00910a1004600483dc801b058c004c01d0022032c004800d075a00d2008c009075a0074013803d17d5002613488230036013c0048849001248c413488471046006c5c680130022008475c84270bf616043348015001235e4a07952c80430024b2d802106da4daa008c01b04d217ec4238b8d0026004400484052cb64dac9188588803b006c00a8009003a09a45c686690b72011437e802d024e02bc0398591007e0842016c01d0dfa006c134804f0b7219a400a8009005a111435f90e90a4607dc1d3857f0a4a1cb4062402d805a00741f08027032e0032016c00d005e024c440802c805f007400d82690bf64e5a016c259004e003400d801d04d217ec43a939718bd0076134802f005a0eb400e803302f201d2019c01b009e007414a83ad005a00cc0a280090f0a43c41408170806700240808112805f00b400d801d093a4eba016c0090036007414a8011075a013c24e84270e8600bc424941b074e208c31781cd03ee0d041f680b3005a03da017c0110012006c00e83ad004e57e40278033093a003400a92570f4e2124a0d882300920434094802e80673bbc15882351dd900be04d80ac805b006c0278427002200ec03c80891f5d007600d804f00220074101802c803b00bc00dc01b002200741358269108e02e200ec057253218b40a380330296591c1b9830706123d6410d8053003a004400a800904d6045408582850eea0fba03bc20b02b5015e00d815a80a70b1400d9396807b00340138bb910f22fba01ac8830709006e1d68157006a00f4134801d00360044013883f025e01ec11d95f90be604540528ca909d253da01ac053006600d420981570c1200f400e8009108e015c4dd834506ba01dc04385a50b621b7c1ac40878c1209a400e8011002a05c413d807b0cae083c36f809c80ef167c405817104f6083a02bc3e50069014e0198053006b0eb4304803d02ae496c2d286df0b62167c0a697610066002408983a7057a211c225401d80220ae40088269047600d41d68033010e002400d800d004e15bc00e834f0412508437e883f00ae157c05593f30bbd015e013800d00360eb4043803304d2211c00881e70ade1c0c41f834f04120d2400e8015001201dc02b83110f363eac4fb828880ef0eb401a8033010e004401392570f4e00341a781fd003a005439183fd00ee0f2c1414087875a0074019803507e2006c008800902ae0e9c1348087007a211c11d86df013e08241a090f1099a02cc1f68722813f0fc40048345013e1f3408d880d01e21af46b0409f8086) (ReplayFast.packedGroup 6 0x4ccabc801d0dc6125c01b800f00b60034077802d003e09fc0ac80b280b712dc154400f8216003a01bc0730266007424b806b0dc6058c0b585eb0bca002c00a800d008612d402d805d00c201bc01b84b710ae002493d97a702225cf407c406f80e6003402184b500c201742f282a7001100de0398015001a010c25a8133003a125c0b5800b003617942f5802d2af20404051803709b6215c2ba8008806f01bc059813101b1002e1c5813302ee00740058497006d02d612980bd01e500de1c5800d008600740a380091652170c45684410312091473a400b871604cc0a5817700d6052417f860b001a002c06e80ef016a038c08a810b250a153c13c89a112b202ac36682bb017200dc05d80f2816b01ac00f80b504fe038413c93632cb226844ac895d00f503be0938275001d03764158271001f02d400f400b82ee0074007800b0cca199c0ba400b802a0e2c0998147001e04340bb85eb029617c417f8149001a2ca400f806b0c0602d413a827f01ba09e400e86e3002a05e4077886d0b92184c220807b000e041c00583f301f905e6aa084db016505de00680112e6613cc008866f02eb58a4004413382960524006813300220f5c0d381b3007d05c60518823004d05a60be80cc812b22b404a4017a8de1a5c00b80ac82c7110400e4161acb2001a0acd311033d055630c800682a71724003414f84f201aa020c04104a1021e02080868177010405d414d80820ce2079c04101e502ce02080b2828b010410e407b808201ea09fc04103a5023e020808e811b010404641318082082a096c041060504ae0208c1082530104bd94125808256f2090c0412aed046e0208cda8227010468c410580822ed207fc041176d03f60208bb281e301045de40cd80822ee2061c041171d03060208bbe816f01045cf40af8082299a055c041069d028e02088a880f3010492b4077808230d2038c041169901be020834c80cf01041f6405f808234e202ac0411a61014e0208348809f158409f92da80933ac434b8066805f0cf499387450199006e4378005036e03da003c053005e032c00d972f000e5c0400d817b003d00be0168b4f003605fc00d8007178e23bc017887f179500be0038bc711de00bc0b28bc7009e2ad2017c17b0035001e5e69579174201245e380070342006c071885327120aec43c89a1178200bc0248bc7000e038c42993890576006c1cf833702a5001e0248bc7003600ccabc8ba1000e006c14e80fb005f01240178bc680930124029c02d169d013e0d08bc0809305fc00d403380be032a017c9a1179500a64458104804b00540784023804600bc0ac802f00460094014801d016e061a012c02f002a00943548033024100960178025006700cc00e402580460054090872d004900be00a8160804b0104992814f083d008e00a8023004a1dd40384025802a008c396872901f9008e35f80150f0a008c9eb9437121a1afc37e87ab0369008e35f8785004a008c401859b29f600540904025802a1f1c3e585188047010435f8785023620341a0860d002a008c01986fd0f5605c40de939b00ee08ba011c6bf036e1e1200dc041176100662e28018800b0104437801b000a15bc08288230152008c03585b50019008e020886f003615bc0028823015e028c37f8015096e4b9413b936a80370014437865110de06946bb9411027609dc0bb806a800b006c0128023008200bc4378049104602a409d8665004a0014a0887ab0c4a0054095819b00dd01260208025070a032a012c041000a00942b785cd14e621bc02481850f621ecc3d5812b0a5e0204357845d028e04b2024c1a3004b21bc0128823015204ec332862510de010441180a90276199453986dd096e4dac04082770e7604bc04f80490011009602080251a6221bc5f58a730806013a012c04110de208c054813b0cca181c4298beb14e6001400087db1aee504406a87ab02f2221436e8625212201bc22e89dd124a0e6c1a8802507560c3c1cf8198800b010402a802f000a008e43e80ca800b01045f5801b00aa34c45398005104621bc09d80a9138219940118d270ac203fc6bc804f808221bc09d882301521994303804f00a614c2011c0410276208c054879d0dda344434a85c11a32008c30385690bf210cc0b489ad0cd648b47218d2112ca25244a884710976114424f85f30e7e03e202ac04100360014437941101aa1c4c03c8d191a4e344409d80550dda030c69040798082006c0558079176502ae020801b176101e6020800501aa006c03c957700e60514619407980820014437813b0dda015400d94110e26030c5da4055a822208c09d80a90cca1eac00a84c0800b55e402081a50ade21bc00a800500aa004c054856d104a135c407834100f20e7c1f640798082069400280550ade21bc00a80a9104a004c2b684d7101e463424b85230182000403c80ab044501e6020856f000a01544378015015220940d280130ada135c4078341073e02ca02ac041034a00542b787b110de1eac0958633000a0e7c0de805507da062c1a081b12d9501560208005034a00542b787b110de1eac09587cb0d621ecc0898079035206f41cf812501660d0402a4125808221bc335922122de486c3b1816303c5044e020856f10de00140d280150f621eac09586b10f9601e42a840ab833a0022002c041002a06942b7886f0262)))) (q (q (ReplayFast.packedGroup 6 0x15600480050226016402a409582fa01c2026c7430099022e3a1809480fb1d0c0b8402780fa009a012c025019502261a8814480db1d0c094406b818e009a033d579004d012e4148026808f1d0c051403b86a2019a00bc009002d00e606e803a80432d5c0bd80cc800f00e40238021000e03740354007804200e402380070077083c0014039801a012c01d8667007100ee039803b0205018603687390061017603f801e80430024010404d9046222c477805c803301840654009809a037c00680190aee002200cc04d0031017647c95228013012c0044039899200e202dc03f003d014e041808a8067054c30b4027816e016c01380cb016e00cc0298bae804f025c05b802717460bfc5a5817b011204d402e4027804e26845d64027804e2ebc05b860b13de0262013c60b016e23bc17f8027175a2d2cbd28ba281330bfc5a5409780b602da040c081001d016e016805a8057010c03f802a812b038c04c401f822a007a045c111003d0106020801e807f00fc00f40898a8a007a043c539003d0216042801e8107035c00f407f80fe007a040c0cf003d01ee2fb80e680df07840a1406d803a04ba034c01d0a61018600e816a80bb01342674053803a063a028c01d0271013e00e856c809b00742204049803a125a003c485000d011e2438006808314d4003403f8116001a000c001238100de00e816680630074298813a8053001c942801e804f00740144025803a0d82009c79d0025008600b801d031a0134337804f28124b7401f87fb055e07dc01087b30afa059c0189579255a0d74020845d0d1a009413c800e804b07dc157845d0d1a02243d980310afa4ab4012818d07c603542e28027037e011c016803700ce0d7a023d4b9001d010600e84bf0091009e233801d0b56169c302812501625e4c2ab8de71aea115c07188d71b2d008601f940925ba008402e801d036e014c0c69667004e17842f185e50081009e00e84db0d2e1392010c03f281201343fd82af25ba17140c68021004e07140564021802603dc0104027a5ba11e40288047007e014c0269409031a009c095817124f6297409e811e804f4b7423c803f00a619bc3fd818d0ef6045c25f805d004d01462f185e5004e008652e80208093129c01340478c0600fc00e805328124b740c68047001a2974b3d8697004e136c2724047a8124b742e29344807f502402492dd008e1fec337818d003a1acc3d7823d094e089401f4049808e0904026866f25ba50240c68017003a1fec9f286c10d6604bc25f80270ada01a402884b70091014602687fb27ca4b74360866f2812063400e86b3025e04a425f96670b8a013c23d8097023200ac0528292809302540514047a81219bc0c68017003a011c097805d0152178ca04966725ba1714027818d0ff608440e0868903860d1c0248cd2808f01740c6866f2812013496e85c500c2005c02381ab00a2009c25f8689042213ca028c18d003a15b40db84db096e028c2a5801f027e084a023c017009a502496e866f2cce014441b818d0b8a018400e81b70252011c00e85c5031a113c24d826f08be047401581491fe20294034c06900c7043c00f4047803a06dca04804d0cde599c0c692dd0b8a018423c927b023201b40318047005501b600b800e80a3599c0c680270bc612fc22e927b0232117493d800f00c60142030c01d0f66059c4094051807e01b4007404781420294020c0a902523fc200cc0132cf6009a00bc017003a14bc0408a5d0205005ebd6847d090e011c00e81af0ada0144aac8015002e210452e87b301a64f3c0028019008204fc0304041a79e00142e2856101ea0104045814d00c3065c84982e7205501069e7819e803321049e7801d0ada005406987b30b8a15840558053011603d40cf4017802e01042e28eb1002a0062020c015003a018426d804124f61a5c09b40618b8a3ac400a8561003a125c2b68053037606140458083106e0104153811900c200aa00bc01702b90186946809e806f3ac40168cd2802f007424b85c50ada01bc01b808b029a4a1400280172126065c17491ec802f005400e9285036e005c0514037802a007426d85c50ac2010401b4051808e0074a0492dd00a20974064808300c101be3d9836880c30634056405180a2017652e800c80a34b74337958d2812013c0c695590026009c2f18823097e025402887cb0d061e1c05140518b8a063401bc8570159007601b801d00a201aa01bc00d00ea05ba011c8d914b6217442d87130b2616340b684f912e10016437800500460006abc800100ba0e5c0028037018a29a4057888114dd00de02e8001006e0e5c096403780ba00041ca803680bb001443785d880b705cc5d440518dc6042201bc0371a1a341a01bc87511023422005c00f002a036c0054003801a01cc2f8800300225ccc378802680370054005c10d033d000e0398133003a125c03586e302d6002c00d802d002a00dc06e800f00b6017406780ad0006040405180ab08aa02d2001c00b006e003c039813302c605ac2f595790bca017408a830b019e003400a80ad01ae01ac00e86e3092e016c07780dd003600b429180032af61c6c0df83ab04dd000e001831d116e0142001c00f017e073c5b78b7516d601840018bfe80c3060c0908b5480a3014403d815680a30144043815680a3303c028815a80bb0054005806b00e6) (q (ReplayFast.packedGroup 5 0x2203bd4b7003101c69d6801880d7128400c40658bee006202fc0b9001101761da800880b70ecc0044059815e006202ac0ab0031014e1c98008808705fc0044033876e0022010c0210011007e016801f00a600cc011401f80a6007c0168023003200249ce8b5b004203444568b54803f003401b8605003e000a01bc17b0011008e004818102f62d5a00dc1810013006c02b80088037008c0604009801a00dc00486050006006c09a807500e617ac00a817d007a0106041800e807b01fc01e401f802a01cc2f58075026a007c02e803d80860a4a00dc03702ca00240118059291e006a008c04100b5002600882ff0022182c011801b2d3a4bdc448895902a60a04004801500c9006e05d808e8023008c008802d00b200f402f811b0036019a01ec02d00f20074035802d00b20044061801b803202ac00285f71e7225ec489802d280601c2008c023018200643ea8105006e01540b28095000a0f9c855871301ca1cdc3038823018a000c01f800f003600440a74037805a01c2011c023005a01c40b48853007a01da011c019001a048c0398141005a214c01e8067103a17fc0c9808900e201dc06685f701560b740788085020a005c07f85dd275a25ec0208022802f55a400b8036810b00642fb84a1017901de30589a101190146429803c80271bb4009403d90de022c002403780ea014403985e52ad2171c3d98037000e00f200cc0a1005a006403b4063903a036a00cc063016a00644d080b280cb00ac00740198162006404c817b0052037c0334019804201141a9888b0dda0124034879d0e2605ec01488910146006427f809308020322031c17f00ed00ae1c5800d000605240a3802a807b158405692bd00c500e601c8003010a01fc0c8803c80730194347803881174a8405d404d827600c4376871301490066026801880130064004808a80fb01f400c402f805e0062071c0ed003102ee05d801881c30dbc00c40dfaeda006206ec009043100060048000811f0024047408d8012023206dc15100310366074801881af0a8c00c406d80da006206ad7a50031034e742801881a310dc00c40cf81a20062065d28700310326b7e8018818f3c2400c40c580124fca05ed565003102e614e8018816f1c5c00c40b580122f42059c00917a902c60048a1a815f141400c40ab8a360062052c76d0031028e34a80188143002407e409980122f5a03bc00916a1011e0238018804b1dc400c402190fe00660168019004a008400c809503020062012c0750049006600c8015002201dc040803c80ef000c008801500ed025e00a8003001a0e2c00f805d07b501de03f803c80b7016c001405980ee) (ReplayFast.packedGroup 4 0x7c27f8001005a001c5ad87bd00f227544eb8989136600245ab806505b9002600f84ff000200b40038b5b000a058404380a30b82017c3f380130049001e4d0802d00022d5c02b8b5d00122d4c00f80072ad22d5401a800500e2006c0084009803a019402a8005005a00040358085016e012cab0802700122d22002c02d00020084028800516b623bc5ae400180860002001c0730bca17ac09a8075001a0054001803d001d000600c8165004600640b2800100ae2fbc511800500ce005c0068075026a000c0398be30bd61794050803d00822f6a00cc60b011a006444588ef008a28ac0348713007600dc006861b2a2e048c0438be701162f7a00cc60b011a00bc02f8015005200340af89a1012e048c043802b17be020400c84d917cd00be017803b806e00a2017c067134200bc02982f7002a182c046860302ca02ec06e8037001a03ac03a81350006025c0dc803d010e001c04e809b17be029c0378094805f0174305808d02ca00ec01789a10176023c06e402f97362e74029889700a20242015c01500550066017801880f701ec00c400981c20022055c0fb0011029662b80088143036400c4099a2e2002204ac0d70031024e8918008811f32dc004408d80320354004408ba64e0062044c0cb0031020e063801880ff4a6c00c4079aa8a))) (q (ReplayFast.packedGroup 3 0x208c9ea871300061cfc5a940038012222c0168023005a0004004888b16ae01540038b5b000a019479c897b12aa01dc05f8002801300b400080090762016c0198b49271e2d72004c001005a001c5ad800916a600345ae8085010605545ab400d800200b45a98059000e2d6c00289fb104600c405487130f3a00345ab800f135e26c44aa898900fe16142c780a50fd5003e000802d13f600c4389813b0dda001c5ad8005009a034c02f8028801b208c054879d000200b44fd80310e26001c5ad800500f633640494009800200b40038b5b000a27ec0048b5d104604ec05480490f3a01845aa808902c2004400d8b568013) (q (ReplayFast.packedGroup 2 0x240018b5d008e00cc0028161014a018a002c001005a001c5ad800316ba00240238b53010600a402f80aa80070074003800900da00040168b5b000a208c4458b5700aa01942df8f3912fe26240018b490126006ca1680cf0132038c008879d168a01f401f804f0072031404f819d0015000e1f3802d0002) (ReplayFast.packedGroup 0 0xce0004016800716b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37434 : (runProg 6 (evenMask 217) (s37434,get4 s37434 0) p37434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s37434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3093,Z7217,(R u1 Z3 1)⟩,⟨Z1025,(R (R Z4061 u12 12) u76 76),Z7781,Z1025⟩,⟨(R u16 Z1637 16),Z5205,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6446,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z174,Z3283,Z7440,Z174⟩,⟨(R u87 Z1194 87),Z4596,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1870,Z5382,Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z6784,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3525,(R Z7576 u88 88),Z369⟩,⟨Z1385,Z4838,Z1385,Z1385⟩,⟨Z2050,Z5737,Z2050,Z2050⟩,⟨(R u126 Z2769 126),(R Z6902 u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z797 16),Z3761,(R Z7673 u88 88),(R u16 Z797 16)⟩,⟨Z1509,(R (R Z4959 u12 12) u76 76),Z1509,Z1509⟩,⟨(R Z2206 u110 110),(R Z6044 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2880,(R Z6991 u70 70),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3125 45),Z7248,(R u65 Z28 65)⟩,⟨(R u87 Z1070 87),(R (R Z4100 u12 12) u76 76),Z7803,(R u87 Z1070 87)⟩,⟨(R (R Z1676 u80 80) u88 88),Z5259,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6498,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3307,Z7460,(R u65 Z231 65)⟩,⟨(R Z1223 u23 23),Z4718,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z1892 45),Z5451,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R Z6820 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3596,Z7604,(R u65 Z449 65)⟩,⟨Z1410,Z4868,Z1410,Z1410⟩,⟨Z2066,Z5769,Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R Z6936 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z925,Z3813,Z7693,Z925⟩,⟨(R u126 Z1549 126),(R (R Z5003 u12 12) u76 76),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2232 107),(R Z6096 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2950 26),(R Z7018 u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3195 126),Z7287,(R u1 Z45 1)⟩,⟨Z1104,Z4236,Z7837,Z1104⟩,⟨Z1771,Z5281,Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z307,Z3357,(R Z7502 u88 88),Z307⟩,⟨(R Z1304 u90 90),(R (R Z4748 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1969,Z5491,Z1969,Z1969⟩,⟨Z2673,Z6849,Z2673,Z2673⟩⟩,⟨⟨Z618,Z3645,(R Z7637 u88 88),Z618⟩,⟨Z1448,Z4900,Z1448,Z1448⟩,⟨Z2088,Z5793,Z2088,Z2088⟩,⟨Z2834,(R Z6956 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z971,Z3860,Z7732,Z971⟩,⟨Z1585,(R (R Z5021 u12 12) u76 76),Z1585,Z1585⟩,⟨(R u43 Z2250 43),Z6298,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),Z7073,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3237,Z7419,(R u65 Z118 65)⟩,⟨Z1139,Z4352,Z1139,Z1139⟩,⟨(R u107 Z1827 107),Z5307,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6725 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3467,Z7538,Z348⟩,⟨(R u26 Z1321 26),Z4789,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2021,Z5684,Z2021,Z2021⟩,⟨(R u113 Z2713 113),Z6873,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3707,(R Z7654 u88 88),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1480,(R (R Z4940 u12 12) u76 76),Z1480,Z1480⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2857,(R (R Z6972 u70 70) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z999,(R (R Z3974 u12 12) u76 76),Z7760,Z999⟩,⟨(R u87 Z1612 87),(R (R Z5041 u12 12) u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),Z6348,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3065,Z7154,Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3097,(R Z7227 u88 88),(R u1 Z11 1)⟩,⟨Z1035,(R (R Z4074 u12 12) u76 76),Z7786,Z1035⟩,⟨(R u16 Z1642 16),Z5214,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6458 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z183,(R u126 Z3292 126),Z7445,Z183⟩,⟨(R (R u87 Z1198 87) u88 88),Z4620,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1877,Z5393,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z6794 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3547,Z7584,Z386⟩,⟨Z1389,Z4849,Z1389,Z1389⟩,⟨Z2054,Z5746,Z2054,Z2054⟩,⟨Z2776,(R Z6906 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3765,(R Z7677 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,(R (R Z4963 u12 12) u76 76),Z1515,Z1515⟩,⟨(R u43 Z2214 43),(R (R Z6056 u70 70) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u88 88),(R Z6999 u70 70),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u109 Z3141 109) 126),Z7255,(R u65 Z32 65)⟩,⟨(R u87 Z1083 87),(R (R Z4108 u12 12) u76 76),Z7813,(R u87 Z1083 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5264,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),Z6545,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3315,Z7474,(R u65 Z239 65)⟩,⟨Z1227,(R (R Z4734 u12 12) u76 76),Z1227,Z1227⟩,⟨(R u109 Z1930 109),Z5465,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R Z6825 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z492 78),Z3613,Z7614,(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),Z4876,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2072,Z5775,Z2072,Z2072⟩,⟨(R u87 Z2817 87),(R Z6941 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z933 u90 90),Z3820,Z7700,(R Z933 u90 90)⟩,⟨(R u78 Z1559 78),(R (R Z5007 u12 12) u76 76),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2967 u62 62),(R Z7023 u70 70),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R Z3205 u110 110) 126),Z7401,(R u65 Z69 65)⟩,⟨Z1108,Z4294,Z7851,Z1108⟩,⟨Z1779,Z5288,Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3375,(R Z7508 u88 88),Z328⟩,⟨(R u26 Z1309 26),Z4772,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z1981,Z5502,Z1981,Z1981⟩,⟨Z2677,Z6853,Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3656,(R Z7641 u88 88),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z4925 u12 12) u76 76),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2092,Z5807,Z2092,Z2092⟩,⟨Z2843,(R Z6960 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z982,Z3866,Z7736,Z982⟩,⟨(R Z1597 u23 23),(R (R Z5025 u12 12) u76 76),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u107 Z2273 107),(R Z6304 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3031 107),Z7096,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3261,(R Z7424 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4534,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1849,Z5324,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6730 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,Z3491,Z7553,Z356⟩,⟨(R u26 Z1325 26),Z4794,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2026,Z5698,Z2026,Z2026⟩,⟨(R u113 Z2720 113),Z6880,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z729 16),Z3716,(R Z7658 u88 88),(R u16 Z729 16)⟩,⟨Z1490,(R (R Z4944 u12 12) u76 76),Z1490,Z1490⟩,⟨Z2155,Z5861,Z2155,Z2155⟩,⟨Z2861,(R (R Z6976 u70 70) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z1003,Z3988,Z7764,Z1003⟩,⟨Z1617,(R (R Z5046 u12 12) u76 76),Z1617,Z1617⟩,⟨(R u109 Z2323 109),(R Z6402 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3074,Z7166,Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3101,(R Z7233 u88 88),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),(R (R Z4081 u12 12) u76 76),Z7791,(R Z1040 u88 88)⟩,⟨Z1647,Z5221,Z1647,Z1647⟩,⟨Z2456,(R Z6478 u88 88),Z2456,Z2456⟩⟩,⟨⟨Z190,Z3298,Z7451,Z190⟩,⟨Z1214,Z4640,Z1214,Z1214⟩,⟨Z1882,Z5409,Z1882,Z1882⟩,⟨Z2633,Z6801,Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3564,Z7593,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1393,Z4856,Z1393,Z1393⟩,⟨Z2058,Z5756,Z2058,Z2058⟩,⟨Z2783,(R Z6912 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3774,(R Z7681 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,(R (R Z4993 u12 12) u76 76),Z1519,Z1519⟩,⟨(R u43 Z2223 43),(R Z6064 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z7003 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3150 109),Z7264,(R u1 Z37 1)⟩,⟨Z1096,(R (R Z4120 u12 12) u76 76),Z7822,Z1096⟩,⟨Z1731,Z5270,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6562,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3322,Z7482,Z263⟩,⟨(R u26 Z1260 26),(R (R Z4740 u12 12) u76 76),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z1950,Z5477,Z1950,Z1950⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨(R u43 Z531 43),Z3617,Z7627,(R u43 Z531 43)⟩,⟨Z1420,Z4882,Z1420,Z1420⟩,⟨Z2080,Z5780,Z2080,Z2080⟩,⟨(R u87 Z2822 87),(R Z6945 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z958 u23 23),Z3828,Z7710,(R Z958 u23 23)⟩,⟨Z1572,(R (R Z5012 u12 12) u76 76),Z1572,Z1572⟩,⟨(R u107 Z2240 107),(R Z6186 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2983 126),(R Z7029 u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R Z3210 u110 110) 126),Z7407,Z88⟩,⟨Z1112,Z4325,Z1112,Z1112⟩,⟨Z1784,Z5294,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R Z6714 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z333,Z3384,Z7522,Z333⟩,⟨(R u26 Z1313 26),Z4776,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5653,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2681,Z6863,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z660 109),Z3675,(R Z7646 u88 88),(R u109 Z660 109)⟩,⟨Z1466,(R (R Z4929 u12 12) u76 76),Z1466,Z1466⟩,⟨Z2096,Z5828,Z2096,Z2096⟩,⟨Z2848,(R Z6964 u70 70),Z2848,Z2848⟩⟩,⟨⟨Z991,Z3881,Z7740,Z991⟩,⟨(R u87 Z1603 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2299 45),Z6314,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7111 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z160,Z3269,(R Z7429 u88 88),Z160⟩,⟨(R u87 Z1186 87),Z4560,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1858,Z5372,Z1858,Z1858⟩,⟨Z2575,Z6744,Z2575,Z2575⟩⟩,⟨⟨Z360,Z3500,(R Z7568 u88 88),Z360⟩,⟨(R u26 Z1329 26),Z4801,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2038,Z5710,Z2038,Z2038⟩,⟨Z2744,(R Z6888 u70 70),Z2744,Z2744⟩⟩,⟨⟨(R Z772 u80 80),Z3724,(R Z7662 u88 88),(R Z772 u80 80)⟩,⟨Z1497,(R (R Z4948 u12 12) u76 76),Z1497,Z1497⟩,⟨Z2178,Z5870,Z2178,Z2178⟩,⟨Z2866,(R (R Z6980 u70 70) u88 88),Z2866,Z2866⟩⟩,⟨⟨Z1007,Z4020,Z7770,Z1007⟩,⟨Z1627,(R (R Z5051 u12 12) u76 76),Z1627,Z1627⟩,⟨(R u109 Z2327 109),Z6414,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3078,Z7193,Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R Z7237 u88 88),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),(R (R Z4088 u12 12) u76 76),Z7796,(R Z1063 u23 23)⟩,⟨Z1664,Z5253,Z1664,Z1664⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6488 u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z194,(R u126 Z3303 126),Z7455,Z194⟩,⟨Z1219,Z4700,Z1219,Z1219⟩,⟨Z1887,Z5416,Z1887,Z1887⟩,⟨Z2647,Z6812,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3578,Z7599,(R u65 Z434 65)⟩,⟨Z1398,Z4863,Z1398,Z1398⟩,⟨Z2062,Z5763,Z2062,Z2062⟩,⟨Z2801,(R Z6932 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u26 Z898 26),Z3799,(R Z7687 u88 88),(R u26 Z898 26)⟩,⟨(R u26 Z1530 26),(R (R Z4998 u12 12) u76 76),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2227 107),(R Z6072 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z7007 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3188 126),Z7279,(R u1 Z41 1)⟩,⟨Z1100,Z4216,Z7828,Z1100⟩,⟨Z1754,Z5274,Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6599,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3337,Z7488,(R Z271 u14 14)⟩,⟨Z1293,(R (R Z4744 u12 12) u76 76),Z1293,Z1293⟩,⟨Z1962,Z5484,Z1962,Z1962⟩,⟨Z2669,Z6842,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z556 107),Z3633,(R Z7633 u88 88),(R u107 Z556 107)⟩,⟨(R u26 Z1428 26),Z4894,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2084,Z5787,Z2084,Z2084⟩,⟨Z2830,(R Z6949 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z967 87),Z3842,Z7724,(R u87 Z967 87)⟩,⟨Z1578,(R (R Z5016 u12 12) u76 76),Z1578,Z1578⟩,⟨(R u43 Z2244 43),Z6196,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),(R Z7033 u70 70),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3232,Z7413,(R u1 Z101 1)⟩,⟨Z1117,Z4337,Z1117,Z1117⟩,⟨Z1807,Z5302,Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R Z6720 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3460,Z7532,(R u87 Z340 87)⟩,⟨(R u26 Z1317 26),Z4781,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2006,Z5662,Z2006,Z2006⟩,⟨(R u49 Z2699 49),Z6869,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3683,(R Z7650 u88 88),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1472,(R (R Z4933 u12 12) u76 76),Z1472,Z1472⟩,⟨Z2100,Z5834,Z2100,Z2100⟩,⟨Z2852,(R Z6968 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z995,Z3885,Z7746,Z995⟩,⟨(R u87 Z1607 87),(R (R Z5036 u12 12) u76 76),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2307 45),Z6334,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3047,Z7138,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3273,(R Z7433 u88 88),(R Z165 u12 12)⟩,⟨(R u87 Z1190 87),Z4576,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1864,Z5377,Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3517,(R Z7572 u88 88),Z365⟩,⟨Z1371,Z4806,Z1371,Z1371⟩,⟨Z2046,Z5714,Z2046,Z2046⟩,⟨Z2757,(R Z6895 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z776,Z3756,(R Z7669 u88 88),Z776⟩,⟨Z1501,(R (R Z4955 u12 12) u76 76),Z1501,Z1501⟩,⟨(R Z2202 u110 110),Z6008,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2872,(R Z6985 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z1018,Z4038,Z7775,Z1018⟩,⟨(R u16 Z1633 16),Z5198,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 Z2334 45),Z6430,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3087,Z7201,Z3087,Z3087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3094,Z7223,(R u1 Z4 1)⟩,⟨Z1029,(R (R Z4062 u12 12) u76 76),Z7782,Z1029⟩,⟨(R u16 Z1639 16),Z5207,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6452 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z177,Z3284,Z7442,Z177⟩,⟨(R (R u87 Z1195 87) u88 88),Z4604,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1873,Z5384,Z1873,Z1873⟩,⟨(R u113 Z2612 113),Z6787,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3531,(R Z7577 u88 88),(R u16 Z370 16)⟩,⟨Z1386,Z4839,Z1386,Z1386⟩,⟨Z2051,Z5740,Z2051,Z2051⟩,⟨(R u126 Z2771 126),(R Z6903 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),Z3762,(R Z7674 u88 88),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨Z1510,(R (R Z4960 u12 12) u76 76),Z1510,Z1510⟩,⟨(R u43 Z2210 43),(R Z6050 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2883,(R Z6992 u70 70),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u109 Z3134 109) 126),Z7249,(R u65 Z29 65)⟩,⟨(R u87 Z1071 87),(R (R Z4102 u12 12) u76 76),Z7808,(R u87 Z1071 87)⟩,⟨(R (R Z1677 u80 80) u88 88),Z5260,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6518,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3308,Z7464,(R u65 Z232 65)⟩,⟨(R Z1224 u23 23),Z4720,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 Z1918 109),Z5457,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,(R Z6821 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z459,Z3598,Z7607,Z459⟩,⟨Z1411,Z4869,Z1411,Z1411⟩,⟨Z2067,Z5770,Z2067,Z2067⟩,⟨(R Z2812 u23 23),(R Z6937 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z930 u90 90),Z3816,Z7695,(R Z930 u90 90)⟩,⟨(R u78 Z1553 78),(R (R Z5004 u12 12) u76 76),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2233 107),(R Z6098 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7019 u70 70),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z3197 126),Z7288,(R u65 Z63 65)⟩,⟨Z1105,Z4242,Z7839,Z1105⟩,⟨Z1772,Z5282,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6634,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z309,Z3359,(R Z7503 u88 88),Z309⟩,⟨(R Z1305 u90 90),(R (R Z4750 u12 12) u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1970,Z5496,Z1970,Z1970⟩,⟨Z2674,Z6850,Z2674,Z2674⟩⟩,⟨⟨(R u45 Z634 45),Z3652,(R Z7638 u88 88),(R u45 Z634 45)⟩,⟨Z1457,Z4902,Z1457,Z1457⟩,⟨Z2089,Z5797,Z2089,Z2089⟩,⟨Z2840,(R Z6957 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z972,Z3861,Z7733,Z972⟩,⟨Z1588,(R (R Z5022 u12 12) u76 76),Z1588,Z1588⟩,⟨(R u107 Z2269 107),Z6300,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3016 43),Z7078,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3246,Z7421,(R u65 Z125 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4366,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u107 Z1828 107),Z5309,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6727 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3471,Z7542,Z353⟩,⟨(R u26 Z1322 26),Z4790,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2022,Z5690,Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z6877,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z3708,(R Z7655 u88 88),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1487,(R (R Z4941 u12 12) u76 76),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5853,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2858,(R (R Z6973 u70 70) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z1000,(R (R Z3975 u12 12) u76 76),Z7761,Z1000⟩,⟨(R u87 Z1613 87),(R (R Z5042 u12 12) u76 76),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7159,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3098,(R Z7228 u88 88),(R u1 Z14 1)⟩,⟨(R Z1036 u88 88),(R (R Z4076 u12 12) u76 76),Z7788,(R Z1036 u88 88)⟩,⟨Z1643,Z5217,Z1643,Z1643⟩,⟨Z2435,(R Z6460 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z186,(R u126 Z3293 126),Z7447,Z186⟩,⟨(R (R u87 Z1199 87) u88 88),Z4624,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1878,Z5394,Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6796,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3550,Z7586,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1390,Z4851,Z1390,Z1390⟩,⟨Z2055,Z5749,Z2055,Z2055⟩,⟨(R u126 Z2777 126),(R Z6907 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3767,(R Z7678 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,(R (R Z4965 u12 12) u76 76),Z1516,Z1516⟩,⟨(R u43 Z2216 43),(R Z6058 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u88 88),(R Z7000 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3143 109),Z7256,(R u65 Z34 65)⟩,⟨(R u87 Z1084 87),(R (R Z4110 u12 12) u76 76),Z7814,(R u87 Z1084 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5267,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3318,Z7475,(R Z244 u70 70)⟩,⟨Z1254,(R (R Z4735 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u109 Z1931 109),Z5473,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z6826 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z503 78),Z3614,Z7619,(R u78 Z503 78)⟩,⟨(R u26 Z1415 26),Z4878,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2076,Z5776,Z2076,Z2076⟩,⟨Z2818,(R Z6942 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R Z934 u90 90),Z3821,Z7703,(R Z934 u90 90)⟩,⟨(R u126 Z1560 126),(R (R Z5008 u12 12) u76 76),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2973 126),(R Z7024 u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R Z3207 u110 110) 126),Z7402,(R u65 Z70 65)⟩,⟨Z1109,Z4296,Z1109,Z1109⟩,⟨Z1780,Z5289,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3378,(R Z7510 u88 88),(R u87 Z329 87)⟩,⟨(R u26 Z1310 26),Z4773,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z1990 u110 110),Z5503,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2678,Z6855,Z2678,Z2678⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3658,(R Z7642 u88 88),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z4926 u12 12) u76 76),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2093,Z5811,Z2093,Z2093⟩,⟨Z2844,(R Z6961 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z986,Z3868,Z7737,Z986⟩,⟨Z1599,(R (R Z5026 u12 12) u76 76),Z1599,Z1599⟩,⟨(R u107 Z2274 107),Z6306,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),Z7098,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3262,(R Z7425 u88 88),(R u65 Z130 65)⟩,⟨(R Z1146 u70 70),Z4536,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1850,Z5358,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6736 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3495,Z7562,Z357⟩,⟨(R u26 Z1326 26),Z4795,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2028,Z5699,Z2028,Z2028⟩,⟨(R u113 Z2726 113),(R Z6884 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3719,(R Z7659 u88 88),(R u16 Z732 16)⟩,⟨Z1492,(R (R Z4945 u12 12) u76 76),Z1492,Z1492⟩,⟨Z2175,Z5863,Z2175,Z2175⟩,⟨Z2862,(R (R Z6977 u70 70) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z1004,Z4006,Z7765,Z1004⟩,⟨(R u87 Z1618 87),(R (R Z5047 u12 12) u76 76),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2324 109),(R Z6404 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3075,Z7189,Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3102,(R Z7234 u88 88),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),(R (R Z4082 u12 12) u76 76),Z7793,(R Z1041 u88 88)⟩,⟨Z1652,Z5247,Z1652,Z1652⟩,⟨Z2478,(R Z6480 u88 88),Z2478,Z2478⟩⟩,⟨⟨(R Z191 u76 76),Z3299,Z7452,(R Z191 u76 76)⟩,⟨Z1215,Z4680,Z1215,Z1215⟩,⟨Z1884,Z5411,Z1884,Z1884⟩,⟨Z2639,Z6805,Z2639,Z2639⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3572,Z7595,(R (R Z404 u80 80) u88 88)⟩,⟨Z1394,Z4858,Z1394,Z1394⟩,⟨Z2059,Z5757,Z2059,Z2059⟩,⟨Z2787,(R Z6913 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3793,(R Z7682 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1520 26),(R (R Z4994 u12 12) u76 76),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2224 43),(R Z6066 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),(R Z7004 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3151 109),Z7268,(R u1 Z38 1)⟩,⟨Z1097,Z4210,Z7823,Z1097⟩,⟨Z1742,Z5271,Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6566,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3325,Z7483,(R Z268 u14 14)⟩,⟨(R u26 Z1261 26),(R (R Z4741 u12 12) u76 76),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z1955,Z5478,Z1955,Z1955⟩,⟨Z2664,Z6835,Z2664,Z2664⟩⟩,⟨⟨(R u43 Z532 43),Z3619,Z7628,(R u43 Z532 43)⟩,⟨Z1422,Z4885,Z1422,Z1422⟩,⟨Z2081,Z5782,Z2081,Z2081⟩,⟨(R u87 Z2823 87),(R Z6946 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z959 u23 23),Z3829,Z7714,(R Z959 u23 23)⟩,⟨Z1573,(R (R Z5013 u12 12) u76 76),Z1573,Z1573⟩,⟨(R u107 Z2241 107),(R Z6188 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2984 126),(R Z7030 u70 70),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3211,Z7410,(R u1 Z89 1)⟩,⟨Z1113,Z4326,Z1113,Z1113⟩,⟨(R u43 Z1789 43),Z5298,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z6716 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3385,Z7525,(R u87 Z334 87)⟩,⟨(R u26 Z1314 26),Z4778,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5656,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3677,(R Z7647 u88 88),(R u109 Z663 109)⟩,⟨Z1467,(R (R Z4930 u12 12) u76 76),Z1467,Z1467⟩,⟨Z2097,Z5829,Z2097,Z2097⟩,⟨Z2849,(R Z6965 u70 70),Z2849,Z2849⟩⟩,⟨⟨Z992,Z3882,Z7742,Z992⟩,⟨Z1604,(R (R Z5032 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u45 Z2300 45),Z6316,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7112 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3270,(R Z7430 u88 88),(R Z162 u12 12)⟩,⟨(R u87 Z1187 87),Z4570,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1859,Z5373,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6752 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3501,(R Z7569 u88 88),(R u16 Z361 16)⟩,⟨(R u26 Z1330 26),Z4802,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨Z2750,(R (R Z6889 u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z773 u80 80),Z3733,(R Z7663 u88 88),(R Z773 u80 80)⟩,⟨Z1498,(R (R Z4949 u12 12) u76 76),Z1498,Z1498⟩,⟨Z2179,Z5978,Z2179,Z2179⟩,⟨Z2867,(R (R Z6981 u70 70) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z1008,Z4032,Z7771,Z1008⟩,⟨(R u16 Z1628 16),(R (R Z5053 u12 12) u76 76),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6418,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3080,Z7196,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3119 45),Z7240,(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),(R (R Z4090 u12 12) u76 76),Z7797,(R Z1064 u23 23)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5255,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6490 u88 88),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),(R u126 Z3304 126),Z7456,(R u1 Z195 1)⟩,⟨Z1220,Z4708,Z1220,Z1220⟩,⟨Z1888,Z5443,Z1888,Z1888⟩,⟨Z2648,Z6814,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z3579,Z7600,(R u65 Z437 65)⟩,⟨Z1399,Z4864,Z1399,Z1399⟩,⟨Z2063,Z5764,Z2063,Z2063⟩,⟨Z2804,(R Z6933 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z906,Z3800,Z7688,Z906⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z4999 u12 12) u76 76),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2228 107),(R Z6086 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7008 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3189 126),Z7281,(R u1 Z42 1)⟩,⟨Z1101,Z4220,Z7829,Z1101⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6600,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3351,(R Z7489 u88 88),(R Z272 u14 14)⟩,⟨Z1299,(R (R Z4745 u12 12) u76 76),Z1299,Z1299⟩,⟨Z1964,Z5485,Z1964,Z1964⟩,⟨Z2670,Z6843,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z557 107),Z3635,(R Z7634 u88 88),(R u107 Z557 107)⟩,⟨Z1431,Z4895,Z1431,Z1431⟩,⟨Z2085,Z5789,Z2085,Z2085⟩,⟨(R u87 Z2831 87),(R Z6950 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z968 87),Z3854,Z7727,(R u87 Z968 87)⟩,⟨Z1579,(R (R Z5017 u12 12) u76 76),Z1579,Z1579⟩,⟨(R u43 Z2245 43),Z6198,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z7034 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3234,Z7414,(R u65 Z115 65)⟩,⟨Z1126,Z4338,Z1126,Z1126⟩,⟨(R u107 Z1815 107),Z5303,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6721 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3463,Z7533,(R u87 Z343 87)⟩,⟨(R u26 Z1318 26),Z4783,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2017,Z5671,Z2017,Z2017⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z3684,(R Z7651 u88 88),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1473,(R (R Z4934 u12 12) u76 76),Z1473,Z1473⟩,⟨Z2101,Z5840,Z2101,Z2101⟩,⟨Z2853,(R Z6969 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z996,Z3886,Z7747,Z996⟩,⟨Z1608,(R (R Z5037 u12 12) u76 76),Z1608,Z1608⟩,⟨(R u45 Z2309 45),Z6336,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,Z7139,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3274,Z7434,(R Z166 u12 12)⟩,⟨(R u87 Z1191 87),Z4580,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1866,Z5378,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z6781 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3519,(R Z7573 u88 88),Z366⟩,⟨Z1381,Z4808,Z1381,Z1381⟩,⟨Z2047,Z5716,Z2047,Z2047⟩,⟨(R Z2760 u62 62),(R Z6897 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z785 16),Z3758,(R Z7670 u88 88),(R u16 Z785 16)⟩,⟨Z1503,(R (R Z4956 u12 12) u76 76),Z1503,Z1503⟩,⟨(R Z2203 u110 110),(R Z6034 u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2874,(R Z6987 u70 70),Z2874,Z2874⟩⟩,⟨⟨Z1019,(R (R Z4054 u12 12) u76 76),Z7776,Z1019⟩,⟨Z1634,Z5199,Z1634,Z1634⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3089,Z7211,Z3089,Z3089⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3095,Z7225,(R u1 Z5 1)⟩,⟨Z1030,(R (R Z4063 u12 12) u76 76),Z7783,Z1030⟩,⟨Z1640,Z5210,Z1640,Z1640⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6454 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,(R Z3287 u62 62),Z7443,Z179⟩,⟨(R (R u87 Z1196 87) u88 88),Z4608,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1875,Z5385,Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6788,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3545,Z7578,(R u16 Z371 16)⟩,⟨Z1387,Z4844,Z1387,Z1387⟩,⟨Z2052,Z5743,Z2052,Z2052⟩,⟨(R u126 Z2774 126),(R Z6904 u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3763,(R Z7675 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1513,(R (R Z4961 u12 12) u76 76),Z1513,Z1513⟩,⟨(R u43 Z2212 43),(R Z6052 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u88 88),(R Z6993 u70 70),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u109 Z3137 109) 126),Z7251,(R u65 Z30 65)⟩,⟨(R u87 Z1072 87),(R (R Z4104 u12 12) u76 76),Z7810,(R u87 Z1072 87)⟩,⟨Z1678,Z5262,Z1678,Z1678⟩,⟨(R u49 Z2495 49),Z6520,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3309,Z7466,(R u65 Z233 65)⟩,⟨(R Z1225 u23 23),Z4726,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 Z1924 109),Z5459,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,(R Z6823 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u26 Z469 26),Z3599,Z7608,(R u26 Z469 26)⟩,⟨Z1412,Z4872,Z1412,Z1412⟩,⟨Z2068,Z5773,Z2068,Z2068⟩,⟨(R Z2813 u23 23),(R Z6938 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z931 u90 90),Z3817,Z7696,(R Z931 u90 90)⟩,⟨(R u126 Z1554 126),(R (R Z5005 u12 12) u76 76),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2234 107),(R Z6100 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2961 26),(R Z7020 u70 70),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3199 126),Z7289,(R u65 Z64 65)⟩,⟨Z1106,Z4244,Z7844,Z1106⟩,⟨Z1775,Z5284,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3372,(R Z7506 u88 88),(R Z323 u23 23)⟩,⟨Z1306,Z4768,Z1306,Z1306⟩,⟨Z1972,Z5499,Z1972,Z1972⟩,⟨Z2675,Z6851,Z2675,Z2675⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3653,(R Z7639 u88 88),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z4921 u12 12) u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2090,Z5798,Z2090,Z2090⟩,⟨Z2841,(R Z6958 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z979 87),Z3862,Z7734,(R u87 Z979 87)⟩,⟨Z1591,(R (R Z5023 u12 12) u76 76),Z1591,Z1591⟩,⟨(R u107 Z2270 107),(R Z6301 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),Z7086,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3258,Z7422,(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4368,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1833,Z5311,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z6728 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3488,Z7548,Z354⟩,⟨(R u26 Z1323 26),Z4791,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2023,Z5693,Z2023,Z2023⟩,⟨(R u113 Z2718 113),Z6878,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z724,Z3712,(R Z7656 u88 88),Z724⟩,⟨Z1488,(R (R Z4942 u12 12) u76 76),Z1488,Z1488⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R (R Z6974 u70 70) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z1001,(R (R Z3976 u12 12) u76 76),Z7762,Z1001⟩,⟨(R u87 Z1615 87),(R (R Z5043 u12 12) u76 76),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3070,Z7164,Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3099,(R Z7229 u88 88),(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),(R (R Z4078 u12 12) u76 76),Z7789,(R Z1037 u88 88)⟩,⟨(R u16 Z1644 16),Z5218,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u16 Z2451 16),(R Z6466 u88 88),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R Z188 u76 76),(R u126 Z3294 126),Z7448,(R Z188 u76 76)⟩,⟨Z1212,Z4632,Z1212,Z1212⟩,⟨Z1879,Z5404,Z1879,Z1879⟩,⟨Z2626,Z6797,Z2626,Z2626⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3551,Z7587,(R (R Z401 u70 70) u80 80)⟩,⟨Z1391,Z4854,Z1391,Z1391⟩,⟨Z2056,Z5751,Z2056,Z2056⟩,⟨(R u126 Z2778 126),(R Z6910 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3769,(R Z7679 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,(R (R Z4991 u12 12) u76 76),Z1517,Z1517⟩,⟨(R u43 Z2217 43),(R Z6060 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2892 u88 88),(R Z7001 u70 70),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3145 109),Z7257,Z35⟩,⟨Z1093,(R (R Z4112 u12 12) u76 76),Z7818,Z1093⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5268,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z251,Z3319,Z7477,Z251⟩,⟨(R u26 Z1255 26),(R (R Z4736 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1939,Z5474,Z1939,Z1939⟩,⟨Z2661,(R Z6827 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3615,Z7623,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1417 26),Z4879,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2077,Z5778,Z2077,Z2077⟩,⟨(R u87 Z2820 87),(R Z6943 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z936,Z3825,Z7704,Z936⟩,⟨(R u126 (R u78 Z1561 78) 126),(R (R Z5009 u12 12) u76 76),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2238 107),Z6176,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,(R Z7026 u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R Z3208 u110 110) 126),Z7405,(R u65 Z71 65)⟩,⟨Z1110,Z4300,Z1110,Z1110⟩,⟨Z1781,Z5291,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3380,(R Z7511 u88 88),Z331⟩,⟨(R u26 Z1311 26),Z4774,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5505,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2679,Z6857,Z2679,Z2679⟩⟩,⟨⟨(R u109 Z657 109),Z3671,(R Z7643 u88 88),(R u109 Z657 109)⟩,⟨(R Z1464 u76 76),(R (R Z4927 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2094,Z5818,Z2094,Z2094⟩,⟨Z2845,(R Z6962 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z989,Z3875,Z7738,Z989⟩,⟨(R u87 Z1600 87),(R (R Z5028 u12 12) u76 76),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2276 107),Z6308,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),Z7103,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z139,Z3263,(R Z7426 u88 88),Z139⟩,⟨(R (R Z1147 u70 70) u88 88),Z4540,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1853,Z5363,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3496,Z7563,(R u16 Z358 16)⟩,⟨(R u26 Z1327 26),Z4796,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨Z2734,(R Z6886 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z750,Z3721,(R Z7660 u88 88),Z750⟩,⟨Z1493,(R (R Z4946 u12 12) u76 76),Z1493,Z1493⟩,⟨Z2176,Z5865,Z2176,Z2176⟩,⟨Z2864,(R (R Z6978 u70 70) u88 88),Z2864,Z2864⟩⟩,⟨⟨Z1005,Z4012,Z7768,Z1005⟩,⟨Z1621,(R (R Z5048 u12 12) u76 76),Z1621,Z1621⟩,⟨(R u109 Z2325 109),Z6406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3076,(R Z7190 u88 88),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3103,(R Z7235 u88 88),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4083 u12 12) u76 76),Z7794,Z1042⟩,⟨Z1655,Z5248,Z1655,Z1655⟩,⟨(R Z2482 u110 110),(R Z6482 u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R Z192 u76 76),(R u126 Z3301 126),Z7453,(R Z192 u76 76)⟩,⟨Z1216,Z4694,Z1216,Z1216⟩,⟨Z1885,Z5412,Z1885,Z1885⟩,⟨Z2645,(R Z6806 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3574,Z7596,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1395,Z4860,Z1395,Z1395⟩,⟨Z2060,Z5758,Z2060,Z2060⟩,⟨Z2792,(R Z6915 u70 70),Z2792,Z2792⟩⟩,⟨⟨Z883,Z3794,(R Z7683 u88 88),Z883⟩,⟨Z1521,(R (R Z4996 u12 12) u76 76),Z1521,Z1521⟩,⟨(R u43 Z2225 43),(R Z6068 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7005 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3185 126),Z7271,(R u1 Z39 1)⟩,⟨Z1098,Z4212,Z7826,Z1098⟩,⟨Z1745,Z5272,Z1745,Z1745⟩,⟨(R u113 Z2512 113),Z6597,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3326,Z7484,(R Z269 u14 14)⟩,⟨Z1280,(R (R Z4742 u12 12) u76 76),Z1280,Z1280⟩,⟨Z1956,Z5481,Z1956,Z1956⟩,⟨Z2665,Z6839,Z2665,Z2665⟩⟩,⟨⟨(R u107 Z551 107),Z3620,Z7629,(R u107 Z551 107)⟩,⟨(R u26 Z1424 26),Z4886,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2082,Z5783,Z2082,Z2082⟩,⟨Z2827,(R (R Z6947 u70 70) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z960,Z3830,Z7719,Z960⟩,⟨Z1575,(R (R Z5014 u12 12) u76 76),Z1575,Z1575⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨Z2986,(R Z7031 u70 70),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3220,(R Z7411 u88 88),(R u1 Z91 1)⟩,⟨Z1114,Z4327,Z1114,Z1114⟩,⟨(R u43 Z1801 43),Z5299,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R Z6718 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z3388,Z7526,Z335⟩,⟨(R u26 Z1315 26),Z4779,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z1996,Z5657,Z1996,Z1996⟩,⟨(R u49 Z2688 49),Z6865,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3680,(R Z7648 u88 88),(R u109 Z664 109)⟩,⟨Z1468,(R (R Z4931 u12 12) u76 76),Z1468,Z1468⟩,⟨Z2098,Z5831,Z2098,Z2098⟩,⟨Z2850,(R Z6966 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z993,Z3883,Z7743,Z993⟩,⟨Z1605,(R (R Z5033 u12 12) u76 76),Z1605,Z1605⟩,⟨(R u45 Z2301 45),Z6328,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7114 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3271,(R Z7431 u88 88),(R Z163 u12 12)⟩,⟨(R u87 Z1188 87),Z4572,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1862,Z5374,Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z6758,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3505,(R Z7570 u88 88),Z363⟩,⟨(R u26 Z1331 26),Z4804,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2043,Z5712,Z2043,Z2043⟩,⟨(R Z2755 u62 62),(R Z6892 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z774 u80 80),Z3735,(R Z7665 u88 88),(R Z774 u80 80)⟩,⟨Z1499,(R (R Z4951 u12 12) u76 76),Z1499,Z1499⟩,⟨Z2197,Z6000,Z2197,Z2197⟩,⟨Z2869,(R Z6982 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z1009,Z4034,Z7772,Z1009⟩,⟨Z1630,(R (R Z5055 u12 12) u76 76),Z1630,Z1630⟩,⟨(R u45 Z2330 45),Z6422,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3082,Z7198,Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3121 45),Z7244,(R u65 Z26 65)⟩,⟨(R Z1065 u23 23),(R (R Z4092 u12 12) u76 76),Z7799,(R Z1065 u23 23)⟩,⟨(R Z1673 u88 88),Z5257,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2486 u80 80),(R Z6492 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),(R u126 Z3305 126),Z7457,(R u1 Z200 1)⟩,⟨Z1221,Z4710,Z1221,Z1221⟩,⟨Z1889,Z5446,Z1889,Z1889⟩,⟨Z2649,(R Z6818 u88 88),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z440 65),Z3591,Z7601,(R u65 Z440 65)⟩,⟨Z1407,Z4865,Z1407,Z1407⟩,⟨Z2064,Z5765,Z2064,Z2064⟩,⟨(R Z2809 u23 23),(R (R Z6934 u70 70) u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z921,Z3810,Z7689,Z921⟩,⟨Z1547,(R (R Z5001 u12 12) u76 76),Z1547,Z1547⟩,⟨(R u107 Z2229 107),(R Z6088 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7012 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3191 126),Z7283,(R u1 Z43 1)⟩,⟨Z1102,Z4224,Z7834,Z1102⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6610,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3352,Z7492,(R Z273 u14 14)⟩,⟨(R Z1301 u90 90),(R (R Z4746 u12 12) u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1965,Z5489,Z1965,Z1965⟩,⟨Z2671,Z6846,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z558 107),Z3639,(R Z7635 u88 88),(R u107 Z558 107)⟩,⟨Z1444,Z4897,Z1444,Z1444⟩,⟨Z2086,Z5791,Z2086,Z2086⟩,⟨(R u87 Z2832 87),(R Z6953 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z969 87),Z3858,Z7728,(R u87 Z969 87)⟩,⟨Z1582,(R (R Z5018 u12 12) u76 76),Z1582,Z1582⟩,⟨(R u43 Z2247 43),Z6218,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),(R Z7036 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3235,Z7415,(R u65 Z116 65)⟩,⟨Z1128,Z4339,Z1128,Z1128⟩,⟨(R u107 Z1818 107),Z5304,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6722 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3464,Z7534,(R u87 Z345 87)⟩,⟨(R u26 Z1319 26),Z4784,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2018,Z5677,Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3686,(R Z7652 u88 88),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1477,(R (R Z4936 u12 12) u76 76),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5843,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2855,(R Z6970 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z997,Z3888,Z7757,Z997⟩,⟨(R u87 Z1609 87),(R (R Z5038 u12 12) u76 76),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2311 45),Z6342,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3057,Z7140,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3281,Z7435,(R Z167 u12 12)⟩,⟨(R u87 Z1192 87),Z4588,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1867,Z5379,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6782,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3521,(R Z7574 u88 88),(R u16 Z367 16)⟩,⟨Z1382,Z4809,Z1382,Z1382⟩,⟨Z2048,Z5727,Z2048,Z2048⟩,⟨(R u126 Z2762 126),(R Z6898 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z786 16),Z3759,(R Z7671 u88 88),(R u16 Z786 16)⟩,⟨Z1506,(R (R Z4957 u12 12) u76 76),Z1506,Z1506⟩,⟨(R Z2204 u110 110),(R Z6036 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2877,(R Z6988 u70 70),Z2877,Z2877⟩⟩,⟨⟨Z1023,(R (R Z4056 u12 12) u76 76),Z7777,Z1023⟩,⟨(R u16 Z1635 16),Z5203,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6438,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3091,(R Z7215 u88 88),Z3091,Z3091⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3096,Z7226,(R u1 Z8 1)⟩,⟨Z1031,(R (R Z4064 u12 12) u76 76),Z7784,Z1031⟩,⟨(R u16 Z1641 16),Z5211,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6456 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z180,(R u126 Z3291 126),Z7444,Z180⟩,⟨(R (R u87 Z1197 87) u88 88),Z4612,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1876,Z5391,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6792,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z3546,Z7579,Z372⟩,⟨Z1388,Z4848,Z1388,Z1388⟩,⟨Z2053,Z5744,Z2053,Z2053⟩,⟨(R u126 Z2775 126),(R (R Z6905 u70 70) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3764,(R Z7676 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,(R (R Z4962 u12 12) u76 76),Z1514,Z1514⟩,⟨(R u43 Z2213 43),(R (R Z6054 u70 70) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),(R Z6997 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u109 Z3139 109) 126),Z7253,(R u65 Z31 65)⟩,⟨(R u87 Z1082 87),(R (R Z4106 u12 12) u76 76),Z7812,(R u87 Z1082 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5263,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6529,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3310,Z7467,(R u65 Z237 65)⟩,⟨(R Z1226 u23 23),Z4728,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 Z1925 109),Z5460,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,(R Z6824 u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u26 Z479 26),Z3606,Z7611,(R u26 Z479 26)⟩,⟨Z1413,Z4873,Z1413,Z1413⟩,⟨Z2069,Z5774,Z2069,Z2069⟩,⟨Z2815,(R Z6940 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z932,Z3818,Z7697,Z932⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z5006 u12 12) u76 76),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2962 26),(R Z7021 u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3202 126),(R Z7399 u88 88),(R u65 Z65 65)⟩,⟨Z1107,Z4252,Z7845,Z1107⟩,⟨Z1778,Z5287,Z1778,Z1778⟩,⟨Z2522,Z6674,Z2522,Z2522⟩⟩,⟨⟨(R Z324 u23 23),Z3373,(R Z7507 u88 88),(R Z324 u23 23)⟩,⟨(R u26 Z1308 26),Z4769,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z1975,Z5500,Z1975,Z1975⟩,⟨Z2676,Z6852,Z2676,Z2676⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3654,(R Z7640 u88 88),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1461 u90 90),(R (R Z4922 u12 12) u76 76),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2091,Z5804,Z2091,Z2091⟩,⟨Z2842,(R (R Z6959 u70 70) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u87 Z980 87),Z3863,Z7735,(R u87 Z980 87)⟩,⟨(R Z1596 u23 23),(R (R Z5024 u12 12) u76 76),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u107 Z2271 107),(R Z6302 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),(R Z7095 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3260,(R Z7423 u88 88),(R u65 Z127 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4514,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1837,Z5319,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6729 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3489,Z7552,(R u16 Z355 16)⟩,⟨(R u26 Z1324 26),Z4792,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2025,Z5695,Z2025,Z2025⟩,⟨(R u113 Z2719 113),Z6879,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z726 16),Z3715,(R Z7657 u88 88),(R u16 Z726 16)⟩,⟨Z1489,(R (R Z4943 u12 12) u76 76),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5857,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2860,(R (R Z6975 u70 70) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z1002,Z3984,Z7763,Z1002⟩,⟨(R u87 Z1616 87),(R (R Z5044 u12 12) u76 76),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2322 109),Z6372,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3073,Z7165,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3100,(R Z7231 u88 88),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R (R Z4080 u12 12) u76 76),Z7790,(R Z1038 u88 88)⟩,⟨(R u16 Z1645 16),Z5219,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u16 Z2455 16),(R Z6468 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z189 u76 76),Z3295,Z7449,(R Z189 u76 76)⟩,⟨Z1213,Z4636,Z1213,Z1213⟩,⟨Z1880,Z5408,Z1880,Z1880⟩,⟨Z2628,Z6800,Z2628,Z2628⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3555,Z7588,(R (R Z402 u70 70) u88 88)⟩,⟨Z1392,Z4855,Z1392,Z1392⟩,⟨Z2057,Z5754,Z2057,Z2057⟩,⟨(R u126 Z2780 126),(R Z6911 u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3773,(R Z7680 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,(R (R Z4992 u12 12) u76 76),Z1518,Z1518⟩,⟨(R u43 Z2222 43),(R Z6062 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7002 u70 70),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3147 109),Z7263,(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4118 u12 12) u76 76),Z7819,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5269,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z257,Z3320,Z7479,Z257⟩,⟨(R u26 Z1258 26),(R (R Z4739 u12 12) u76 76),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨Z2662,(R Z6828 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z512,Z3616,Z7624,Z512⟩,⟨Z1418,Z4880,Z1418,Z1418⟩,⟨Z2079,Z5779,Z2079,Z2079⟩,⟨Z2821,(R Z6944 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z957 u23 23),Z3826,Z7708,(R Z957 u23 23)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R Z5011 u12 12) u76 76),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2978 126),(R Z7027 u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u126 (R Z3209 u110 110) 126),Z7406,(R Z87 u70 70)⟩,⟨Z1111,Z4310,Z1111,Z1111⟩,⟨Z1782,Z5293,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6713 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3382,Z7518,(R u87 Z332 87)⟩,⟨(R u26 Z1312 26),Z4775,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5507,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2680,Z6859,Z2680,Z2680⟩⟩,⟨⟨(R u109 Z659 109),Z3672,(R Z7644 u88 88),(R u109 Z659 109)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z4928 u12 12) u76 76),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2095,Z5819,Z2095,Z2095⟩,⟨Z2847,(R Z6963 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z990,Z3880,Z7739,Z990⟩,⟨Z1601,(R (R Z5030 u12 12) u76 76),Z1601,Z1601⟩,⟨(R Z2294 u76 76),Z6312,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3037 107),(R Z7109 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3264,(R Z7428 u88 88),Z141⟩,⟨(R u87 Z1185 87),Z4542,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6742,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z3498,(R Z7567 u88 88),Z359⟩,⟨(R u26 Z1328 26),Z4798,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2032,Z5709,Z2032,Z2032⟩,⟨Z2737,(R Z6887 u70 70),Z2737,Z2737⟩⟩,⟨⟨Z767,Z3722,(R Z7661 u88 88),Z767⟩,⟨Z1494,(R (R Z4947 u12 12) u76 76),Z1494,Z1494⟩,⟨Z2177,Z5867,Z2177,Z2177⟩,⟨Z2865,(R (R Z6979 u70 70) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z1006,Z4016,Z7769,Z1006⟩,⟨Z1625,(R (R Z5050 u12 12) u76 76),Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3077,Z7192,Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3104,(R Z7236 u88 88),(R u65 Z23 65)⟩,⟨Z1051,(R (R Z4084 u12 12) u76 76),Z7795,Z1051⟩,⟨Z1658,Z5252,Z1658,Z1658⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6486 u88 88),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z193 u76 76),(R u126 Z3302 126),Z7454,(R Z193 u76 76)⟩,⟨Z1217,Z4696,Z1217,Z1217⟩,⟨Z1886,Z5414,Z1886,Z1886⟩,⟨Z2646,Z6809,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3575,Z7598,(R u1 Z414 1)⟩,⟨Z1397,Z4861,Z1397,Z1397⟩,⟨Z2061,Z5760,Z2061,Z2061⟩,⟨Z2795,(R Z6916 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u26 Z894 26),Z3795,(R Z7684 u88 88),(R u26 Z894 26)⟩,⟨(R u26 Z1524 26),(R (R Z4997 u12 12) u76 76),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2226 107),(R Z6070 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R Z7006 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3186 126),Z7274,(R u1 Z40 1)⟩,⟨Z1099,Z4214,Z7827,Z1099⟩,⟨Z1748,Z5273,Z1748,Z1748⟩,⟨(R u113 Z2513 113),Z6598,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3328,Z7485,Z270⟩,⟨Z1292,(R (R Z4743 u12 12) u76 76),Z1292,Z1292⟩,⟨Z1959,Z5483,Z1959,Z1959⟩,⟨Z2667,Z6840,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z554 107),Z3632,Z7632,(R u107 Z554 107)⟩,⟨(R u26 Z1426 26),Z4889,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R Z6948 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z962 u23 23),Z3831,Z7723,(R Z962 u23 23)⟩,⟨Z1576,(R (R Z5015 u12 12) u76 76),Z1576,Z1576⟩,⟨(R u43 Z2243 43),Z6194,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z2989 126),(R Z7032 u70 70),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3229,Z7412,(R u1 Z100 1)⟩,⟨Z1115,Z4328,Z1115,Z1115⟩,⟨(R u43 Z1802 43),Z5300,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3390,Z7531,(R u87 Z336 87)⟩,⟨(R u26 Z1316 26),Z4780,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2003,Z5658,Z2003,Z2003⟩,⟨(R u49 Z2694 49),Z6868,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z703 78),Z3682,(R Z7649 u88 88),(R u78 Z703 78)⟩,⟨Z1471,(R (R Z4932 u12 12) u76 76),Z1471,Z1471⟩,⟨Z2099,Z5832,Z2099,Z2099⟩,⟨Z2851,(R Z6967 u70 70),Z2851,Z2851⟩⟩,⟨⟨Z994,Z3884,Z7744,Z994⟩,⟨(R u87 Z1606 87),(R (R Z5035 u12 12) u76 76),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),Z6332,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R Z7117 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z164,Z3272,(R Z7432 u88 88),Z164⟩,⟨(R u87 Z1189 87),Z4574,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1863,Z5375,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6760,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3506,(R Z7571 u88 88),(R u16 Z364 16)⟩,⟨Z1360,Z4805,Z1360,Z1360⟩,⟨Z2044,Z5713,Z2044,Z2044⟩,⟨(R Z2756 u62 62),(R Z6894 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z775 u80 80),Z3739,(R Z7666 u88 88),(R Z775 u80 80)⟩,⟨Z1500,(R (R Z4954 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2201,Z6006,Z2201,Z2201⟩,⟨Z2871,(R Z6983 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z1017,Z4036,Z7774,Z1017⟩,⟨(R u16 Z1631 16),Z5197,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,Z7200,Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3124 45),Z7247,(R u65 Z27 65)⟩,⟨Z1067,(R (R Z4096 u12 12) u76 76),Z7802,Z1067⟩,⟨(R (R Z1675 u80 80) u88 88),Z5258,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),(R u126 Z3306 126),Z7459,(R u1 Z206 1)⟩,⟨(R Z1222 u23 23),Z4712,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1890,Z5449,Z1890,Z1890⟩,⟨Z2650,(R Z6819 u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3594,Z7602,(R u65 Z446 65)⟩,⟨Z1408,Z4867,Z1408,Z1408⟩,⟨Z2065,Z5767,Z2065,Z2065⟩,⟨(R Z2810 u23 23),(R Z6935 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z922,Z3811,Z7691,Z922⟩,⟨(R u78 Z1548 78),(R (R Z5002 u12 12) u76 76),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2230 107),(R Z6094 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R Z7015 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3193 126),Z7284,(R u1 Z44 1)⟩,⟨Z1103,Z4232,Z7836,Z1103⟩,⟨Z1768,Z5280,Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3353,Z7497,Z300⟩,⟨(R Z1302 u90 90),(R (R Z4747 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1967,Z5490,Z1967,Z1967⟩,⟨Z2672,Z6848,Z2672,Z2672⟩⟩,⟨⟨(R Z559 u76 76),Z3641,(R Z7636 u88 88),(R Z559 u76 76)⟩,⟨Z1446,Z4898,Z1446,Z1446⟩,⟨Z2087,Z5792,Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z6955 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z970,Z3859,Z7729,Z970⟩,⟨Z1584,(R (R Z5020 u12 12) u76 76),Z1584,Z1584⟩,⟨(R u43 Z2248 43),Z6296,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),(R Z7070 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3236,Z7417,(R u65 Z117 65)⟩,⟨Z1130,Z4350,Z1130,Z1130⟩,⟨(R u107 Z1819 107),Z5306,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6723 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3465,Z7536,(R u87 Z346 87)⟩,⟨(R u26 Z1320 26),Z4788,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2020,Z5682,Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z3691,(R Z7653 u88 88),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1479,(R (R Z4937 u12 12) u76 76),Z1479,Z1479⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5847,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,(R (R Z6971 u70 70) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z998,(R (R Z3898 u12 12) u76 76),Z7759,Z998⟩,⟨Z1611,(R (R Z5039 u12 12) u76 76),Z1611,Z1611⟩,⟨(R u45 Z2312 45),Z6344,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3063,Z7144,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z173,Z3282,Z7436,Z173⟩,⟨(R u87 Z1193 87),Z4592,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1869,Z5381,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6783,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3524,(R Z7575 u88 88),(R u16 Z368 16)⟩,⟨Z1383,Z4812,Z1383,Z1383⟩,⟨Z2049,Z5732,Z2049,Z2049⟩,⟨(R u126 Z2768 126),(R Z6899 u70 70),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u16 Z787 16),Z3760,(R Z7672 u88 88),(R u16 Z787 16)⟩,⟨Z1507,(R (R Z4958 u12 12) u76 76),Z1507,Z1507⟩,⟨Z2205,(R Z6042 u70 70),Z2205,Z2205⟩,⟨Z2878,(R Z6990 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z1024,(R (R Z4060 u12 12) u76 76),Z7779,Z1024⟩,⟨Z1636,Z5204,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6442,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3092,Z7216,Z3092,Z3092⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37434 ok37434)
