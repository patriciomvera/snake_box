import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34676 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 64065) (lf 13081412925496) (lf 3589)) (node (lf 10280714512909316) (lf 26886332488) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 50163359) (lf 17484844949600) (lf 50163359) (lf 50163359)) (node (lf 59095757) (lf 8315212405953544) (lf 59095757) (lf 59095757))) (node (node (lf 9293625259201028) (lf 203051) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 14641550885) (lf 17336668053520) (lf 14641550885) (lf 14641550885)) (node (lf 14114132489) (lf 15972888006676) (lf 14114132489) (lf 14114132489)) (node (lf 62245573) (lf 21513664532) (lf 62245573) (lf 62245573))) (node (node (lf 18702447682062) (lf 214359) (lf 18702447682062) (lf 18702447682062)) (node (lf 10770410849977362) (lf 8951007962242078) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 107089) (lf 16247770634278) (lf 107089) (lf 107089)) (node (lf 17349179185324) (lf 31180509244) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 24872563337) (lf 26210263056) (lf 24872563337) (lf 24872563337)) (node (lf 94873) (lf 7261749530628154) (lf 94873) (lf 94873)) (node (lf 60999) (lf 31703737916) (lf 60999) (lf 60999)) (node (lf 64874167) (lf 16377544472614) (lf 64874167) (lf 64874167)))) (node (node (node (lf 83591) (lf 206083) (lf 15969252575292) (lf 83591)) (node (lf 118439) (lf 33874049136) (lf 118439) (lf 118439)) (node (lf 11263474171670576) (lf 14524541333512) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 130783) (lf 15961199507464) (lf 130783) (lf 130783))) (node (node (lf 73355) (lf 214327) (lf 73355) (lf 73355)) (node (lf 62216869) (lf 7050088977301528) (lf 62216869) (lf 62216869)) (node (lf 7614145052117128) (lf 28371402820) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61198023) (lf 15962810120212) (lf 61198023) (lf 61198023))) (node (node (lf 7330465535302792) (lf 199017) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 47008405) (lf 13217254375468) (lf 47008405) (lf 47008405)) (node (lf 15187876369) (lf 15971283161130) (lf 15187876369) (lf 15187876369)) (node (lf 62770895) (lf 11429460593700) (lf 62770895) (lf 62770895))) (node (node (lf 49102491) (lf 21918965790) (lf 49102491) (lf 49102491)) (node (lf 33738815147) (lf 7472856570040384) (lf 33738815147) (lf 33738815147)) (node (lf 102039) (lf 14527778299972) (lf 102039) (lf 102039)) (node (lf 32302651) (lf 14316489177130) (lf 32302651) (lf 32302651)))) (node (node (node (lf 39129733) (lf 198933) (lf 8177093504442430) (lf 39129733)) (node (lf 48587429) (lf 8948669620967440) (lf 48587429) (lf 48587429)) (node (lf 5840188786643076100) (lf 29972569102) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 58987) (lf 10189557213198) (lf 58987) (lf 58987))) (node (node (lf 88709) (lf 219457) (lf 88709) (lf 88709)) (node (lf 62750379) (lf 8951419473799192) (lf 62750379) (lf 62750379)) (node (lf 11687544482993220) (lf 15348108648484) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 28628523) (lf 12254925841450) (lf 28628523) (lf 28628523))) (node (node (lf 40184467) (lf 212339) (lf 40184467) (lf 40184467)) (node (lf 7664848407) (lf 17477865627692) (lf 7664848407) (lf 7664848407)) (node (lf 15421268400328) (lf 14526162438192) (lf 15421268400328) (lf 15421268400328)) (node (lf 29678161) (lf 12666411184164) (lf 29678161) (lf 29678161))) (node (node (lf 25677346447) (lf 24470413366) (lf 25677346447) (lf 25677346447)) (node (lf 21732013667372) (lf 8881056097806400) (lf 21732013667372) (lf 21732013667372)) (node (lf 59093705) (lf 16799283079276) (lf 59093705) (lf 59093705)) (node (lf 16807942717) (lf 12255704933424) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 39654023) (lf 218399) (lf 39654023) (lf 39654023)) (node (lf 87595) (lf 8950044010512400) (lf 87595) (lf 87595)) (node (lf 27037191) (lf 15972886433806) (lf 27037191) (lf 27037191)) (node (lf 117349) (lf 6908250634084366) (lf 117349) (lf 117349))) (node (node (lf 41755279) (lf 216397) (lf 41755279) (lf 41755279)) (node (lf 15183667729) (lf 7894102402167838) (lf 15183667729) (lf 15183667729)) (node (lf 14918915599) (lf 16247770109988) (lf 14918915599) (lf 14918915599)) (node (lf 16805829165) (lf 16241460828208) (lf 16805829165) (lf 16805829165))) (node (node (lf 48049811) (lf 21915272720) (lf 48049811) (lf 48049811)) (node (lf 8668024526163094) (lf 8880504999811126) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 15725791765) (lf 16385212734514) (lf 15725791765) (lf 15725791765)) (node (lf 32827989) (lf 8388196248887332) (lf 32827989) (lf 32827989))) (node (node (lf 59064977) (lf 14044996081728) (lf 59064977) (lf 59064977)) (node (lf 25954186935) (lf 17481623724104) (lf 25954186935) (lf 25954186935)) (node (lf 114387) (lf 5992631513925640) (lf 114387) (lf 114387)) (node (lf 17557085609182) (lf 8176266991667248) (lf 17557085609182) (lf 17557085609182))))) (node (node (node (node (lf 5639) (lf 57953) (lf 16242520913976) (lf 5639)) (node (lf 84613) (lf 17482178690124) (lf 84613) (lf 84613)) (node (lf 8950050334534814) (lf 29976733232) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 66435797) (lf 8174887233413128) (lf 66435797) (lf 66435797))) (node (node (lf 52761223) (lf 215341) (lf 52761223) (lf 52761223)) (node (lf 14645748269) (lf 10878107794456) (lf 14645748269) (lf 14645748269)) (node (lf 5912387943877871624) (lf 28363014180) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60132005) (lf 8385170444404756) (lf 60132005) (lf 60132005))) (node (node (lf 46473871) (lf 215387) (lf 46473871) (lf 46473871)) (node (lf 5516420955310408722) (lf 17475986579486) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 10892384785) (lf 15348110221354) (lf 10892384785) (lf 10892384785)) (node (lf 17075330639) (lf 14319194513470) (lf 17075330639) (lf 17075330639))) (node (node (lf 7612489329617032) (lf 13216056901656) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8471737899) (lf 14043767150650) (lf 8471737899) (lf 8471737899)) (node (lf 111315) (lf 31999188028) (lf 111315) (lf 111315)) (node (lf 17487962426550) (lf 12117460672554) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 99979) (lf 198921) (lf 15970863194172) (lf 99979)) (node (lf 60649127) (lf 6765864145661968) (lf 60649127) (lf 60649127)) (node (lf 13288408703136) (lf 15349980363784) (lf 13288408703136) (lf 13288408703136)) (node (lf 30257029793) (lf 6909211901459464) (lf 30257029793) (lf 30257029793))) (node (node (lf 40705675) (lf 202041) (lf 40705675) (lf 40705675)) (node (lf 46487183) (lf 8879676339552280) (lf 46487183) (lf 46487183)) (node (lf 8177645701662856) (lf 31193907304) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62770855) (lf 11704364717092) (lf 62770855) (lf 62770855))) (node (node (lf 39660179) (lf 209257) (lf 39660179) (lf 39660179)) (node (lf 64320165) (lf 8950597524426796) (lf 64320165) (lf 64320165)) (node (lf 15192072721) (lf 16383600024618) (lf 15192072721) (lf 15192072721)) (node (lf 29679213) (lf 6696735035905060) (lf 29679213) (lf 29679213))) (node (node (lf 79509) (lf 13217241782307) (lf 79509) (lf 79509)) (node (lf 17205419664554) (lf 8950600208781376) (lf 17205419664554) (lf 17205419664554)) (node (lf 25473621) (lf 15971293122640) (lf 25473621) (lf 25473621)) (node (lf 66451131) (lf 16790399776810) (lf 66451131) (lf 66451131)))) (node (node (node (lf 84613) (lf 206101) (lf 8390126299830352) (lf 84613)) (node (lf 61174437) (lf 8949356815739920) (lf 61174437) (lf 61174437)) (node (lf 30789702341) (lf 14522663851022) (lf 30789702341) (lf 30789702341)) (node (lf 124645) (lf 21512091662) (lf 124645) (lf 124645))) (node (node (lf 73231) (lf 202053) (lf 73231) (lf 73231)) (node (lf 62738063) (lf 17475181273112) (lf 62738063) (lf 62738063)) (node (lf 53843653) (lf 22033496100) (lf 53843653) (lf 53843653)) (node (lf 65919723) (lf 14316510158890) (lf 65919723) (lf 65919723))) (node (node (lf 55915157) (lf 203659) (lf 55915157) (lf 55915157)) (node (lf 5586648824694721558) (lf 7471893155181622) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15421268398224) (lf 15971284734000) (lf 15421268398224) (lf 15421268398224)) (node (lf 29676081) (lf 14315683870756) (lf 29676081) (lf 29676081))) (node (node (lf 7824008820896910) (lf 13770116599866) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740697631) (lf 8952249476235328) (lf 8740697631) (lf 8740697631)) (node (lf 48733) (lf 9776435043336) (lf 48733) (lf 48733)) (node (lf 34022746332) (lf 8316179847344176) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 43851399) (lf 202021) (lf 43851399) (lf 43851399)) (node (lf 10492234942923786) (lf 13763252097040) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 60661447) (lf 14521860114452) (lf 60661447) (lf 60661447)) (node (lf 27576869) (lf 13075775780878) (lf 27576869) (lf 27576869))) (node (node (lf 54337163) (lf 215375) (lf 54337163) (lf 54337163)) (node (lf 20905770115600) (lf 7050089782607902) (lf 20905770115600) (lf 20905770115600)) (node (lf 6020685853485730830) (lf 14523475451942) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6561611424266754092) (lf 14317583900722) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 6414433838244998) (lf 12803737941008) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8739122713) (lf 8952248134058038) (lf 8739122713) (lf 8739122713)) (node (lf 6128982939130169364) (lf 14526164535352) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 34021427925) (lf 11704606938150) (lf 34021427925) (lf 34021427925))) (node (node (lf 7894515137982608) (lf 14594341644352) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 50691767) (lf 8881882342146124) (lf 50691767) (lf 50691767)) (node (lf 128723) (lf 7329637663262728) (lf 128723) (lf 128723)) (node (lf 8989227831901374) (lf 8317829114798128) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 4650039322884967428) (lf 197891) (lf 7331843128985656) (lf 4650039322884967428)) (node (lf 13838863879) (lf 17345008171086) (lf 13838863879) (lf 13838863879)) (node (lf 17071677) (lf 29972566024) (lf 17071677) (lf 17071677)) (node (lf 129757) (lf 12662653087752) (lf 129757) (lf 129757))) (node (node (lf 52765321) (lf 207153) (lf 52765321) (lf 52765321)) (node (lf 46488235) (lf 6556820569615384) (lf 46488235) (lf 46488235)) (node (lf 29180138181) (lf 29975199786) (lf 29180138181) (lf 29180138181)) (node (lf 31248999) (lf 8315214016566292) (lf 31248999) (lf 31248999))) (node (node (lf 28093784719) (lf 213345) (lf 28093784719) (lf 28093784719)) (node (lf 49112723) (lf 6768204365984812) (lf 49112723) (lf 49112723)) (node (lf 15192072783) (lf 28364535850) (lf 15192072783) (lf 15192072783)) (node (lf 12886153900119142) (lf 16245755795536) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 15482395) (lf 21917392920) (lf 15482395) (lf 15482395)) (node (lf 8202769947) (lf 8880642975636538) (lf 8202769947) (lf 8202769947)) (node (lf 111255) (lf 14526166108222) (lf 111255) (lf 111255)) (node (lf 59961) (lf 8315629286219818) (lf 59961) (lf 59961)))) (node (node (node (lf 68101) (lf 208137) (lf 16248963387452) (lf 68101)) (node (lf 43862665) (lf 7891764060893200) (lf 43862665) (lf 43862665)) (node (lf 25952346272) (lf 14311929716744) (lf 25952346272) (lf 25952346272)) (node (lf 15491736383648) (lf 8176261622958088) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 53302923) (lf 199997) (lf 53302923) (lf 53302923)) (node (lf 62743207) (lf 13764325838872) (lf 62743207) (lf 62743207)) (node (lf 54368971) (lf 31999213678) (lf 54368971) (lf 54368971)) (node (lf 27577929) (lf 14315704852516) (lf 27577929) (lf 27577929))) (node (node (lf 7400970914441363) (lf 204141) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32797451428) (lf 14179327056940) (lf 32797451428) (lf 32797451428)) (node (lf 28105874121) (lf 14523746509872) (lf 28105874121) (lf 28105874121)) (node (lf 15195755089) (lf 6486041118662692) (lf 15195755089) (lf 15195755089))) (node (node (lf 29569922196) (lf 15419380383788) (lf 29569922196) (lf 29569922196)) (node (lf 8809174868251802) (lf 8950875086690368) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 49753) (lf 16385220598864) (lf 49753) (lf 49753)) (node (lf 65922747) (lf 8316591358901290) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51726981) (lf 214297) (lf 51726981) (lf 51726981)) (node (lf 61170313) (lf 8949631693648912) (lf 61170313) (lf 61170313)) (node (lf 7473132551373956) (lf 14524542906382) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124647) (lf 5992632319232014) (lf 124647) (lf 124647))) (node (node (lf 10611335695) (lf 211273) (lf 10611335695) (lf 10611335695)) (node (lf 16378902432910) (lf 6556821374921758) (lf 16378902432910) (lf 16378902432910)) (node (lf 58041037) (lf 15349987703844) (lf 58041037) (lf 58041037)) (node (lf 62772939) (lf 16790411339818) (lf 62772939) (lf 62772939))) (node (node (lf 8139287) (lf 215971) (lf 8139287) (lf 8139287)) (node (lf 5588619561984085014) (lf 8949636793922614) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42563) (lf 16383601597488) (lf 42563) (lf 42563)) (node (lf 6669628066400871474) (lf 16789594470436) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 42286737) (lf 15419384053818) (lf 42286737) (lf 42286737)) (node (lf 17062723103) (lf 7262026287585352) (lf 17062723103) (lf 17062723103)) (node (lf 42523) (lf 11291504691208) (lf 42523) (lf 42523)) (node (lf 130687) (lf 15966568216624) (lf 130687) (lf 130687)))) (node (node (node (lf 9802355207) (lf 197927) (lf 9802355207) (lf 9802355207)) (node (lf 49108619) (lf 7895474912664592) (lf 49108619) (lf 49108619)) (node (lf 14112034373) (lf 15348104454164) (lf 14112034373) (lf 14112034373)) (node (lf 30722629) (lf 16236883769358) (lf 30722629) (lf 30722629))) (node (node (lf 54345359) (lf 206161) (lf 54345359) (lf 54345359)) (node (lf 46488209) (lf 7894514719031326) (lf 46488209) (lf 46488209)) (node (lf 32132931215) (lf 28363487270) (lf 32132931215) (lf 32132931215)) (node (lf 31871310509) (lf 13493755480120) (lf 31871310509) (lf 31871310509))) (node (node (lf 9855475836790792) (lf 13213484482576) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 21449081646104) (lf 7050093540704314) (lf 21449081646104) (lf 21449081646104)) (node (lf 8600134121530564) (lf 16246164740152) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17350255036628) (lf 8315628749348902) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 26147) (lf 25812590656) (lf 26147) (lf 26147)) (node (lf 66945727) (lf 8952251355283534) (lf 66945727) (lf 66945727)) (node (lf 128667) (lf 7329775102217224) (lf 128667) (lf 128667)) (node (lf 33356353) (lf 8600953361059888) (lf 33356353) (lf 33356353))))) (node (node (node (node (lf 83589) (lf 201987) (lf 16243326221372) (lf 83589)) (node (lf 10351222038742022) (lf 30115946592) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740172337) (lf 14522662278152) (lf 8740172337) (lf 8740172337)) (node (lf 65119) (lf 8316174478635016) (lf 65119) (lf 65119))) (node (node (lf 11279883) (lf 202035) (lf 11279883) (lf 11279883)) (node (lf 62216875) (lf 6768201681630232) (lf 62216875) (lf 62216875)) (node (lf 31329723081) (lf 29978869816) (lf 31329723081) (lf 31329723081)) (node (lf 29150759) (lf 8315626333429780) (lf 29150759) (lf 29150759))) (node (node (lf 46482065) (lf 197987) (lf 46482065) (lf 46482065)) (node (lf 8527424342803602) (lf 7190829151060012) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187876425) (lf 14526160865322) (lf 15187876425) (lf 15187876425)) (node (lf 66969323) (lf 16386415975528) (lf 66969323) (lf 66969323))) (node (node (lf 79499) (lf 13216058474526) (lf 79499) (lf 79499)) (node (lf 16524273195) (lf 17342305198138) (lf 16524273195) (lf 16524273195)) (node (lf 114375) (lf 15972899016766) (lf 114375) (lf 114375)) (node (lf 13237448400220216) (lf 7331016616210474) (lf 13237448400220216) (lf 13237448400220216)))) (node (node (node (lf 9710085) (lf 211217) (lf 16799258171452) (lf 9710085)) (node (lf 61170343) (lf 6766276462525456) (lf 61170343) (lf 61170343)) (node (lf 102083) (lf 16247762769928) (lf 102083) (lf 102083)) (node (lf 54885) (lf 8599298724896776) (lf 54885) (lf 54885))) (node (node (lf 74373) (lf 203071) (lf 74373) (lf 74373)) (node (lf 50157223) (lf 14176642702360) (lf 50157223) (lf 50157223)) (node (lf 8247326714725514) (lf 15346766466084) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61197001) (lf 12116950016038) (lf 61197001) (lf 61197001))) (node (node (lf 18969802318852) (lf 203119) (lf 18969802318852) (lf 18969802318852)) (node (lf 93751) (lf 15416277647404) (lf 93751) (lf 93751)) (node (lf 30253883025) (lf 28366108720) (lf 30253883025) (lf 30253883025)) (node (lf 15195742769) (lf 7330466055086116) (lf 15195742769) (lf 15195742769))) (node (node (lf 10069198377858062) (lf 17343525746732) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16794286637) (lf 8880643780942912) (lf 16794286637) (lf 16794286637)) (node (lf 45593) (lf 16386432490600) (lf 45593) (lf 45593)) (node (lf 32831085) (lf 8599303288299562) (lf 32831085) (lf 32831085)))) (node (node (node (lf 10231303) (lf 210207) (lf 10231303) (lf 10231303)) (node (lf 15966584522888) (lf 7472300371771408) (lf 15966584522888) (lf 15966584522888)) (node (lf 101959) (lf 15349981936654) (lf 101959) (lf 101959)) (node (lf 120483) (lf 11701385712654) (lf 120483) (lf 120483))) (node (node (lf 38084235) (lf 221513) (lf 38084235) (lf 38084235)) (node (lf 90673) (lf 12528180554782) (lf 90673) (lf 90673)) (node (lf 62241485) (lf 15352403632164) (lf 62241485) (lf 62241485)) (node (lf 121453) (lf 13080364874800) (lf 121453) (lf 121453))) (node (node (lf 14429703) (lf 213919) (lf 14429703) (lf 14429703)) (node (lf 33201942195) (lf 13218596552758) (lf 33201942195) (lf 33201942195)) (node (lf 124627) (lf 28366633010) (lf 124627) (lf 124627)) (node (lf 65924851) (lf 7331840444631076) (lf 65924851) (lf 65924851))) (node (node (lf 42283665) (lf 17480968371258) (lf 42283665) (lf 42283665)) (node (lf 17062194719) (lf 14183085153352) (lf 17062194719) (lf 17062194719)) (node (lf 113363) (lf 21510518792) (lf 113363) (lf 113363)) (node (lf 34291445487) (lf 7331429738380336) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 9290325648739332) (lf 207143) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 6588487205) (lf 8951418400057360) (lf 6588487205) (lf 6588487205)) (node (lf 14114132549) (lf 15349983509524) (lf 14114132549) (lf 14114132549)) (node (lf 64344805) (lf 8389842563551246) (lf 64344805) (lf 64344805))) (node (node (lf 10876100105) (lf 217429) (lf 10876100105) (lf 10876100105)) (node (lf 50684589) (lf 13765131145246) (lf 50684589) (lf 50684589)) (node (lf 7825252091006094) (lf 15350793537574) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34019318445) (lf 16792290388024) (lf 34019318445) (lf 34019318445))) (node (node (lf 9857679021583368) (lf 15412515341840) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50688695) (lf 7894518477127738) (lf 50688695) (lf 50688695)) (node (lf 48729) (lf 28374507580) (lf 48729) (lf 48729)) (node (lf 60983) (lf 13491315439654) (lf 60983) (lf 60983))) (node (node (lf 91811) (lf 17480969944128) (lf 91811) (lf 91811)) (node (lf 34275686071) (lf 8881883415887956) (lf 34275686071) (lf 34275686071)) (node (lf 24422989) (lf 11700580406280) (lf 24422989) (lf 24422989)) (node (lf 33350241) (lf 8316180115779634) (lf 33350241) (lf 33350241)))))) (node (node (node (node (node (lf 5637) (lf 32825953) (lf 13493731358776) (lf 5637)) (node (lf 20079518696452) (lf 26894721096) (lf 20079518696452) (lf 20079518696452)) (node (lf 66944695) (lf 8954177916565600) (lf 66944695) (lf 66944695)) (node (lf 66437853) (lf 12112897269768) (lf 66437853) (lf 66437853))) (node (node (lf 38081159) (lf 204075) (lf 38081159) (lf 38081159)) (node (lf 14645746219) (lf 17474107531280) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877872708) (lf 16246155302932) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245541) (lf 16239310198804) (lf 62245541) (lf 62245541))) (node (node (lf 9575653213215752) (lf 217431) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 10774259678340642) (lf 15414398599198) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 10892384841) (lf 16385209588774) (lf 10892384841) (lf 10892384841)) (node (lf 8882779749193900) (lf 31717382204) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 6484940155332744) (lf 17336668030480) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 50688665) (lf 7895068232945722) (lf 50688665) (lf 50688665)) (node (lf 36375) (lf 31730751548) (lf 36375) (lf 36375)) (node (lf 66973415) (lf 16789862905894) (lf 66973415) (lf 66973415)))) (node (node (node (lf 99975) (lf 207763) (lf 16244131530812) (lf 99975)) (node (lf 48057991) (lf 34134097008) (lf 48057991) (lf 48057991)) (node (lf 25954185889) (lf 28355622920) (lf 25954185889) (lf 25954185889)) (node (lf 114335) (lf 16236078462984) (lf 114335) (lf 114335))) (node (node (lf 79499) (lf 219447) (lf 79499) (lf 79499)) (node (lf 16241464267940) (lf 7472301445513240) (lf 16241464267940) (lf 16241464267940)) (node (lf 8177095005538440) (lf 29982015556) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197991) (lf 16237689075732) (lf 61197991) (lf 61197991))) (node (node (lf 75283) (lf 201065) (lf 75283) (lf 75283)) (node (lf 64317093) (lf 8879679023906860) (lf 64317093) (lf 64317093)) (node (lf 15192072777) (lf 15972893773866) (lf 15192072777) (lf 15192072777)) (node (lf 66969295) (lf 6204153822991396) (lf 66969295) (lf 66969295))) (node (node (lf 49100435) (lf 26213933086) (lf 49100435) (lf 49100435)) (node (lf 25145726619) (lf 7895069038252096) (lf 25145726619) (lf 25145726619)) (node (lf 126615) (lf 16246167885892) (lf 126615) (lf 126615)) (node (lf 66976507) (lf 15965762910250) (lf 66976507) (lf 66976507)))) (node (node (node (lf 43324037) (lf 199957) (lf 8317831799152708) (lf 43324037)) (node (lf 46484105) (lf 6556819495873552) (lf 46484105) (lf 46484105)) (node (lf 5840189336398889988) (lf 14521858541582) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 6381115388755739682) (lf 11703823127566) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 105093) (lf 222127) (lf 105093) (lf 105093)) (node (lf 62740111) (lf 15413593292824) (lf 62740111) (lf 62740111)) (node (lf 11688645606021706) (lf 15348377084964) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 29152811) (lf 12667242704938) (lf 29152811) (lf 29152811))) (node (node (lf 76435) (lf 214387) (lf 76435) (lf 76435)) (node (lf 8470160935) (lf 8954170937243692) (lf 8470160935) (lf 8470160935)) (node (lf 7895689420968080) (lf 15350796159024) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 29678129) (lf 8316178236731428) (lf 29678129) (lf 29678129))) (node (node (lf 25677344399) (lf 26220224566) (lf 25677344399) (lf 25677344399)) (node (lf 21732014455340) (lf 8951424842508352) (lf 21732014455340) (lf 21732014455340)) (node (lf 59093657) (lf 16799286225004) (lf 59093657) (lf 59093657)) (node (lf 34023009005) (lf 8315767530480688) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 43848327) (lf 220447) (lf 43848327) (lf 43848327)) (node (lf 10488934528992266) (lf 7191375148781584) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 54366919) (lf 16247764342798) (lf 54366919) (lf 54366919)) (node (lf 28627557) (lf 7330463102296078) (lf 28627557) (lf 28627557))) (node (node (lf 54338191) (lf 221517) (lf 54338191) (lf 54338191)) (node (lf 20899323729936) (lf 12803058463774) (lf 20899323729936) (lf 20899323729936)) (node (lf 6020685853485732934) (lf 16385209064484) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6561611630829422668) (lf 16378899782704) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 41758343) (lf 10464705392656) (lf 41758343) (lf 41758343)) (node (lf 8668436978551958) (lf 8880642438765622) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6128983214411523140) (lf 28368205880) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13097123365570644) (lf 8319476771639332) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 59081377) (lf 14182024780864) (lf 59081377) (lf 59081377)) (node (lf 50691771) (lf 7895482965728332) (lf 50691771) (lf 50691771)) (node (lf 128735) (lf 6203737748031496) (lf 128735) (lf 128735)) (node (lf 17557085600958) (lf 8317004481071152) (lf 17557085600958) (lf 17557085600958))))) (node (node (node (node (lf 9735) (lf 57921) (lf 16379960391736) (lf 9735)) (node (lf 117413) (lf 14596229081166) (lf 117413) (lf 117413)) (node (lf 98881) (lf 15343537888264) (lf 98881) (lf 98881)) (node (lf 113365) (lf 8315624722817032) (lf 113365) (lf 113365))) (node (node (lf 40178309) (lf 198961) (lf 40178309) (lf 40178309)) (node (lf 14645746213) (lf 6767239608948760) (lf 14645746213) (lf 14645746213)) (node (lf 28104298181) (lf 29973626916) (lf 28104298181) (lf 28104298181)) (node (lf 8601235784829092) (lf 11427313110036) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 54862479) (lf 221531) (lf 54862479) (lf 54862479)) (node (lf 49114803) (lf 8954169058195486) (lf 49114803) (lf 49114803)) (node (lf 13040393801) (lf 14523744937002) (lf 13040393801) (lf 13040393801)) (node (lf 17074804303) (lf 15969267273796) (lf 17074804303) (lf 17074804303))) (node (node (lf 7612490269928584) (lf 13426107645976) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8471737883) (lf 8880505536682042) (lf 8471737883) (lf 8471737883)) (node (lf 114393) (lf 32002333756) (lf 114393) (lf 114393)) (node (lf 61033) (lf 6697148158074922) (lf 61033) (lf 61033)))) (node (node (node (lf 83603) (lf 200969) (lf 16245742149692) (lf 83603)) (node (lf 31052353159) (lf 7047339124469776) (lf 31052353159) (lf 31052353159)) (node (lf 25953923248) (lf 14526151952392) (lf 25953923248) (lf 25953923248)) (node (lf 30255981217) (lf 7331424369671176) (lf 30255981217) (lf 30255981217))) (node (node (lf 44899979) (lf 205113) (lf 44899979) (lf 44899979)) (node (lf 62743211) (lf 8950045084254232) (lf 62743211) (lf 62743211)) (node (lf 104011) (lf 31197053032) (lf 104011) (lf 104011)) (node (lf 64868007) (lf 12116681580580) (lf 64868007) (lf 64868007))) (node (node (lf 47000211) (lf 199021) (lf 47000211) (lf 47000211)) (node (lf 64320149) (lf 7895341231806508) (lf 64320149) (lf 64320149)) (node (lf 6056784125626454032) (lf 16385210637354) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15195757137) (lf 7330053738222628) (lf 15195757137) (lf 15195757137))) (node (node (lf 82581) (lf 13217242578988) (lf 82581) (lf 82581)) (node (lf 17205419664538) (lf 7895343916161088) (lf 17205419664538) (lf 17205419664538)) (node (lf 23374409) (lf 16246171031632) (lf 23374409) (lf 23374409)) (node (lf 66975475) (lf 6909216464862250) (lf 66975475) (lf 66975475)))) (node (node (node (lf 100997) (lf 208149) (lf 8390129521055848) (lf 100997)) (node (lf 61164169) (lf 6768200607888400) (lf 61164169) (lf 61164169)) (node (lf 27567426181) (lf 15347297571854) (lf 27567426181) (lf 27567426181)) (node (lf 117443) (lf 14315163262990) (lf 117443) (lf 117443))) (node (node (lf 4165213707) (lf 204101) (lf 4165213707) (lf 4165213707)) (node (lf 62750351) (lf 6767240414255134) (lf 62750351) (lf 62750351)) (node (lf 62233291) (lf 28362962980) (lf 62233291) (lf 62233291)) (node (lf 62248651) (lf 15965777612842) (lf 62248651) (lf 62248651))) (node (node (lf 76421) (lf 211321) (lf 76421) (lf 76421)) (node (lf 5588619561984091174) (lf 7894105623393334) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 15421267873936) (lf 15972895346736) (lf 15421267873936) (lf 15421267873936)) (node (lf 15194169905) (lf 15964957603876) (lf 15194169905) (lf 15194169905))) (node (node (lf 7824008820894862) (lf 14044994508858) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062723131) (lf 17343110504512) (lf 17062723131) (lf 17062723131)) (node (lf 47691) (lf 7328125834763272) (lf 47691) (lf 47691)) (node (lf 34022742236) (lf 13080339183664) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 52240007) (lf 204069) (lf 52240007) (lf 52240007)) (node (lf 49109675) (lf 7262018771392528) (lf 49109675) (lf 49109675)) (node (lf 54365831) (lf 14522665423892) (lf 54365831) (lf 54365831)) (node (lf 30726757) (lf 13488094214158) (lf 30726757) (lf 30726757))) (node (node (lf 41754247) (lf 216399) (lf 41754247) (lf 41754247)) (node (lf 10703754299201552) (lf 7190827272011806) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 6020685853350202382) (lf 15348109172774) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6561611630827837484) (lf 15966851354674) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 78361) (lf 12801167619088) (lf 78361) (lf 78361)) (node (lf 17068599) (lf 17341768327222) (lf 17068599) (lf 17068599)) (node (lf 32940337861) (lf 14527775154232) (lf 32940337861) (lf 32940337861)) (node (lf 66448101) (lf 8315216432485414) (lf 66448101) (lf 66448101))) (node (node (lf 18979) (lf 14594751899712) (lf 18979) (lf 18979)) (node (lf 25954184863) (lf 17344721117260) (lf 25954184863) (lf 25954184863)) (node (lf 108187) (lf 8314800089090056) (lf 108187) (lf 108187)) (node (lf 65149) (lf 8388197859500080) (lf 65149) (lf 65149))))) (node (node (node (node (lf 69253) (lf 199555) (lf 13494536666172) (lf 69253)) (node (lf 20210784158726) (lf 17482447125582) (lf 20210784158726) (lf 20210784158726)) (node (lf 8740696625) (lf 14521856968712) (lf 8740696625) (lf 8740696625)) (node (lf 114271) (lf 6908799584595976) (lf 114271) (lf 114271))) (node (node (lf 52769417) (lf 208177) (lf 52769417) (lf 52769417)) (node (lf 31856089771) (lf 7049401782529048) (lf 31856089771) (lf 31856089771)) (node (lf 31327621829) (lf 28366159920) (lf 31327621829) (lf 31327621829)) (node (lf 27577927) (lf 8385582761268244) (lf 27577927) (lf 27577927))) (node (node (lf 42279561) (lf 215393) (lf 42279561) (lf 42279561)) (node (lf 63796915) (lf 7471891813004332) (lf 63796915) (lf 63796915)) (node (lf 13040393745) (lf 29975148586) (lf 13040393745) (lf 13040393745)) (node (lf 12885191691914318) (lf 16383194750032) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 15480339) (lf 26212360216) (lf 15480339) (lf 15480339)) (node (lf 16524801579) (lf 8951011720338490) (lf 16524801579) (lf 16524801579)) (node (lf 108231) (lf 15350799829054) (lf 108231) (lf 108231)) (node (lf 30724665) (lf 12254899627050) (lf 30724665) (lf 30724665)))) (node (node (node (lf 5509637) (lf 212235) (lf 16386402865212) (lf 5509637)) (node (lf 61165221) (lf 10464717189136) (lf 61165221) (lf 61165221)) (node (lf 35395) (lf 15352396292104) (lf 35395) (lf 35395)) (node (lf 15491736379552) (lf 8177086256685064) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 74379) (lf 203069) (lf 74379) (lf 74379)) (node (lf 50160271) (lf 7895338547451928) (lf 50160271) (lf 50160271)) (node (lf 61709003) (lf 32002359406) (lf 61709003) (lf 61709003)) (node (lf 29676105) (lf 15964972306468) (lf 29676105) (lf 29676105))) (node (node (lf 76309) (lf 209261) (lf 76309) (lf 76309)) (node (lf 32797451412) (lf 8951009841290284) (lf 32797451412) (lf 32797451412)) (node (lf 30253883085) (lf 15348380230704) (lf 30253883085) (lf 30253883085)) (node (lf 15195755057) (lf 12116655366180) (lf 15195755057) (lf 15195755057))) (node (node (lf 81439) (lf 23128236076) (lf 81439) (lf 81439)) (node (lf 8740173357) (lf 7473268886903872) (lf 8740173357) (lf 8740173357)) (node (lf 25473561) (lf 16248990390376) (lf 25473561) (lf 25473561)) (node (lf 65918651) (lf 7331841249937450) (lf 65918651) (lf 65918651)))) (node (node (node (lf 69127) (lf 217369) (lf 69127) (lf 69127)) (node (lf 61174409) (lf 7050087903559696) (lf 61174409) (lf 61174409)) (node (lf 8036082504795268) (lf 15349176627214) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118467) (lf 11289068849166) (lf 118467) (lf 118467))) (node (node (lf 9505142734590982) (lf 213321) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 16380783056014) (lf 6767927609027614) (lf 16380783056014) (lf 16380783056014)) (node (lf 62235341) (lf 14526159292452) (lf 62235341) (lf 62235341)) (node (lf 62772907) (lf 12255731147824) (lf 62772907) (lf 62772907))) (node (node (lf 6565383) (lf 221561) (lf 6565383) (lf 6565383)) (node (lf 33201943223) (lf 7190830493237302) (lf 33201943223) (lf 33201943223)) (node (lf 58963) (lf 16385212210224) (lf 58963) (lf 58963)) (node (lf 64875251) (lf 6909215659555876) (lf 64875251) (lf 64875251))) (node (node (lf 50676383) (lf 25007284282) (lf 50676383) (lf 50676383)) (node (lf 8471211551) (lf 7895344989902920) (lf 8471211551) (lf 8471211551)) (node (lf 38427) (lf 11703821554696) (lf 38427) (lf 38427)) (node (lf 33349183) (lf 16241447172144) (lf 33349183) (lf 33349183)))) (node (node (node (lf 3359904261) (lf 200999) (lf 3359904261) (lf 3359904261)) (node (lf 61699755) (lf 14175568960528) (lf 61699755) (lf 61699755)) (node (lf 9816541705) (lf 14524544479252) (lf 9816541705) (lf 9816541705)) (node (lf 30722597) (lf 16374323247118) (lf 30722597) (lf 30722597))) (node (node (lf 7258857692533894) (lf 211285) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 98993) (lf 13215375327262) (lf 98993) (lf 98993)) (node (lf 32132404879) (lf 29974100006) (lf 32132404879) (lf 32132404879)) (node (lf 34019330765) (lf 14318389207096) (lf 34019330765) (lf 34019330765))) (node (node (lf 9857674860046344) (lf 13426105548816) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50688695) (lf 7190831030108218) (lf 50688695) (lf 50688695)) (node (lf 7755433910044820) (lf 29980392508) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 126583) (lf 12254362756134) (lf 126583) (lf 126583))) (node (node (lf 84643) (lf 26222846016) (lf 84643) (lf 84643)) (node (lf 34276212383) (lf 17344989552718) (lf 34276212383) (lf 34276212383)) (node (lf 8811378329097370) (lf 8314937528044552) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 65137) (lf 8390122004863024) (lf 65137) (lf 65137))))) (node (node (node (node (lf 99973) (lf 203659) (lf 16380765699132) (lf 99973)) (node (lf 10351222038742022) (lf 17347424090208) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17070649) (lf 15347295998984) (lf 17070649) (lf 17070649)) (node (lf 48671) (lf 13074970474504) (lf 48671) (lf 48671))) (node (node (lf 11286027) (lf 205107) (lf 11286027) (lf 11286027)) (node (lf 46488229) (lf 7049676660438040) (lf 46488229) (lf 46488229)) (node (lf 31327621769) (lf 55394364) (lf 31327621769) (lf 31327621769)) (node (lf 27037223) (lf 8385995078131732) (lf 27037223) (lf 27037223))) (node (node (lf 54870673) (lf 200035) (lf 54870673) (lf 54870673)) (node (lf 48588453) (lf 7261197895761964) (lf 48588453) (lf 48588453)) (node (lf 10891858449) (lf 15350794586154) (lf 10891858449) (lf 10891858449)) (node (lf 62772943) (lf 16798732839016) (lf 62772943) (lf 62772943))) (node (node (lf 95899) (lf 13426109218846) (lf 95899) (lf 95899)) (node (lf 5660817894048293914) (lf 17479744675898) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126687) (lf 16247776925758) (lf 126687) (lf 126687)) (node (lf 128635) (lf 8316179042037802) (lf 128635) (lf 128635)))) (node (node (node (lf 18098693) (lf 215313) (lf 16799526607932) (lf 18098693)) (node (lf 48582281) (lf 10877034052624) (lf 48582281) (lf 48582281)) (node (lf 104131) (lf 16385201724424) (lf 104131) (lf 104131)) (node (lf 58981) (lf 8319473013542920) (lf 58981) (lf 58981))) (node (node (lf 88721) (lf 205119) (lf 88721) (lf 88721)) (node (lf 44912271) (lf 7895888303269912) (lf 44912271) (lf 44912271)) (node (lf 105037) (lf 14522669618212) (lf 105037) (lf 105037)) (node (lf 31333140680) (lf 22322116646) (lf 31333140680) (lf 31333140680))) (node (node (lf 9716662359303172) (lf 205711) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8470687283) (lf 8881878047178796) (lf 8470687283) (lf 8470687283)) (node (lf 30253882057) (lf 29976721456) (lf 30253882057) (lf 30253882057)) (node (lf 29678185) (lf 8174890991509540) (lf 29678185) (lf 29678185))) (node (node (lf 10069198377856014) (lf 13218609922102) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 21723960603692) (lf 8951012525644864) (lf 21723960603692) (lf 21723960603692)) (node (lf 59093717) (lf 16798749354088) (lf 59093717) (lf 59093717)) (node (lf 32828013) (lf 8319477576945706) (lf 32828013) (lf 32828013)))) (node (node (node (lf 10235399) (lf 213279) (lf 10235399) (lf 10235399)) (node (lf 15967658264712) (lf 7894512839983120) (lf 15967658264712) (lf 15967658264712)) (node (lf 20746823) (lf 15350787246094) (lf 20746823) (lf 20746823)) (node (lf 124611) (lf 8174475721856014) (lf 124611) (lf 124611))) (node (node (lf 27821153931) (lf 211277) (lf 27821153931) (lf 27821153931)) (node (lf 8737020433) (lf 8878989950086174) (lf 8737020433) (lf 8737020433)) (node (lf 8318658068976836) (lf 15971281588260) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16806894157) (lf 13492681738288) (lf 16806894157) (lf 16806894157))) (node (node (lf 40185491) (lf 211867) (lf 40185491) (lf 40185491)) (node (lf 6697699689188502) (lf 8879680366084150) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108179) (lf 15349991373874) (lf 108179) (lf 108179)) (node (lf 65922739) (lf 8317002870458404) (lf 65922739) (lf 65922739))) (node (node (lf 50676377) (lf 13769707917376) (lf 50676377) (lf 50676377)) (node (lf 11193036841708574) (lf 14595402016840) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 113355) (lf 13490527963144) (lf 113355) (lf 113355)) (node (lf 34291445439) (lf 8175854674803760) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 9293624183622660) (lf 208167) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8200149547) (lf 15412519550992) (lf 8200149547) (lf 8200149547)) (node (lf 10890807817) (lf 15350788818964) (lf 10890807817) (lf 10890807817)) (node (lf 61196997) (lf 8390117441460238) (lf 61196997) (lf 61196997))) (node (node (lf 10884489743) (lf 221525) (lf 10884489743) (lf 10884489743)) (node (lf 50684561) (lf 14040009054238) (lf 50684561) (lf 50684561)) (node (lf 8389164252632206) (lf 15352404156454) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17349179197644) (lf 25543343164) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 9857679021582344) (lf 15419373043728) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 48590489) (lf 13219133423674) (lf 48590489) (lf 48590489)) (node (lf 45639) (lf 29985120316) (lf 45639) (lf 45639)) (node (lf 33353271) (lf 14315952306214) (lf 33353271) (lf 33353271))) (node (node (lf 84517) (lf 14045667956808) (lf 84517) (lf 84517)) (node (lf 50165407) (lf 17345794859092) (lf 50165407) (lf 50165407)) (node (lf 32815701) (lf 6696731277808648) (lf 32815701) (lf 32815701)) (node (lf 33350209) (lf 15966836652082) (lf 33350209) (lf 33350209)))))) (node (node (node (node (node (lf 9733) (lf 32825921) (lf 14318368225336) (lf 9733)) (node (lf 10280714512909316) (lf 27431592012) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34275683999) (lf 17488603052144) (lf 34275683999) (lf 34275683999)) (node (lf 115421) (lf 6908249828777992) (lf 115421) (lf 115421))) (node (node (lf 27015844487) (lf 207147) (lf 27015844487) (lf 27015844487)) (node (lf 8200149541) (lf 8954167179147280) (lf 8200149541) (lf 8200149541)) (node (lf 5911824443228325896) (lf 16247765915668) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64342725) (lf 6203739358644244) (lf 64342725) (lf 64342725))) (node (node (lf 38084233) (lf 210267) (lf 38084233) (lf 38084233)) (node (lf 10774259140674578) (lf 8952244912832542) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 13040393805) (lf 16795915839526) (lf 13040393805) (lf 13040393805)) (node (lf 17349177612460) (lf 31985818684) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 7610840062175368) (lf 17474107508240) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 95803) (lf 13768889241658) (lf 95803) (lf 95803)) (node (lf 60951) (lf 31703744060) (lf 60951) (lf 60951)) (node (lf 66973367) (lf 8317003138893862) (lf 66973367) (lf 66973367)))) (node (node (node (lf 75403) (lf 209815) (lf 16381571008572) (lf 75403)) (node (lf 60649127) (lf 34142485616) (lf 60649127) (lf 60649127)) (node (lf 25954181793) (lf 29966235656) (lf 25954181793) (lf 25954181793)) (node (lf 115297) (lf 16373517940744) (lf 115297) (lf 115297))) (node (node (lf 87691) (lf 198969) (lf 87691) (lf 87691)) (node (lf 46487207) (lf 7894513913724952) (lf 46487207) (lf 46487207)) (node (lf 8177644761352328) (lf 28374548560) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64872167) (lf 16375128553492) (lf 64872167) (lf 64872167))) (node (node (lf 6040083) (lf 202089) (lf 6040083) (lf 6040083)) (node (lf 64317077) (lf 8950047768608812) (lf 64317077) (lf 64317077)) (node (lf 13040390673) (lf 16246161070122) (lf 13040390673) (lf 13040390673)) (node (lf 17486886587598) (lf 6485628801799204) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 49100427) (lf 17343522076702) (lf 49100427) (lf 49100427)) (node (lf 33737762475) (lf 13769694548032) (lf 33737762475) (lf 33737762475)) (node (lf 8670640303869078) (lf 16247778498628) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66451187) (lf 16240641865770) (lf 66451187) (lf 66451187)))) (node (node (node (lf 51712645) (lf 202005) (lf 8319482677219408) (lf 51712645)) (node (lf 61170341) (lf 6767925729979408) (lf 61170341) (lf 61170341)) (node (lf 5840189336935760900) (lf 15346492262414) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118501) (lf 12116139991054) (lf 118501) (lf 118501))) (node (node (lf 105133) (lf 198981) (lf 105133) (lf 105133)) (node (lf 50155151) (lf 8952244107526168) (lf 50155151) (lf 50155151)) (node (lf 11688645606021700) (lf 14524548673572) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 28087851) (lf 22858987562) (lf 28087851) (lf 28087851))) (node (node (lf 40184453) (lf 205173) (lf 40184453) (lf 40184453)) (node (lf 8470154775) (lf 6768205708162102) (lf 8470154775) (lf 8470154775)) (node (lf 14390073069712) (lf 14527773057072) (lf 14390073069712) (lf 14390073069712)) (node (lf 15195218481) (lf 13078728570916) (lf 15195218481) (lf 15195218481))) (node (node (lf 7821947101064334) (lf 13219146793018) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 97855) (lf 15418962001984) (lf 97855) (lf 97855)) (node (lf 56988313) (lf 11014210853896) (lf 56988313) (lf 56988313)) (node (lf 17419646130396) (lf 12668021796912) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 52236935) (lf 198949) (lf 52236935) (lf 52236935)) (node (lf 10492234943190562) (lf 7261743893483536) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 60658375) (lf 16385203297294) (lf 60658375) (lf 60658375)) (node (lf 30724709) (lf 8597100506931214) (lf 30724709) (lf 30724709))) (node (node (lf 41754251) (lf 210255) (lf 41754251) (lf 41754251)) (node (lf 20905770115628) (lf 8879264827995166) (lf 20905770115628) (lf 20905770115628)) (node (lf 6020121941324106766) (lf 14522670142502) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6561611630829422636) (lf 16791216646192) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 48053911) (lf 10877022256144) (lf 48053911) (lf 48053911)) (node (lf 8668436843023510) (lf 8951011183467574) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6128138514200037396) (lf 29978818616) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021435093) (lf 8390120394250276) (lf 34021435093) (lf 34021435093))) (node (node (lf 30249665177) (lf 14182435036224) (lf 30249665177) (lf 30249665177)) (node (lf 25954186911) (lf 14183622024268) (lf 25954186911) (lf 25954186911)) (node (lf 114331) (lf 11288263542792) (lf 114331) (lf 114331)) (node (lf 17557083503806) (lf 8387373225773104) (lf 17557083503806) (lf 17557083503806))))) (node (node (node (node (lf 9739) (lf 49729) (lf 16792278825016) (lf 9739)) (node (lf 60119717) (lf 15420862808142) (lf 60119717) (lf 60119717)) (node (lf 8740698681) (lf 15344343197704) (lf 8740698681) (lf 8740698681)) (node (lf 66435789) (lf 12250336224264) (lf 66435789) (lf 66435789))) (node (node (lf 52761221) (lf 201009) (lf 52761221) (lf 52761221)) (node (lf 10559441249522724) (lf 11840180475928) (lf 10559441249522724) (lf 10559441249522724)) (node (lf 28104298121) (lf 29974151206) (lf 28104298121) (lf 28104298121)) (node (lf 118375) (lf 6204151675507732) (lf 118375) (lf 118375))) (node (node (lf 21647138441) (lf 207763) (lf 21647138441) (lf 21647138441)) (node (lf 48064147) (lf 6767929488075820) (lf 48064147) (lf 48064147)) (node (lf 15187877449) (lf 14524550246442) (lf 15187877449) (lf 15187877449)) (node (lf 17074802255) (lf 16244145182788) (lf 17074802255) (lf 17074802255))) (node (node (lf 7612490269927560) (lf 14182424550424) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 16525326907) (lf 7895480549809210) (lf 16525326907) (lf 16525326907)) (node (lf 111303) (lf 32804497468) (lf 111303) (lf 111303)) (node (lf 31248953) (lf 7330466860392490) (lf 31248953) (lf 31248953)))) (node (node (node (lf 99987) (lf 201993) (lf 16383181627452) (lf 99987)) (node (lf 46485157) (lf 7188076613873680) (lf 46485157) (lf 46485157)) (node (lf 25953923232) (lf 14311926571016) (lf 25953923232) (lf 25953923232)) (node (lf 15491736383696) (lf 8175849306094600) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 53288587) (lf 215355) (lf 53288587) (lf 53288587)) (node (lf 50160295) (lf 7261744967225368) (lf 50160295) (lf 50160295)) (node (lf 20748875) (lf 31730778220) (lf 20748875) (lf 20748875)) (node (lf 8671741968485542) (lf 22053681188) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 47001235) (lf 200045) (lf 47001235) (lf 47001235)) (node (lf 64309909) (lf 14041888102444) (lf 64309909) (lf 64309909)) (node (lf 6056785156821782544) (lf 16795916888106) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 15195757105) (lf 8174478674646052) (lf 15195757105) (lf 15195757105))) (node (node (lf 113313) (lf 14044990838828) (lf 113313) (lf 113313)) (node (lf 17205419660442) (lf 14044572457024) (lf 17205419660442) (lf 17205419660442)) (node (lf 45653) (lf 16247781644368) (lf 45653) (lf 45653)) (node (lf 66975467) (lf 7331428933073962) (lf 66975467) (lf 66975467)))) (node (node (node (lf 43330181) (lf 211225) (lf 43330181) (lf 43330181)) (node (lf 48587401) (lf 12801179415568) (lf 48587401) (lf 48587401)) (node (lf 30791801541) (lf 14523469160462) (lf 30791801541) (lf 30791801541)) (node (lf 117411) (lf 15964430716942) (lf 117411) (lf 117411))) (node (node (lf 10607664651) (lf 206149) (lf 10607664651) (lf 10607664651)) (node (lf 13080367549582) (lf 11840985782302) (lf 13080367549582) (lf 13080367549582)) (node (lf 31864494789) (lf 22036641828) (lf 31864494789) (lf 31864494789)) (node (lf 62248619) (lf 16240655521834) (lf 62248619) (lf 62248619))) (node (node (lf 109205) (lf 213369) (lf 109205) (lf 109205)) (node (lf 5588619561984091158) (lf 12806279689270) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108115) (lf 16246162642992) (lf 108115) (lf 108115)) (node (lf 29663793) (lf 16239836559396) (lf 29663793) (lf 29663793))) (node (node (lf 7824008685366414) (lf 14594750326842) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740695583) (lf 17480549982272) (lf 8740695583) (lf 8740695583)) (node (lf 47643) (lf 10188751906824) (lf 47643) (lf 47643)) (node (lf 17419646130396) (lf 13492657616944) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 6977933276680327) (lf 207141) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45438603) (lf 7895337473710096) (lf 45438603) (lf 45438603)) (node (lf 8106588688450694) (lf 15347299144724) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28625477) (lf 14312731080718) (lf 28625477) (lf 28625477))) (node (node (lf 27824823943) (lf 221519) (lf 27824823943) (lf 27824823943)) (node (lf 90797) (lf 7261196016713758) (lf 90797) (lf 90797)) (node (lf 32132931275) (lf 14524549197862) (lf 32132931275) (lf 32132931275)) (node (lf 34019333837) (lf 24738035768) (lf 34019333837) (lf 34019333837))) (node (node (lf 3361483273) (lf 13425300239376) (lf 3361483273) (lf 3361483273)) (node (lf 14970393) (lf 17479207804982) (lf 14970393) (lf 14970393)) (node (lf 32941386437) (lf 15352408875064) (lf 32941386437) (lf 32941386437)) (node (lf 66448085) (lf 12116923801638) (lf 66448085) (lf 66448085))) (node (node (lf 20003) (lf 15418975371328) (lf 20003) (lf 20003)) (node (lf 34276212407) (lf 17482160595020) (lf 34276212407) (lf 34276212407)) (node (lf 128715) (lf 5992768952880136) (lf 128715) (lf 128715)) (node (lf 33356401) (lf 8319478382252080) (lf 33356401) (lf 33356401))))) (node (node (node (node (lf 71301) (lf 199939) (lf 14319173532732) (lf 71301)) (node (lf 20217230544418) (lf 28505333844) (lf 20217230544418) (lf 20217230544418)) (node (lf 17071673) (lf 15346490689544) (lf 17071673) (lf 17071673)) (node (lf 49759) (lf 7331012052807688) (lf 49759) (lf 49759))) (node (node (lf 7047339141565572) (lf 197939) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 45438629) (lf 12527375248408) (lf 45438629) (lf 45438629)) (node (lf 28104297097) (lf 29976772656) (lf 28104297097) (lf 28104297097)) (node (lf 27577895) (lf 12114507882516) (lf 27577895) (lf 27577895))) (node (node (lf 46473865) (lf 217441) (lf 46473865) (lf 46473865)) (node (lf 25146779283) (lf 12804937511980) (lf 25146779283) (lf 25146779283)) (node (lf 15187877393) (lf 14525355555882) (lf 15187877393) (lf 15187877393)) (node (lf 12886153900119118) (lf 16795511613520) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 81563) (lf 12528168758302) (lf 81563) (lf 81563)) (node (lf 8471209515) (lf 15418156695610) (lf 8471209515) (lf 8471209515)) (node (lf 126675) (lf 15352410447934) (lf 126675) (lf 126675)) (node (lf 53849) (lf 8315766725174314) (lf 53849) (lf 53849)))) (node (node (node (lf 9703941) (lf 197903) (lf 16798721298492) (lf 9703941)) (node (lf 48587431) (lf 8876926486720528) (lf 48587431) (lf 48587431)) (node (lf 36419) (lf 15972884860936) (lf 36419) (lf 36419)) (node (lf 15491735330976) (lf 8317823746088968) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 88715) (lf 205117) (lf 88715) (lf 88715)) (node (lf 62750385) (lf 14039203747864) (lf 62750385) (lf 62750385)) (node (lf 61710027) (lf 32807665780) (lf 61710027) (lf 61710027)) (node (lf 12674084653025352) (lf 16239850215460) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 11415071251) (lf 197999) (lf 11415071251) (lf 11415071251)) (node (lf 32795871380) (lf 14591643920428) (lf 32795871380) (lf 32795871380)) (node (lf 30253883081) (lf 14524551819312) (lf 30253883081) (lf 30253883081)) (node (lf 29679185) (lf 6697147352768548) (lf 29679185) (lf 29679185))) (node (node (lf 10069194215795726) (lf 23114843692) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16794286651) (lf 7895481355115584) (lf 16794286651) (lf 16794286651)) (node (lf 45641) (lf 16248993536104) (lf 45641) (lf 45641)) (node (lf 8954181570909370) (lf 8177090820087850) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 3936775) (lf 218393) (lf 3936775) (lf 3936775)) (node (lf 12668049639560) (lf 7190825392963600) (lf 12668049639560) (lf 12668049639560)) (node (lf 8036632260609156) (lf 28357195790) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124651) (lf 8314800894396430) (lf 124651) (lf 124651))) (node (node (lf 9505144613903882) (lf 214345) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 16380783053966) (lf 7260508821941278) (lf 16380783053966) (lf 16380783053966)) (node (lf 58038981) (lf 15350793013284) (lf 58038981) (lf 58038981)) (node (lf 65918635) (lf 12668048011312) (lf 65918635) (lf 65918635))) (node (node (lf 14430743) (lf 199555) (lf 14430743) (lf 14430743)) (node (lf 25683650215) (lf 7261199237939254) (lf 25683650215) (lf 25683650215)) (node (lf 109267) (lf 16795918460976) (lf 109267) (lf 109267)) (node (lf 65923827) (lf 8175853064191012) (lf 65923827) (lf 65923827))) (node (node (lf 59064991) (lf 26221273146) (lf 59064991) (lf 59064991)) (node (lf 17062196791) (lf 14045646198856) (lf 17062196791) (lf 17062196791)) (node (lf 6237280849675981850) (lf 12116138418184) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17076903487) (lf 16378886649904) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 9802355205) (lf 202023) (lf 9802355205) (lf 9802355205)) (node (lf 8245948021818506) (lf 14587885824016) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132551) (lf 28358768660) (lf 14114132551) (lf 14114132551)) (node (lf 26511909) (lf 16786641680398) (lf 26511909) (lf 26511909))) (node (node (lf 74257) (lf 212309) (lf 74257) (lf 74257)) (node (lf 90769) (lf 8879677144858654) (lf 90769) (lf 90769)) (node (lf 32132402831) (lf 14525354507302) (lf 32132402831) (lf 32132402831)) (node (lf 34019330733) (lf 15967656661048) (lf 34019330733) (lf 34019330733))) (node (node (lf 9857679021583380) (lf 13763241608720) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 94903) (lf 7261199774810170) (lf 94903) (lf 94903)) (node (lf 8600134121530516) (lf 28371355708) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 61043) (lf 12666679619622) (lf 61043) (lf 61043))) (node (node (lf 85667) (lf 17343530989632) (lf 85667) (lf 85667)) (node (lf 50165431) (lf 17482429030478) (lf 50165431) (lf 50165431)) (node (lf 25475669) (lf 6204150064894984) (lf 25475669) (lf 25475669)) (node (lf 65121) (lf 8601228238968880) (lf 65121) (lf 65121))))) (node (node (node (node (lf 71303) (lf 204035) (lf 16793084132412) (lf 71303)) (node (lf 93863) (lf 17484863044704) (lf 93863) (lf 93863)) (node (lf 17070641) (lf 14523467587592) (lf 17070641) (lf 17070641)) (node (lf 115423) (lf 13487288907784) (lf 115423) (lf 115423))) (node (node (lf 19682827) (lf 210231) (lf 19682827) (lf 19682827)) (node (lf 31856089765) (lf 12802253157400) (lf 31856089765) (lf 31856089765)) (node (lf 31329718921) (lf 58540092) (lf 31329718921) (lf 31329718921)) (node (lf 62771943) (lf 13488899520532) (lf 62771943) (lf 62771943))) (node (node (lf 54878865) (lf 202083) (lf 54878865) (lf 54878865)) (node (lf 48588437) (lf 7472304129867820) (lf 48588437) (lf 48588437)) (node (lf 15192072781) (lf 14527771484202) (lf 15192072781) (lf 15192072781)) (node (lf 34288291535) (lf 16386952846444) (lf 34288291535) (lf 34288291535))) (node (node (lf 41760403) (lf 14182426123294) (lf 41760403) (lf 41760403)) (node (lf 25684698795) (lf 7191381591232576) (lf 25684698795) (lf 25684698795)) (node (lf 114327) (lf 16383605267518) (lf 114327) (lf 114327)) (node (lf 32831035) (lf 13079533877290) (lf 32831035) (lf 32831035)))) (node (node (node (lf 18106885) (lf 216337) (lf 7331843934292030) (lf 18106885)) (node (lf 61174439) (lf 6767238535206928) (lf 61174439) (lf 61174439)) (node (lf 100933) (lf 16797518587912) (lf 100933) (lf 100933)) (node (lf 54887) (lf 8390116636153864) (lf 54887) (lf 54887))) (node (node (lf 105105) (lf 209815) (lf 105105) (lf 105105)) (node (lf 62740135) (lf 14588959565848) (lf 62740135) (lf 62740135)) (node (lf 14651005509) (lf 15347303339044) (lf 14651005509) (lf 14651005509)) (node (lf 120427) (lf 14315973287974) (lf 120427) (lf 120427))) (node (node (lf 18977855382532) (lf 209263) (lf 18977855382532) (lf 18977855382532)) (node (lf 7664854567) (lf 8952246791880748) (lf 7664854567) (lf 7664854567)) (node (lf 30253882001) (lf 14525357128752) (lf 30253882001) (lf 30253882001)) (node (lf 15195230801) (lf 8315628480913444) (lf 15195230801) (lf 15195230801))) (node (node (lf 5155429569463331854) (lf 13426115510326) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11126791401141292) (lf 7895893671979072) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 56994505) (lf 16386966215788) (lf 56994505) (lf 56994505)) (node (lf 32827965) (lf 8390121199556650) (lf 32827965) (lf 32827965)))) (node (node (node (lf 18632199) (lf 215327) (lf 18632199) (lf 18632199)) (node (lf 15967660887176) (lf 13213496279056) (lf 15967660887176) (lf 15967660887176)) (node (lf 27041351) (lf 14527764144142) (lf 27041351) (lf 27041351)) (node (lf 100003) (lf 8315213211259918) (lf 100003) (lf 100003))) (node (node (lf 38084231) (lf 212301) (lf 38084231) (lf 38084231)) (node (lf 15183667757) (lf 8949358694788126) (lf 15183667757) (lf 15183667757)) (node (lf 106063) (lf 15972892200996) (lf 106063) (lf 106063)) (node (lf 16806894125) (lf 14317315465264) (lf 16806894125) (lf 16806894125))) (node (node (lf 48050839) (lf 219519) (lf 48050839) (lf 48050839)) (node (lf 8668436978558118) (lf 8950049110786102) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 109141) (lf 15350796683314) (lf 109141) (lf 109141)) (node (lf 8813030826419378) (lf 8177090014781476) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 59064985) (lf 13770118172736) (lf 59064985) (lf 59064985)) (node (lf 11197297584796726) (lf 15420035743816) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 128733) (lf 14315161690120) (lf 128733) (lf 128733)) (node (lf 34291441343) (lf 8316592164207664) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 9293625257364484) (lf 197931) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14642600491) (lf 8881874289082384) (lf 14642600491) (lf 14642600491)) (node (lf 11964549641) (lf 14527765717012) (lf 11964549641) (lf 11964549641)) (node (lf 61196965) (lf 11703824700436) (lf 61196965) (lf 61196965))) (node (node (lf 10884489737) (lf 210263) (lf 10884489737) (lf 10884489737)) (node (lf 91699) (lf 8880501778585630) (lf 91699) (lf 91699)) (node (lf 8389164252630158) (lf 15972892725286) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17349179197612) (lf 26348652604) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 21649238665) (lf 21915295760) (lf 21649238665) (lf 21649238665)) (node (lf 99001) (lf 8879680902955066) (lf 99001) (lf 99001)) (node (lf 45591) (lf 31193878588) (lf 45591) (lf 45591)) (node (lf 31247927) (lf 15965226039334) (lf 31247927) (lf 31247927))) (node (node (lf 20072002503684) (lf 14183106911304) (lf 20072002503684) (lf 20072002503684)) (node (lf 66944699) (lf 17483234336852) (lf 66944699) (lf 66944699)) (node (lf 32815693) (lf 7330049980126216) (lf 32815693) (lf 32815693)) (node (lf 64113) (lf 16241715607602) (lf 64113) (lf 64113)))))) (node (node (node (node (node (lf 17925) (lf 32817729) (lf 15967641958456) (lf 17925)) (node (lf 88741) (lf 17344739735628) (lf 88741) (lf 88741)) (node (lf 66944671) (lf 28364553770) (lf 66944671) (lf 66944671)) (node (lf 58043085) (lf 7330462296989704) (lf 58043085) (lf 58043085))) (node (node (lf 40178311) (lf 212269) (lf 40178311) (lf 40178311)) (node (lf 14642600485) (lf 6766277536267288) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877872648) (lf 16795911120916) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64342693) (lf 11289874155540) (lf 64342693) (lf 64342693))) (node (node (lf 42279567) (lf 212315) (lf 42279567) (lf 42279567)) (node (lf 10774259677545490) (lf 17338547101726) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15187877453) (lf 14523476500522) (lf 15187877453) (lf 15187877453)) (node (lf 122479) (lf 32791128124) (lf 122479) (lf 122479))) (node (node (lf 7612490269928596) (lf 13425302336536) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8471737907) (lf 8880230658773050) (lf 8471737907) (lf 8471737907)) (node (lf 6165082517612825622) (lf 31733897276) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64868023) (lf 6486041923969066) (lf 64868023) (lf 64868023)))) (node (node (node (lf 83595) (lf 222127) (lf 16793889441852) (lf 83595)) (node (lf 48057991) (lf 17488621141116) (lf 48057991) (lf 48057991)) (node (lf 25952608929) (lf 14525346642952) (lf 25952608929) (lf 25952608929)) (node (lf 12391577405141072) (lf 16785836374024) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 104075) (lf 201017) (lf 104075) (lf 104075)) (node (lf 50160299) (lf 13214570020888) (lf 50160299) (lf 50160299)) (node (lf 8177645701663880) (lf 29985161296) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770887) (lf 16787446986772) (lf 62770887) (lf 62770887))) (node (node (lf 13380115) (lf 207209) (lf 13380115) (lf 13380115)) (node (lf 48581269) (lf 13767010193452) (lf 48581269) (lf 48581269)) (node (lf 15187874321) (lf 16247771682858) (lf 15187874321) (lf 15187874321)) (node (lf 15195757161) (lf 11704338502692) (lf 15195757161) (lf 15195757161))) (node (node (lf 82587) (lf 17480961031198) (lf 82587) (lf 82587)) (node (lf 13081846043802) (lf 8880231464079424) (lf 13081846043802) (lf 13081846043802)) (node (lf 111193) (lf 16797534316612) (lf 111193) (lf 111193)) (node (lf 66451179) (lf 16378081343530) (lf 66451179) (lf 66451179)))) (node (node (node (lf 76421) (lf 205077) (lf 8389851421921360) (lf 76421)) (node (lf 48581257) (lf 12526301506576) (lf 48581257) (lf 48581257)) (node (lf 28642218693) (lf 15346760698894) (lf 28642218693) (lf 28642218693)) (node (lf 120549) (lf 12665895809038) (lf 120549) (lf 120549))) (node (node (lf 14041896522884) (lf 200005) (lf 14041896522884) (lf 14041896522884)) (node (lf 62750375) (lf 17337741795352) (lf 62750375) (lf 62750375)) (node (lf 54893259) (lf 15349182394404) (lf 54893259) (lf 54893259)) (node (lf 62773995) (lf 13491876431914) (lf 62773995) (lf 62773995))) (node (node (lf 78485) (lf 207221) (lf 78485) (lf 78485)) (node (lf 15988452903) (lf 7260786921075766) (lf 15988452903) (lf 15988452903)) (node (lf 15421268400272) (lf 15352406777904) (lf 15421268400272) (lf 15421268400272)) (node (lf 29676113) (lf 13491047004196) (lf 29676113) (lf 29676113))) (node (node (lf 7824008820896918) (lf 13426116558906) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740697655) (lf 8881880731533376) (lf 8740697655) (lf 8740697655)) (node (lf 15422343712920) (lf 5991119685426184) (lf 15422343712920) (lf 15422343712920)) (node (lf 34022746348) (lf 7331017421516848) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 39657095) (lf 199973) (lf 39657095) (lf 39657095)) (node (lf 10492233063875594) (lf 7895062595801104) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 52792967) (lf 29972572180) (lf 52792967) (lf 52792967)) (node (lf 27576901) (lf 12663458394126) (lf 27576901) (lf 27576901))) (node (node (lf 27824823947) (lf 213327) (lf 27824823947) (lf 27824823947)) (node (lf 20905766180880) (lf 8949633572697118) (lf 20905766180880) (lf 20905766180880)) (node (lf 6020685853485732878) (lf 15347303863334) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6561189211801688108) (lf 23932729394) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 48049799) (lf 12526289710096) (lf 48049799) (lf 48049799)) (node (lf 94777) (lf 15417619824694) (lf 94777) (lf 94777)) (node (lf 6128983214411523092) (lf 15349992946744) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448115) (lf 8601226628356132) (lf 66448115) (lf 66448115))) (node (node (lf 30249665169) (lf 14594320924707) (lf 30249665169) (lf 30249665169)) (node (lf 34276212411) (lf 15420572614732) (lf 34276212411) (lf 34276212411)) (node (lf 108235) (lf 6696318960945160) (lf 108235) (lf 108235)) (node (lf 17556546632894) (lf 8177091625394224) (lf 17556546632894) (lf 17556546632894))))) (node (node (node (node (lf 34323) (lf 29672001) (lf 7331430812122168) (lf 34323)) (node (lf 85543) (lf 27700027470) (lf 85543) (lf 85543)) (node (lf 8740698673) (lf 28361953288) (lf 8740698673) (lf 8740698673)) (node (lf 113357) (lf 7330599735944200) (lf 113357) (lf 113357))) (node (node (lf 40182409) (lf 203057) (lf 40182409) (lf 40182409)) (node (lf 10562741395806762) (lf 8948670694709272) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 31325523593) (lf 28364587050) (lf 31325523593) (lf 31325523593)) (node (lf 29151847) (lf 11702191019028) (lf 29151847) (lf 29151847))) (node (node (lf 28089589385) (lf 211297) (lf 28089589385) (lf 28089589385)) (node (lf 63794867) (lf 12530059602988) (lf 63794867) (lf 63794867)) (node (lf 10892382737) (lf 15349183967274) (lf 10892382737) (lf 10892382737)) (node (lf 6597710796861000782) (lf 15970877886544) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 79387) (lf 15419375140888) (lf 79387) (lf 79387)) (node (lf 8202774059) (lf 14181206105146) (lf 8202774059) (lf 8202774059)) (node (lf 126681) (lf 32807643196) (lf 126681) (lf 126681)) (node (lf 60009) (lf 8174891796815914) (lf 60009) (lf 60009)))) (node (node (node (lf 6836920372497540) (lf 206089) (lf 16795500060732) (lf 6836920372497540)) (node (lf 48582309) (lf 7258445358575632) (lf 48582309) (lf 48582309)) (node (lf 25953919136) (lf 14527762571272) (lf 25953919136) (lf 25953919136)) (node (lf 7931769028452512) (lf 7331836686534664) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 44906123) (lf 198973) (lf 44906123) (lf 44906123)) (node (lf 46485135) (lf 7472851201331224) (lf 46485135) (lf 46485135)) (node (lf 28089931) (lf 31733923948) (lf 28089931) (lf 28089931)) (node (lf 119401) (lf 13491071125540) (lf 119401) (lf 119401))) (node (node (lf 47003283) (lf 203117) (lf 47003283) (lf 47003283)) (node (lf 24742807700) (lf 8950872402335788) (lf 24742807700) (lf 24742807700)) (node (lf 6056785156821258256) (lf 16797527500842) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 29679209) (lf 8315216164049956) (lf 29679209) (lf 29679209))) (node (node (lf 113301) (lf 15416291016748) (lf 113301) (lf 113301)) (node (lf 17205014647962) (lf 8880506341988416) (lf 17205014647962) (lf 17205014647962)) (node (lf 23374361) (lf 16383609986128) (lf 23374361) (lf 23374361)) (node (lf 66975419) (lf 8175853869497386) (lf 66975419) (lf 66975419)))) (node (node (node (lf 51718789) (lf 213273) (lf 51718789) (lf 51718789)) (node (lf 61174449) (lf 8879262948946960) (lf 61174449) (lf 61174449)) (node (lf 8036632798268098) (lf 15348102881294) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120551) (lf 16789064443918) (lf 120551) (lf 120551))) (node (node (lf 4165213703) (lf 209221) (lf 4165213703) (lf 4165213703)) (node (lf 16380783056038) (lf 8948671500015646) (lf 16380783056038) (lf 16380783056038)) (node (lf 54893253) (lf 29973575716) (lf 54893253) (lf 54893253)) (node (lf 65920747) (lf 16378094476330) (lf 65920747) (lf 65920747))) (node (node (lf 77335) (lf 214393) (lf 77335) (lf 77335)) (node (lf 5588619149531696150) (lf 8879268049220662) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 43603) (lf 16247773255728) (lf 43603) (lf 43603)) (node (lf 30729779) (lf 16377276037156) (lf 30729779) (lf 30729779))) (node (node (lf 42286745) (lf 15418170064954) (lf 42286745) (lf 42286745)) (node (lf 17062723127) (lf 8954173621598272) (lf 17062723127) (lf 17062723127)) (node (lf 42571) (lf 7328538151626760) (lf 42571) (lf 42571)) (node (lf 34021169372) (lf 14317294483504) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 70153) (lf 208165) (lf 70153) (lf 70153)) (node (lf 61692587) (lf 14038130006032) (lf 61692587) (lf 61692587)) (node (lf 102985) (lf 14523470733332) (lf 102985) (lf 102985)) (node (lf 28625445) (lf 15962004813838) (lf 28625445) (lf 28625445))) (node (node (lf 54337159) (lf 203089) (lf 54337159) (lf 54337159)) (node (lf 50684589) (lf 7472302250819614) (lf 50684589) (lf 50684589)) (node (lf 28105873039) (lf 15349182918694) (lf 28105873039) (lf 28105873039)) (node (lf 34019333805) (lf 13081438616632) (lf 34019333805) (lf 34019333805))) (node (node (lf 7656974857) (lf 13216054804496) (lf 7656974857) (lf 7656974857)) (node (lf 17068569) (lf 8954172279420982) (lf 17068569) (lf 17068569)) (node (lf 32939281045) (lf 15971286831160) (lf 32939281045) (lf 32939281045)) (node (lf 64342741) (lf 7330466323521574) (lf 64342741) (lf 64342741))) (node (node (lf 22051) (lf 15419385626688) (lf 22051) (lf 22051)) (node (lf 50691743) (lf 15420841050190) (lf 50691743) (lf 50691743)) (node (lf 104091) (lf 11425702497288) (lf 104091) (lf 104091)) (node (lf 33356385) (lf 8389847126954032) (lf 33356385) (lf 33356385))))) (node (node (node (node (lf 75397) (lf 201607) (lf 15968447265852) (lf 75397)) (node (lf 20217226609670) (lf 30107557984) (lf 20217226609670) (lf 20217226609670)) (node (lf 17071665) (lf 15346759126024) (lf 17071665) (lf 17071665)) (node (lf 48719) (lf 8175436989231112) (lf 48719) (lf 48719))) (node (node (lf 71179) (lf 199987) (lf 71179) (lf 71179)) (node (lf 31855040165) (lf 8878989144779800) (lf 31855040165) (lf 31855040165)) (node (lf 31325522569) (lf 29977296946) (lf 31325522569) (lf 31325522569)) (node (lf 29150791) (lf 8174888844025876) (lf 29150791) (lf 29150791))) (node (node (lf 54862473) (lf 220075) (lf 54862473) (lf 54862473)) (node (lf 32664022707) (lf 7050091661656108) (lf 32664022707) (lf 32664022707)) (node (lf 13040392777) (lf 15349989276714) (lf 13040392777) (lf 13040392777)) (node (lf 12886153900117070) (lf 16248977021032) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 79507) (lf 13425303909406) (lf 79507) (lf 79507)) (node (lf 16525325867) (lf 8952248670928954) (lf 16525325867) (lf 16525325867)) (node (lf 108183) (lf 15971288404030) (lf 108183) (lf 108183)) (node (lf 53817) (lf 12667216490538) (lf 53817) (lf 53817)))) (node (node (node (lf 18092549) (lf 206095) (lf 16386939738172) (lf 18092549)) (node (lf 46485129) (lf 8947295231422480) (lf 46485129) (lf 46485129)) (node (lf 101059) (lf 16246152157192) (lf 101059) (lf 101059)) (node (lf 52837) (lf 8388192490790920) (lf 52837) (lf 52837))) (node (node (lf 105099) (lf 201023) (lf 105099) (lf 105099)) (node (lf 62743183) (lf 8880500973279256) (lf 62743183) (lf 62743183)) (node (lf 54367883) (lf 14522132745252) (lf 54367883) (lf 54367883)) (node (lf 61198025) (lf 11704633152550) (lf 61198025) (lf 61198025))) (node (node (lf 11415071237) (lf 201071) (lf 11415071237) (lf 11415071237)) (node (lf 32797444244) (lf 8951422158153772) (lf 32797444244) (lf 32797444244)) (node (lf 28105872017) (lf 15349185540144) (lf 28105872017) (lf 28105872017)) (node (lf 29679153) (lf 6908253586874404) (lf 29679153) (lf 29679153))) (node (node (lf 10069198377858070) (lf 26217603116) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16793237037) (lf 14182011411520) (lf 16793237037) (lf 16793237037)) (node (lf 23368217) (lf 16386429344872) (lf 23368217) (lf 23368217)) (node (lf 129661) (lf 8317828309491754) (lf 129661) (lf 129661)))) (node (node (node (lf 10228231) (lf 220441) (lf 10228231) (lf 10228231)) (node (lf 15967660887204) (lf 7261194137665552) (lf 15967660887204) (lf 15967660887204)) (node (lf 8036632797480068) (lf 29967808526) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120515) (lf 11426507803662) (lf 120515) (lf 120515))) (node (node (lf 9505144613903878) (lf 216393) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 16380781481102) (lf 7893827524258846) (lf 16380781481102) (lf 16380781481102)) (node (lf 62233285) (lf 14527769911332) (lf 62233285) (lf 62233285)) (node (lf 61707947) (lf 23664293936) (lf 61707947) (lf 61707947))) (node (node (lf 14433815) (lf 201607) (lf 14433815) (lf 14433815)) (node (lf 25683650199) (lf 7894517940256822) (lf 25683650199) (lf 25683650199)) (node (lf 108227) (lf 16797529073712) (lf 108227) (lf 108227)) (node (lf 64349875) (lf 8316590553594916) (lf 64349875) (lf 64349875))) (node (node (lf 30249665183) (lf 17343529416762) (lf 30249665183) (lf 30249665183)) (node (lf 17062196767) (lf 7895482428857416) (lf 17062196767) (lf 17062196767)) (node (lf 114397) (lf 12665894236168) (lf 114397) (lf 114397)) (node (lf 6885977045520137278) (lf 16791205083184) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 9804456457) (lf 204071) (lf 9804456457) (lf 9804456457)) (node (lf 88621) (lf 8881049655355408) (lf 88621) (lf 88621)) (node (lf 14112034313) (lf 29969381396) (lf 14112034313) (lf 14112034313)) (node (lf 62247653) (lf 8319473818849294) (lf 62247653) (lf 62247653))) (node (node (lf 6581132809) (lf 214357) (lf 6581132809) (lf 6581132809)) (node (lf 50684561) (lf 8950045889560606) (lf 50684561) (lf 50684561)) (node (lf 8389164252632262) (lf 15349988228134) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31869737645) (lf 16242534570040) (lf 31869737645) (lf 31869737645))) (node (node (lf 5047131659050690568) (lf 13770105589776) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 48590489) (lf 7472306008916026) (lf 48590489) (lf 48590489)) (node (lf 8600133718083732) (lf 29981968444) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65143) (lf 13078997006374) (lf 65143) (lf 65143))) (node (node (lf 87715) (lf 17480559688768) (lf 87715) (lf 87715)) (node (lf 25684700831) (lf 15421646356564) (lf 25684700831) (lf 25684700831)) (node (lf 25475661) (lf 6485625043702792) (lf 25475661) (lf 25475661)) (node (lf 65089) (lf 8601365677923376) (lf 65089) (lf 65089))))) (node (node (node (node (lf 75399) (lf 205711) (lf 14319978842172) (lf 75399)) (node (lf 85639) (lf 33865660528) (lf 85639) (lf 85639)) (node (lf 17068593) (lf 15348101308424) (lf 17068593) (lf 17068593)) (node (lf 114383) (lf 14311925774344) (lf 114383) (lf 114383))) (node (node (lf 9364133860875275) (lf 213303) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 62218925) (lf 8879264022688792) (lf 62218925) (lf 62218925)) (node (lf 8177645701663940) (lf 29980442686) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64869095) (lf 14313536387092) (lf 64869095) (lf 64869095))) (node (node (lf 28097987217) (lf 209251) (lf 28097987217) (lf 28097987217)) (node (lf 64320179) (lf 7894516598079532) (lf 64320179) (lf 64320179)) (node (lf 13040392721) (lf 15352405205034) (lf 13040392721) (lf 13040392721)) (node (lf 66969319) (lf 16799269709932) (lf 66969319) (lf 66969319))) (node (node (lf 41760395) (lf 15419376713758) (lf 41760395) (lf 41760395)) (node (lf 25684694683) (lf 7261750335934528) (lf 25684694683) (lf 25684694683)) (node (lf 126663) (lf 16385215880254) (lf 126663) (lf 126663)) (node (lf 33355323) (lf 13491852310570) (lf 33355323) (lf 33355323)))) (node (node (node (lf 70277) (lf 220433) (lf 8176268870715454) (lf 70277)) (node (lf 61165193) (lf 11839106734096) (lf 61165193) (lf 61165193)) (node (lf 11428729413) (lf 14519711049742) (lf 11428729413) (lf 11428729413)) (node (lf 58983) (lf 6202639041701902) (lf 58983) (lf 58983))) (node (node (lf 53828241) (lf 211265) (lf 53828241) (lf 53828241)) (node (lf 50157199) (lf 8881050729097240) (lf 50157199) (lf 50157199)) (node (lf 5984586550283113540) (lf 14523474927652) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29153899) (lf 12117486886954) (lf 29153899) (lf 29153899))) (node (node (lf 18977856170500) (lf 218023) (lf 18977856170500) (lf 18977856170500)) (node (lf 8470687271) (lf 17340426149932) (lf 8470687271) (lf 8470687271)) (node (lf 30253879953) (lf 15349990849584) (lf 30253879953) (lf 30253879953)) (node (lf 15195230769) (lf 8597103459721252) (lf 15195230769) (lf 15195230769))) (node (node (lf 25677872783) (lf 14182432414774) (lf 25677872783) (lf 25677872783)) (node (lf 21732014455354) (lf 14594328275008) (lf 21732014455354) (lf 21732014455354)) (node (lf 56994457) (lf 16386969361516) (lf 56994457) (lf 56994457)) (node (lf 32823869) (lf 8601227433662506) (lf 32823869) (lf 32823869)))) (node (node (node (lf 37556871) (lf 217375) (lf 37556871) (lf 37556871)) (node (lf 15967660886152) (lf 8879675265810448) (lf 15967660886152) (lf 15967660886152)) (node (lf 20745735) (lf 15352397864974) (lf 20745735) (lf 20745735)) (node (lf 8530729332999330) (lf 12113702576142) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27821153927) (lf 215373) (lf 27821153927) (lf 27821153927)) (node (lf 15179471377) (lf 6768202486936606) (lf 15179471377) (lf 15179471377)) (node (lf 14919441935) (lf 16246159497252) (lf 14919441935) (lf 14919441935)) (node (lf 15195216429) (lf 15966582919216) (lf 15195216429) (lf 15195216429))) (node (node (lf 41758355) (lf 221567) (lf 41758355) (lf 41758355)) (node (lf 8668436978558102) (lf 13768352370742) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 15727897109) (lf 16246163167282) (lf 15727897109) (lf 15727897109)) (node (lf 125557) (lf 8317827504185380) (lf 125557) (lf 125557))) (node (node (lf 50676369) (lf 14044585826368) (lf 50676369) (lf 50676369)) (node (lf 11197297584796702) (lf 17344184246344) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 113307) (lf 16239307053064) (lf 113307) (lf 113307)) (node (lf 34290392767) (lf 7331842055243824) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 9293625259201030) (lf 199979) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 8199099941) (lf 8952243033784336) (lf 8199099941) (lf 8199099941)) (node (lf 14112033289) (lf 15352399437844) (lf 14112033289) (lf 14112033289)) (node (lf 64346853) (lf 12116141563924) (lf 64346853) (lf 64346853))) (node (node (lf 18702439554056) (lf 213335) (lf 18702439554056) (lf 18702439554056)) (node (lf 15450531347) (lf 8880639217540126) (lf 15450531347) (lf 15450531347)) (node (lf 8389164117101710) (lf 16246160021542) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16317982808236) (lf 27959271484) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 24870464137) (lf 19356747280) (lf 24870464137) (lf 24870464137)) (node (lf 50688665) (lf 8950049647657018) (lf 50688665) (lf 50688665)) (node (lf 42567) (lf 31197024316) (lf 42567) (lf 42567)) (node (lf 66973427) (lf 16240104994854) (lf 66973427) (lf 66973427))) (node (node (lf 20079520533026) (lf 15420057501768) (lf 20079520533026) (lf 20079520533026)) (node (lf 34275686047) (lf 17347405471840) (lf 34275686047) (lf 34275686047)) (node (lf 59095765) (lf 8174474916549640) (lf 59095765) (lf 59095765)) (node (lf 64097) (lf 8316592432643122) (lf 64097) (lf 64097)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df9be26fe83de0038c7a31f8d2a1339c6643f9102124902e40d9c2a439913219ea17e109619b3619c6d408cf8271a47b740880211dfd17270387b670a877e865c83270f477f1df9c56884814a0f6877e71587b670a800e45c9c0e160857e6e58f9e4389026445915e172a19682a477f1ed9c2a8669026438877e8859be11dfc77e103800e87f8466719917287e9c0d87fc43a587477f1199c661e2840e1ed9c2a00391727038676707864670f9c721df9c6a39f885659061fb15e8e6671b61a370f9c723de8779866c14a45791160039172703a1968668da682a85c9866d15e103800e0f984ea1c2877670f6197105840e0f98d9a13a8dfa3db800e1c2877a70f536b0d1875545bc3da19e86053e7e21602c9c56866842d1edcf9e36987b53e7c45e6f883da1249c6600391727039c6e399840e194863670f9c727078cca3a787b63669c6a3e0936a3e747b71ed840e1c283e605284e940ad02a00847b71ed90ad44acd0637e47b71ed903940fc37e6ee503b1179be20f686521939c726e78e9e093860d1edc45e6f884927198d2a44b902e43986011e0cf821e046030f6842a10b868602c9c5615f9b95003d172703a1fa13b917270383e66179c3e13d85126fe9c6a0528d9a13a870a22b9c5e00388668659c7219686521919b9e70a9c1e20c83e2093a1a26f8846615c857615e9c667159b9671b8676399860244a912e44d902640b903e445916e40e85d21ed81960678021868c3e219e860244b902e439a21610a9c56866cd321609c6d865c4ee70f9172703851271a84f66fe8d9a0f9814a13a870a61788ae717800e1df9c2a117849218d864e6f889467079b9e0f6a1a2866477f0528d9a0f984ea1c2877e40990e244aa1fe707873a715a2168659be1885c3da19f842a1098d3202c9c6e1619b95865c46686561ff0f88e9e88586051dfd17270388320528d9a0f984ea1c2915e3de877d003c002002800e01d9b9e19686421939c727079c2a3a7860e44b902e4398f2671984666f8867a10948af024886e26b88ae381829a3b6a1fd885c67619e9c56884c5726f8620f86f85d1882caba2b09c5e881c86e880c9ae22b488b2198ce22b0888987fc86e22b8e068698c122de8ae9866ce9e093a19a18361fb3419c6a1449c3d87dd2aa44a528f20787121dd50af18d9c1d413d04e42b50473b1827a411928d3e7cd7e3478dca32192564aa92313e3cf8e2ee8f9d87cdc3e71ca1ef3de878587ac0d62d261e721b88ad878c58e71552674ab9119412d04a49961df4aa90e1876d03643a523f321904a48f61d736084c9874cdf6873cd92872cd962f961c73a185c9870c5ca86fd0e24aa9115115ccbe017845632f805e3c3a1bb0b386c586dc83a17261b3439a1af4ab90fd86ac71270f51731169171866d12a409908209e517345c9c3d860c24e180517386a9c568669c7245c870e1919c1d45cdbe286a9c568609bfa1209c2a206867e0f685561549c6e6e58d3202c843643a903645c8fa61ee61831209c2a86a9c566f8867e8669c720f6a1826e7871212286467199c1e34a824e180912e40b90e610a61ab70fa19a71c9be20f6a1826e7848270a854e6fe848a1919c667078d2a093867a1c7860244b902e439a15e1599b95869c86e0288d1222961a32ae8ac2717a19f21b80a234488a9866c48270a848a865cf2671950930f68429411d04642461934aa90f9863d0e6862d2ae44b618708c9bb9860c3566ee617f005860985ecb221b161772dea1733058ae9464d292464616f497a16b4a490d1859cdae05884e9858d03648e8c85382cbfe2dd8c5d380ce023238e09857c3de02c842d856d072855d2b642c614f33d8d75852cb0e42e92a2480601f3fe974d532d4ca853a14a28c8a0653954cb807a14a5348a0e532601f80797aa28497b1807ca4228a97a1208e1568078822802615720a883680a61533fe8fd64009799853ca4e28d8a1e5f2614b53594de28694c5851c0ae34a842d850c4ba12a8cfa35d613f0588be584eceae33c8ee146bd27e46b613730e8b8229f8c5d84cc0460098d0a22a612f30e8a6625889f184ac32a0e260e730fa0e5849da866a08b49848e10e392611f1d7a11b3d98f6232f49530cf805d251c9522c68945845c86e2b78d0a22b611321b899e344829a22b610f3688d9e2f9610b2e28311841c32e0cc805d840d2b247a4983256898183fc96e27f60fb3108b4a3ed8be583dcb8230e8a6a8388bb631660f330f88c62588a6227c60ef3d4a0eb1358759839c8c627e60e32318c3a29a89f1837cf5e3f260db30e8a763008c59835cf523e652bb0bc875342c92b6426431b430922e4ae43070c68b220c1474f1d48be21d360d33608dc9833c2be0ce8399832ccf235d60c73278c8a830c17a05d8dfd82fcdda3798cbd82ecdde37a8cbd82dc3420e360b33988e568184b931c083112bcca9e2bc8b922b360af0ca838d82adc6e71a8e5a70360a7051814e2f960a30f78712132609f0f58401826ccda33a9ec9) (ReplayFast.packedGroup 6 0x6f483d6159a249617d0ae0039bd21c2873a6fe9c3e13fa0a288c513f33f8f9142be24e42b800e6f4985e619833670f851613f9c6a6fe874a618a18644f80b670a800e6f483d6052818e01880967178cea882a1e387890e1894c54a8689bf9890d03e88c50af893870a0039bd20f5a2426fe90ae6f8a25245750af8909bfa893870a0039bd20f584727198cd215890ae71b62573649861894d2aa432a231893c5e60fc9c3e45c80b670a9c56206913e58887126fea24388c90ca4aa90e2890517300391726f4624b88b9b95891c82a1b8624302da20a70a621b361a21988fdc6e6e5a23b361a22d44fd13e6f8855e6e585226fe813244f9be270f855a88e62330039bd20f5a23188ec4ee0039bd20f59c561c484c6440929243483fe337853e71a513f1489bfa13b80b670a800e6f4913e1599b9688dc0b20f5a23610b8c6e31e83fe845a22d88dc3d643890e64aa92ae43290fe0ff8c7288b513f0039bd213b83d6715867e70f913e4aa90ca88cc3fe18e83fa3379c721c89c6945ad27645a622f04c84cd886cd32886622b423927643562272ff8ae9888c3d610a620b152854e6f8a216715620333fa1fb3088f91878d2aa432840586acc123e4513f43890fa44f61a30039bd213f83d640884c671b813215b9b95865cc7a10d611786490c9466d21a46660d387790c9828d0ca4aa90fa0039bd20f5856a6e7e19a132586326589b22f9585b232894d4a2c9922f9517313f85166fe9c6a0528d9a45c524b02c843544fc71213284c631e801210d40b718f9c7202d849e44f517314884e9459ce4e45c513f3c79c653b1c8ce0174abf2198ac222140b770380b62af9c0e02d800e6f4857a15c9c6e7159c3e1428e6e3b150af36190ae132503b04c903942bd1024a490d20ff4d8b04c8d892afdbfa70f800e6f484f22af90ca4aa90fa36281326e585921629c6e7159023361a0a13b1cabe20790ce49985c9362c00e6f4850a0f584ce40e8d861c4a1e271b40b770380b64aa90ca70f8abf0039bd2142863a18f9c711c8ccfe0039bd2018807a01c9c5e6e7886e2b7a20118ec3d633983fd02ddbe270386ce17e83f20039bd20f590e243e863a18f9b9e70f9c7201c850a0fe90d24a4925e42b90226fe915e1c987121c891663de800e6f483d601c83fa43592764a28ce6618985a49284ce31e8c82362842a10b8ec602d8ef22af869a2ea913e4ac920d492c00e6f48ce60f5801210b8c7e34a8ec67198ac233b9c5e025a209459c00e6f48ce6703850a71a8f823a1a0d1408c00e6f483d67039c3e14280720fe90d24a4925e33991663698d9a4089249459dc3e0039bd20f59c0e14280720fe90d24a491664978ce605284ea14c9c6a3e0924a1609c562078785492dc6a71ba0aa45ccd7e37250af0039bd20f59c0e1429b9e01c83fa43492924599be21c2915e42b9bf9457d0fa43884ca1318c7a004842d42bc70a1ce9c56207877540fd0d24a491661dd503b0f584f213150370f58cd2102502f027a115003c00e1199c661178f2e70a50274a492490d2cd8e37e43470d28346017400f42b8636003477f3a485c9003dbe242b84927198d2a1df9bfa0f79c1e40e90fe40b90e610aa15e1a19b96715800e361859671b400f7079be21df9bfa0f7917242b84927198d2a40e90fe40b90e610a8686715a15e6e5842e029926e43e902644590360039c0e1659c6e39985ce38981ea26e903e079503b6f890ae1249c6634a877e6fe800e40e83de13284c63208012006842e863860d42bc77e6f89bfa0f7800e70a90ae4579c1e19e842a439902e43f912e70f871e45b8c82132515f1df9bfa0f79be245c90ae70aa196715867e10a90e2409915e7038826003864686aa1a1865d17270a9c0e86590ae1df9be26fe800e70f864671ca1fa71a8d823e0a21a409915e1e161fb61983e645c84ba33ea1fa34e8d8e1038dfa888a1ee37f62232f68f4a3ee8cbe392887216589f187edc6e45c9c0e1df9c2a87e800e6fe9be242b8d868869026887d11687c621b0f790e243e842e87fc01213361fb45c883e70361f339b85c985fc83217250af6f88d3271b8c7a1df9bfa0f7800e42b84ca133a1aa04ca1fe71550af70a90ae6f8877e6fe83de43f902e4398426004a17e70786463c89c7142bc77e70a8c7a6f88d3271b867e7159bfa0f7800e42b902643e84ce04ca1fd87bcc1a3e450af70a9be219e9c1e70f864671c915e87b503787c903642b61ef45c9c0e20c800e87b61f345ca1fa43e90264579c0e70a90367079c3e20c8646003a1f187ee1fa04b877e6f89bfa0f7800e13184ce86a8c7a3619c56857a21371ba1ff1659b9587ed03670791720039c0e438902645786361919c2a70f883287c503704b877e6fe83de0039036439902e43f84c640ec71e70f503704ba17e1df91726f89bfa0f7800e703842a857867219e86866e59c2a71581ca12485967199c6e3998d8613390fa43f9102409902e40d911649b91321728e222058fa2204870a40e617f)) (q (ReplayFast.packedGroup 6 0x8a3cc3a8a362973108f463c287da3f161772aaa1758a4c07e063513b4ad91398a3cb86318628b38ca2758a1cc220cda2168a0c6560d8627f0cda26589ec8b647ed2b647e8b0d89dcefe3c18cbd89ccf923e58d8e33f8dfd89bc5fa1a661732aaa17189ac28e899cc220d851d749f91d5898cf463f1625f03b82f186aceda86a625b1bf8305894c6fe218623f1f98c463d7a23e3f160b731187fe82d47ef84687ed1f5c32a1f5624f2ac8be51fbc7ea1d5875a18b87ed892cf4a3e462432c182e588ccc4688c623f2cd8b4688cc7ca82d62272aaa225431d18643162232f88f91450d2a245050a34a890a1886cc22885cf523e4621331087e60e38be23f15b9731087e682b50b36e590b1882cf5a3d58cbd87fcab23d58eb9878cc423d787fe3f461d72aa8ae92b8c88e2b861a333b8df9777ddde20c9db1866caaa2b861970f08c61861cd8e10d60ab1d482e9828c2a248e5c733d19c6f3018f91719ce3238f8cbd717c0ee2425c1f3088f956f8c6161d55b974ad921d1f5cc461f582ca0e3522f0ee8c0a0d8512f2d78a9e44b518348b91811fcc63e1d547ef1398cbd10ac7ee0b2a0b50a2c7f210a42830a2828201751ef30e91ed492c8c6253523b30d87920c8836d47bcc0a31851eb244917f47a915f4ac91a544dd2a247b512f2b382ea427d1ea4ac909d43fcd3a3f050fb068820543acc0631850e342c92b645f4e0b30e8e09100c07a10050d32de8c162b950af303888e2b950ab1b78b720bc503f25ba0e13e7c0f6362d0e24aa905110acf5e3c28fc5102c00e6f4840a703915e88c842a715840a7039c3e20780b640f4c8348b90a91dfc82e1df460331b8c72388443733b8dfd02dc42a71580b64349c1d102c42a71580b670790d202d9c1e1029c723a7800e6f48ce60f584366fe86026f885621578f9e71b9b9604c84d2440929244c923a183801e42b8c85180c4366fe80b6707840a71c8e9e0039bd210a9c560f58686181913649d90ee4418c826e5856e71b8d8634c8601320c13202ca196134443702d9c1e1029c723a7800e6f4842a71583d6154854a1559b966f89c6e1a180b234c86068638435102c00e6f48c821028cc233a8cde7179c6a362852636689ae37f4d8b320840a10a9c5602d9c1e0039bd26fe872a43e9b961579be243a8686440929236250eb10a9c5602d9c1e1ca90e9362cc760f58d8943ec42a43e800e6f48c821028cd2719819211c85ad43ecc821028c6e10a9c5602d9c1e0039bd20f58556158856e6fe9be26e5872a1a180b204c843686c84d1320c42a71580b6707800e6f483d631e8f9e6f886863209c6e155856e6fe9b961ca80b210d90e64ab90fe43ae1a270f4c8302d9c1e10a9c5632090d31c39c3d320c00e6f483d63e79be231e80b6707842a71586863619bfa1549b9602c843643992ae44b8c821814f9f15285628669bf9102c42a71580b6707840a3e786866f8856271b90af34784727194f9f10a9c5602d9c1e0039bd20f58f9e71b8556158856e6fe9be26e5872a02c813213491024a490ea1094f9f31f842a71580b6707800e6f483d634c9be2152855e6fe9b961ca813213491024a48d8b44c8605102c40a71a8f9e3629c6d3e7c42a71580b6707800e6f483d6155856215b9bfa6f89b9642b868602c91028768435362c40a71a842a71580b6707800e6f483d63e792ae43f90ae6fe85521529b966f880b21a1843643a929249c8d8942bc3d61ca85028754f9f1029c6a10a9c5649b8d8b3e98e52388472343a8fa64a49272388440b1c8842a71580b6707800e6f483d670f840a13f9bfa154854a6e59be202c86868788435102c0b6707800e6f4842a715870e0f5840a43292aa43890fa132a2526fe9be215486864929b95180c43600484d110ac00e6f483d610a9be21568572163858a7039bfa71b9b9613ca23a4409292434a23110adc3e10a9bfa0039bd213f842a8289bf910ac0b6707800e6f4854e1609c0e71b8d3218090e24aa90ca457a23102dc00e6f483d602d9c2a42ba23243292aa4388d8a6f8842a715a0aa6fe857e3e79b9582ac42a7158d8a6f890ae828e23243292aa0039bd2886a236884442b3629be242ba23243292aa43e90e202d9c2a0039bd20f5867e885842a1099bfa31ea1fd6e7c08e0174d8b3629c5642ba23243292aa43e800e6f483d615c858e162a23e6fe50af42b9c0e0039bd2457c50a70f4d8b02d9c2a42b9c0e209915e0039bd20fc83d63629bfa15e985e71aa0aa337850e17292660ff585f366814a14c84e9362c0b670a90ae70388260039bd213ca23243290ce4aa92ae43e911a172985e1649b963629c3d617dc0e39b9c6d499d266433515f02d9c2a0039bd242b9c0e1c2915e715882670f850a890517319f8d32888515f1c2800e6f490ae70383d61ce9bfa13ca23243292aa43e9b9e0039bd242b9c0e6fe84f288c90ca4aa83d6163915e6f8415f0578be542bc3f261790ae45c9c3d42bd0ae1539bfa88c90ca4aa90fa42b856a866800e) (ReplayFast.packedGroup 6 0x58c8bf22a7964225681a28f396223d4a3b68d563cf30d83220da90b647f8f363cfa3b659263cb0cd8f528ea63c78bfa2ae5908a024aa947a5458a76299962e58d80ee2db88b6359890e468a156472a3be0ea95958f0c0be04a63bf0a8927b06892798eecf5e3f163b73f18fc21e28e0e0dd89ce8ecd1d642f63af8b38be58eacf963e48be633f8d9637f63a7269818d8e8cdb2262639f21ea39b35789498dfc9b602588a9427cd0a3e342e342782e1187cf021878eb98bfd642545a2ae5918c062dc92aa51ea37e58c8a428448c5a58e8b822fc962e03b8d6621fa3362448f228bf91b18e5c4e21d66393829818d8dfd5168ab83aa56582a259096463018b724aa947a3f9a0da316964a58b8b1e3d1a37e03b8fc61e2837642e90a28d78806586638f48c92458bfd04e8bf637f064a37d8e2c74a2f9638733ca0ca8e0cca23b8637f06896362588e4627d6337244917f45f8ac50b0c2c28cd637b42e91d249e637789d8fc18dcc07e063803a04a636f2de8ae98dae10e27989718d9c8c627c636305b805d8d7c2aa1b682f18d6c8b6272632733f8df94aad2aa280a32549fc2ce49f634b21f8aca25f91c347091f14aae3268ab95164aaa3498b7cbf221fa2de2b263573f996498d4c29a3b8634b5908a7e58b8d6629c963629e964658b96328d2963a8d3cb768b1634b22d8b6e2fc887e24191a646e8981591d646590515f241915e25f525330292518d1d2a20db63430af805d8cfcb2284a633b58b8b8231a633718682618cccd0a229632f25889ed8cacc0631963274aaa2ae8c8cc0a319631f8279266175631b2e989c98c5c32a89963130cd83618c3c2be098630b2bba1a619b63073d18fc9591cffa59152a31e292a28a896498becc0688bcb8231652a31e287ae4a8962186eccf6229619710e86c5860c44686e61132ff8b7631652b735989114accf463f052af25689c54aac3c28ab52a310e929f18586b54a4cc02316528f105841287952872ff8c61020c0820228ae54a0c0ca2d2527f0b0805d49ecc2e8be52773638dfd22bc54222b526b13d928d496c092844440333a8401494cc3a8655167331916548dc3da88b43e30f8a1810dccc360dc44270f68425184c3e2184460b0f88609181c3e2181460f0f8860d10bc3da10b44cf0f784cd131c3de13144cb0f784c9134c3de13448832198881221c8662214ad32a78ad10ffc3d60ff49cb30b89c92b3ca9e2b34ac72a78ac50decc360de436b30d83690ddcc360dd4faf30c8fad275cc2e27549d330b89d1271cc2e27149cf30b89cd101c3d610143fb0f583f9008d292008508b4a49089416d29241651534a49151482d2ae482502b4ab9029463d2ae46351634ab9161421d2ae42150cf4ab90cd48cd2ae49651c349f91c141ed27e41e4ea34a88ea1419d2a2419521b4a8929d483d2b248351ff4ac91fd04fd2b204f51bb4ac91b9443d2b244352034ad920145ed17a49e521745e9251467d17a46751e348691e141bd21a41b505f486905d45dd27645d515749d9155423d2764234c874aa8c851edd2aa1ed52134aa926941ad2aa41a4ea34a18ea1483d2823a84c8748c8c85482d2363214bab4858ba9481d2122ea52034828ba947fd20e2ea4b0f4818b0d419d2022c3503347f8b0d04fd06604f402340c80218c0cd2a10cc3da10c4c4f0ab836f30d836d30acb66303cc2a3134ae32de8c0e2b850ff31090fd6e5c3a66e550d32aa90d143acc4243a488b01d888988ec3de88e612b311a129837cc4283760ff30fa0fd227c86e22748ab21b88a93aecab23ae42632ad8261319cc3a3194c6330e8c61317cc3a3174c5b30e8c592bbcaaa2bb4ae72aa8ae525cc87625c48a321b88a1229c86e22949f330f89f131acc3a31a48db21c88d913ac3ee13a49f730f89f527bcc3e27b49fb30f89f927fcc3e27f4fd33108fd13f0cc423f04fcb3108fc96f4c00e6f446330fc86310e5cc460e560af311a0ad0e2cc460e2438f311838d0e4cc460e44fc73108fc53f3cc423f362e32e0a2e11f5c3a61f561ff3bfa1fd617c3ee61761670fba165836cb8283660cf311a0cd8bfc3aa8bf82f10e6cc460e662ff0a895958bec36a2e989c98abe2ae58f62f70aa86a143fcf0643f4aeb3058aaa0a68ae98bce2660a182968bbc16601762eb30f88c62d262e72b09aa98b8cc3a3008a76317490b22d8982242915f45791b98b7d17e24162db258a2d73008a6626d62d330d82a20db62b73fba2b58b3cf4e3d28cbd8b2cbbe46acbe23e651834a891a9430d0c246088418b1cc3a43a51334a491318b0cd5e3cc62bf47291a12b2ca9e2b262bb363a2758add0165a062b30f98661410c02248690410a2cc420a250a746b90a5461ca4e7f3507f461907d472d2b64724afb3af8f310bdcfee52042e30bd8afa0b84ae32aa8ae142bcaaa42b62af40496418aacc1a3e562a72588be51aecd6624146b71ad8b461ae62a33c2a263310a2612baceda2ba442b31184298a7c1ba090629b0ae86ee0a3830d))) (q (q (ReplayFast.packedGroup 6 0x28f8a5255a545b5198a3a51664f3273a4ef2e58c0d076cfca3f38f0688241cf07681ce017645b1e28e0e83750a791692212e7d0be47590ba30d8b9d244cb7235980ee0bc90a62444b9f06888b64198b9e27264eb391a0dd939e0ba3e564e32ee8bbe1d664df1108d5925bc96e01750af2de90ad936c2aa42891420ba869a09985fa09864d73658971934cc9e35d64cf02380962b964cb33b84b1254e4a60e583920b18951931e2763f341b306c81ba01764c3882a28b3f1a28a3f264bf35aa4bb48590dd92dcbda26d64b30d0839142ccb222d0894930ad0b230a64af3709e058bbc1728bb63170e9a31592ad1c2220630f0cea30d929c2be82b64a30ca8361927c3be217649b3068df23e5649735a80f6924d05e493648f2788a8d922c95a27364873fa9012564558b5628fe6561648353d8fe653f647f135874d91ecbda3f263430b1a34191bcc0291b62132d68b6a55752a34a88c622c78b22884647791fa4794a8cbbe2ee87e64a8a47591fcfd63f9950191ed50a3fe950591dc7e63f1627b30ba27991cd1823c789052c3c90646b8b0d91bca7a319646b32a8dfd8d2c32e25c8be5262cbf221f8989588c8b658862df13a85863d68fd155dc4f2143850a7d2529b13f85027e948ef5ca8fe65cb48e32d895750bbca9e23891e647da10247e904e4a682ee23b8f3182ac2a282aa2d14a9c09e8794af307182412b4cbf2256a2de39da349238ca9e2bc8ad291a82ee426904e47e92a6238646b23988fe47e92963cc562303b962155dcb5a2dc95752b3cbf22b364673508d3e2d2645f91789f1918ca3247a645f16589ed916d1ba26164575b48fe65b3642733ca425914d012584644f0aa82e92b2c87e2b2644b3bb8ef25b4634f21fa34d911c7c683a644386b91198f3c3368f3643f42ca40190ecf923e58dda33fa27500ac02a04a64372d5a34990cc156017642733b8f8d44acd9a44a535f03983c64d7640f2ed8c594d7d35e039a40e909a42f59c8fea5a0642b44e9099909c7e24d9936e8f764238f68c223d18f9633f8c420cd87ce837875a8988d8e0fb8b2a89da41f21d8be5906c0de25164173438ee1904c6fa12e640f4d7a40d238c8e23cc640f59c8ffe59f640b1f48855901c7c621564032fa8c0d4d7c0e60f1935d8ffc87e80f63fb2d183998fdc43a86086b618a805d8d8c66619b861a104a36159ee20a3f0535f039a2ae404935e4d8cfe659e535f4d793621f8a3dd8fac7c28fa63f310e84ad8fbc112046805d8fac3363d49be18f9cd6e35c8cbd8f8c43e12a63df8f68f463088f9633fa2628ae8fc98f6cf4687e63d73638cbd8f4c5e621563573c28e3a8d563cf3d787554aac1a24aa89cd8f1c4e61d6637706883698d5c7da8828fc58cec3228ce62572598c1e26d834e89562af4048ffa59d51c346790dd039e2ae0398b8647b80e60eea2ad262cac647089898d3cbf226091c22b163473ce9201565d5960da62ff342889d8afcf5e3f4613b23189ed592c0962285647025964334288a94abc8b64ab41bf06f805d075c39a072c1ca075805d46acc2246a563f3c99ded46ad1aa899527b307a1060d84ebb22d9279047c11e0c1462f18b8eb958ecd12879563728f8c0d58cc65e84e866d58bd1d648a55972c189c9545c9422538cf651ec0968794c4f1e9832231352ab2e983694a1cb764a149c703184ad255cf523e5480b2cf89fd0e3c80a0e340e70398b7254540e78ab8956039a34e591495758e9642591a2ae8d1962e35995164aa947a03b963e30889562f889c658c887e2fca3363af8f91271d516255832a56582a22f8831e59080e6591a2ae8d1962e35992aa51e80ee58f8c228d58b1e3f98c665928a663f196361e288b60db890e46b90bd255d64203996468aba34658b8d6654592aa51e80ee30e963e308a2fe47a96328d58b122c78fe6319964a2998f463f096362f98e0e22d8956243a2be27151eb21f8bf247a8ac98d5c0e68b196458d1c0e65918c2222f633b1eba2d18bfd6460398266899624302588a558fca0203992aa51e8a52293a33a58f56230a881a20b9961b428a3794d5c1da84a5353050818d4a8cb460e351b322d81a28de91822434c53244890e2b0a24122fcb8231848bb259a3751ccc44a3c38d5904fc08a04a40e7039963a591a2fe8ab8c562ba40e78ab83aa8d18b2a8f196325458b72591a2fe8ab8c5230e964228092aa51e95960a8a3ca5888322039963629a962e03b887e359891246891b2855904e0db82f28d786ce4a89619039d5968ab8c3a8bf8c52591a3c68d18b2a4aaa3ca588832254582a230d8ee658c8bf22a78b72280947a4d5935225681a20da90b642e90be47f90a245090664758f363cf88ba22f89ce5928e0e3c28fca586878a1b6a35e1a8869a0ba80e610b824e1cc90e604f90298d1e2ae0eaa3c658c8bf25458b72591a2fe8ab964228092aa51e95960a8a35658d8a6a58b80ee21f8d66244a33646891b23afa156413a21a0bca35e58886ce58683228d16357) (ReplayFast.packedGroup 6 0x14c9a9e33783fe432a1de15f8572160989e6759aa61e0c0b249a44c72f28bc61e2a0ea13147171be84ad131c4c614887151c6c0b21094717131869613b9a7614c9a9e33783fe43290d6877916a1c599d61c6867e69b89c21a19a6618f87826ab49c33108c461ea87a61e386fa57b471b424842634c80b26a98586627471713b85326a78cde0ff90ca437904a0f58c3e3108c4615e85766a9989e10e94861c5871a58087aa56a471b30f8c421eb87a65b2471731089be2709a8e1c587ae1e981a264a823652447176049a761e284ee3108c461c595ba1e3a59d1c5c71a1c3871635f8c2631187aa3ea8e1a384932a3218dce3728bfa3e08ea2481548733783fe437904a436905e3108c465218fa6573520f4839031521cc4264a990a5a381a252187b2528568f30f8c425c987b25a3590b35f8cde30f8c3a07a822608d983e6a3806a02a80f639589be3738a2e5c644c71a5840e13b85da69d8546684871245890ca877a1924089aa613284c631e801204c842e627859267551630f58b322cd8b3a2c584020fe863a84980726ab89ae40b98e13dfc3d613b84020fe83fe01a80723348ce6337916214f8dd361c990a6e19b4a2b7a559178c5e213b8c3e30e9a2614f9a4e3378d7e0ff90de4128f7e3748dca25d8e562a39a3d60ac0b210b516314f9b691a5c40e60a91621a599c666e997216c85453f7cc4230e979a5e58fde5e2597334e8c3e3108d8e392469765e84ee30f8c3a361998620585de667854666099aa668997262281321a581ea66359732058d8630f8c46050858a65c8d3287c81ea07980a686c842d87cc696171801295b59ab3838c3e311878a40885a6167a19205080d244581e607a85c5661d98666a99bb176998166ace0e30f8c4616c85a61678142034a5a2079598765e84ee3108c4666e998287c999e66a870a1c788121aa998587cc4ee65e99ba65c8d3266084ee3108c4666799aa1c2883a2048672424a1b3877a21d66ec55a86c8d3265c59ab65e8d8613b84ca8649116667883a87c598f07da51e66c526b34c842d458c40e66e982a65e84ee90099c214f999e66099aa645998e21199a21df926a4589119663cf2e6634de33788cbd66ac40e67099aa1038c3a31181761c083d264559ab14f818205d816a0629982667998e20c99ba30f8c3a31184ae12f843e079988a64583d20be812619b8a8633f99b222981f696d99a996ec14207965b723c94a5900cdb290063f31baa3f196ac6ea8656403176854586cc55a15a856665c99c6622a15e86ca23960ac40e13b8532148999e670998290084de60a853266e852296a998196cc0b296bcd2a10b65ab6708e7e6678bc630e8bae3e58f7e969cfea5ff582b60a997215e85726718fa6668582b30f8c4260a988a96999c634e8e49969ce5a34ca5a560ac14a30f8c4615f858666899c62078e5a34c85ca447a1da10b80a602b81e60829829969c0b210ba1de445a1b5968c20e645640310385226608532670999e05284ee2cd8c422ce8c46135a40296899c6160857a668997220795ee1be86c6663867e56e65a33108c4666784ee35f8e5a969997215c99a2207a59f94495ed900d982670999e0528c3e310a4025c9a5a26718d7e396a5a665c857662281a226f991696794a1969cc3e311a5a5968cc3e31097266608582161857a668988a20781a25bf991652886fa08984a9900d9c26678c3e2cd8c422cea5a26718582161857a668988a65c87a620780b2109a1de44585c6068977690096c9968c14a30f8c4635f8e5a9689972969cd323889272484a1da445842e17380a602c81ea0799889968cc3e310857215d843a668988a1e996ca64581a226f9492967c23666c64031b986c52d4cb529004b0b2c29b35966d05a447659710ba59335aa58f48590f5962c0be079657b2f28bae0d84b0b6df858e680469795e85c51a4c6962c28691961c06a827658385b8dcd95fc92a869657b91084cd95dc0b234aa573173a56f86f842d95ac8b628589c9958e5625ea8a165f257a328e97a1959ca0e28697a55e8ca2229197a1958ca0a28b97b1957c9ee27f821e2a563af306a3ad956c92e33d808a22a498b2d58989955c08a33d892e22965533668d0614b8dfd78cde3a7718e7e78c63df308a3dd951c63219a65430a48ae58f7cf46310a5468f788768988b2a9508be5953c6fa216654b2378d75951e51232c8c9a3d1a54637f9c1d951cf463068f968988b2a3109862950c6fa0d38859427cd02427653f94f9f467a584f27e8653f94f84f61429e5994fde7613f9f1d94ecc1a3798f9594dc66e94cc25618c652f08b8a8d94ac21208e89f1949c6fa8f465233d19c1d947c9a62a3651b010804689d5e6b7c59e6a13f9f95945e5169469eae1449e89946c50a143a031945de6a7ee85167e565131bea50f17c8855942d4324ff8a1a50665071be8855940e5021ca870e7d1650380b871e7d7643f2d4a43d93fca6631664fb0f2a2c5045c116043805d93dc03200da275516d45a)) (q (ReplayFast.packedGroup 6 0x3785b20f584ee15185e218e86aa65c84b11aacc3e3108c3a3119b1668180ae109842e19c8c7a132870a1c49b3e204881617181ea07e872518ecc3e311863a05080d207981ea164858a1719b162079b3d18ecc4231186ee6c598ca07b903a171870a1c787122059ac26cf86aa20445e36899a5665c9a4685199ce163859268b989620781ee171401b00284c616c8696103801a15184ee1789a566c5987618e84ee04e98ca88d9a0630f8c4230e8c4611f9b7233483fe43290ce864911a40e870a1c787126b09b3e1aa881220585ca3a587279479b6104ecc3e3118139178cc3e31199721789a4661a872604e98c11c9d97288d86ee67e45e333483fe43290ce864911a17898366128726605a23640e982e1c4858e614472730e87263a5840a26982169234727172881e1659851178cc3e31186ee1cb85e204ec14204e45e333483fe433911a1788726172472f30f8c3a269a52d178ccd20ff90ce44685e217387273a59a3e62fa23667d46ef3638c3e3108d5239245e307a872d006c53200284c61a584ee17890ce44684ee00681ea17385e2432a1de05f987618ec226659401b13b8c3e30e801a17285e2432a1de05f98766df8e7e3a29b726d889362a4417f30f8c42369857a39285863468d3a05f8e7e631982a680417f67e982a630406330f8c426c39b1639f8da63928d3a6bf401b006881613b8c4231184d601885e220c90ca1bb89c2877857e204858263286721c640636c585826b9401b2058c3a311881e04d8726612400b131869613b8c3e3118b0a0028532052801a018817e172863a079857e02f9852207984918ec6961318b0a13b800a14c801a018817e172881630e8c46135863a3748c7620781361c9c72664e4c7705f85ca2058d2e31d4dd3205984a2078d2f20c86ed05fce5a05f987131dd9e615c9ae518ec63a83485e1018c1ea01885ce39698711bbcc4230e8c46270857220499de64686ee0f449c330e8c4664f98521c99acd18ece0e16c8c42311841e34c878242485aa6318672396881220585c9178c3d610083fa0ff863a01c8cd233785e11cbc72e62b81f66bd472f2058c3a31188321cb81f66208726629472f30e8c466539ada1c9c3020f4406307a822e01885cd05fcc3e30e8e5a39980622a489366da413720788266b2401b14c8b0a13b801a01885ca17381ee07e98be6bd881e15f9b29018ce723969b59006c4ee01a83fa436905e14c8b0a00688de062806207a821617380f639680aa631406330f8c3a2a3401b0628725002c6961318b0a16c840e13b854600290ca436a1de8649212466905e006806233a807a04d817e1cb88f627089a61c949c368f9af6361a23a40884ce62f9b2a004926a16299f51cbcc3e311888225d87261cb81ea07b81fa62f814207980a6034926a67d472f17380f639c801268f8d86133472730f8c3a2a0417f0378c3e2cc8c3a2c588de25089a62a381ea08d821603d80aa620413713b806201e8cea36c8b0a05f88de458813505fc4ee1cb888231d8e721c989a605f89c131dc4ee30f8c3a17381ea30989c22878a4a5f74c2730f8c3a2698a85270cc3e31189c11cbcc3e30e8c4625d872617381ea2a1872e270da3e6198d8688e84ce62f812e962472f30f8c3a28f8a1228d97ad1c9cc3e30e8c4639c8a8268f9866361a23a13398be04b813b082a58904dc06223788862208a9e2fc8c262708d8688e84ca133801204e813649a8c7639c898646d92021cb87266b998ae16299e531dcc261738c7626191b647292023cf8e2a3888d2e2724c7730f8c3a28f8a125f749c36899836691893668f8e7217288321299a1d018cc763619a35006c00a02589ae340a20622988de0069162018400b0fe800a0ff4063340809626b88a60188d8688190ca435a19242384ce00189c20a68dd1006c8de4588062361806a006a1160fe40636918e1a01851633348e66347a4be0ff401b237806a0fe90d643690de423905e485801a3348fab3998f7f3478d69006c01a6918e1b2499a3e39c81fa173401b2378aba133801a00480f607e829a640892663f4c7768d9aee88e84ce40898b60049b2649a858a67c49c302589ae88188a62ae801a018d83624b9a45006c4ce0068279002cce63348cea31d8c723308062001800a01a807227084ce44091323869aee63d9b4e1929aba1c7860d386c9ae2298dd240b9b769559879374d81a24b99012c2c3d613b911e445a16a86484020fe83fe001806a01c8cc231c8cd23398cde178853213389c368d98da69789ae2b792a5178cdd26da44c727085221a589c23df90ca86484c613b85e23ea8b0a88d8e1a62c856e6cf4e1b15a85666324b0b2c28e193eada2e15a9a552c2c4ee04c84ce360853e2c245e33df90ca864a1de13b85e2361a23a133801249a8e1b3868566156988d386d8b215799ed270c4c61a5840e13b9a7e27085466849162432a1de8648e1a6a9858e16599d688d989d386cd8688e84ce6278012162926a67549c31319a7e1a584ee) (ReplayFast.packedGroup 6 0x5d84bc304d8bca30e8b3a3bd87b23fa93da552805e2dca4da4ff90ba60696f122bd87a66c472704d8bca2cc8c4230e8b3a31183e610488ae1c9870218d864e117848e0f48262083816603694a11c9c412105800a04d80e605f8bc23f6916e191920661c9a7668984fa6c3a20648a872561cd8826849a5e6368512693a20661c9a35620c4f614198e26ab9a9e88198726a14fdb22b8bc2104800a2f28c42311814a6238fda20498820b098b53f6d88e002985e04d80e605f86be1918bc62eb8f9a3f6588f22b8bc210483e64ff81363108c3a0529882528d4a2017588330e8b3a3118b1661a83d2043831161ac22608398f545bcbc62f2875e0028136039817e2cd8c422ce8c461af986a1b088112f0c35622bc4160028136039817e2f0992a64e84f614499226578d9a61788ae1c2988e64ca57a190865a64b86be65a8572160857e3a7991a659988245ba18e1e0588f65181362eb8b1619386526338ae665a98732b087251afcbca2f187561af586b0028136039817e2f28bc63108c461d786be10e88111afcb362ce86be3869a7e61c9ae548ad8ee6c78ac26bb47273108c3a5e18fea5de46ab66c9a3e13f9af505fc5e605f813630e8fea3f9978905fc5e605f81361c9922a15398b21aa823264f522b1c9800a04d80e661a86aa48a989561acc4230f977630e99025e4522b3108c3e5dd8c3a5e485ea53086aa28998ae62f85061cb98c51c9c00a04d80e605f8bca2f18c422eb85661549a2e6b9875a13f96fe668871e1db9ab65e786463e4417f2f28bc61e28726154817d1c9c13631085e630f87265dd8c3a5e48c4657b986a16c800a2eb8b16632990a64594c2289988e62f8d2e052820241e922a2d497869338ae6267818d645d90a08c9881642c13617987263108c3e5dd8c3a5e486aa640d79a288823208e994d632c13661a85e61c998961aa8232648472717987263118c3a04d8fea5784727179878a04d8c3a1eb98ca4ca8725632c7b21e28bca2f18e1a1d6855615496b230e87b25ab8c3e5aa8e1228899666329b62068823e522588f4a98552648586b1e28bca2f184c205fc75a05f472f30f8c3a94747273fa96f11aacc3e3108c4657b977606894c105fc78a2cd8b3a179817d04dc6aa1cb86aa04d872560fc58e12e58230fc83ee1d741371aa81362058c3a2ce8c462c582320f48d2e4ff8312121865e0fc98694fdd92a64e850a64549c302ca5711aad8221c0881630e8c4662381366088bca2f18b322eb8b1605e816605c89c20d5822608d820e4ff98f61aa8f9286a863e3b5a1e61d789420fb805e640983e4fd9a8e20e9af560fd83e20e9849640cb322cd8b3a2c5a12620e9aed63fc3da85153f723d93f563dcb322ce98f310f80d94ffcbca2ce862209853f730f8c3a4fe93f628293fd608c7022058c3a311849e126846a12085ea0f4991a645982265583da01a8cd285198c3834840560bd82e1d5587b6a3850a6bd41372058c46310813661e86ea20458b70fb84ea32b805d629c4f2667588f0f489c161ecc46310881604d88122cd8b3a10e86c20fc861a1c985ea1cb986b2058c3e30e8b3a3118b1634b83d20c481262a4987a532816e61a901a942587b6bd88366b6586b2058c3a2ce8c462c58d2e0f481160c4503b6c39a76143999d04dc8162cd8b3a04d9ae605fce1a61aa19504dc13605f903a64f417f04d881661a993d04dc81630e8c4604d986a1c083d208c817d61cc51213d987161ac6ea38641372058b3630e8b3a3118b1604d82320f48d2e0b5831261a8e1a61dc46e1b1586b04d8b362ce846e12886c66cc848663c99a219b865e01c8eae18c8cd2091840688a827104dc13661a5813604840561cdb366179a2d61adae669f88326b3586715f875d614cd86132583734b831160bc54e1d7581b0c8a2d1605d086415581341790d95b2cc9e37f568f26f906a06956031948f913fcc9be5394fdb3f68c4230e978e5e78ff25e555ab15c8855374cc4230e94a11c9cdd21c955a30a38311528d3f23fa93dd524c0c602f85a14a9c1a26204e1b3108c4638692a61a584cf13395ed4a9ce1a3108c4656996ba3f7c7ae5a24fdb3db8c4230e8fda4a98fde40398014a9cc4230e900a4a94fdb3db8fda3f88fdd521cd7e373532b2f28bc66f852a74019791481cbae2c58642191a1d5480e0d21e0413704d9a762069a6d40ec81a64c4e1b3118e1a408c7a21e787965684e1b3108c4638696a21e495b9386cc42311878e1e695cd05fc17e69f4dd320d883a69b4d2f30e8c460a383d131dcbca2f18c4231188122c2c4d61d749c364e883a64a472f64e883664c47276b2883e69d46971ec87aa56f45e302b9269133c7a65bf44c719f9091018d0ce44685cd006c132133400b1038696131800a00684ee01a83fa432a1de86490ce44685e214c80611bbc0ae10c46ab3108c3a3fb863b4069002601417f20e9ae5018c17e17185ce20e806105fc1ee05f858615f9b166df9b3e207a1c505fd8ca62b817e86d45e3)))) (q (q (q (ReplayFast.packedGroup 6 0x6f5b3f3059a5785d9a556cdccfe3b85b3323589fd6cacf463e55b273058be56c7c95a6bd5b1736c89896bfcec22625af7068a3b56bbc15616a5ae7077805d6b6cc162bb5acf1f3a0dd271c9c612f5acb2c7a179271c9c604a42c30cb82c16b0c40e8fc5abb37089856adceee5b65aaf21e8d5e90642530caa0ae0e481420945aa78db86aa2515a7f2c7a3b969bc3b60a3a25961dd8762145a6727d89fe2318a95697cc423d7a13e1d65a578698aed693c3e61975a4728b94d168de1068bc56a3308829a3b6a309573c44612e554b1e687925a85023408954a573524b2e08a6a4925a2f6739a133028c3a6845a2725681a20daa3b22724b0b0cd8f522c25a1f3028f463e5a1fa3778dea3b3a2767198fc1684c7fa8f28b2a8ee5a070cd87ea83b50ab1e482a2606875242a5a031fa929d67ecdbe37097312b9cc0a2dd8ae567dc8068a859f32dd8ae967bde7a4a69f21677e0127cd871e7fc59d77dfa07213f9ecd673c7fa3d799c1136c5da10e927e1368599671da9a6d98e666de59c30cda0e966edce272a84fe72e59b31ba840e12a470f1c39f627ff871e80c470f66c9f4a1c39f2966cc72a1c49ff966ac8722ab8b49668c04a2ada349667cc422aa8c123d1a0a5663c5621568fd1661c2b609859837e69e6e1459fc563cc8ce63c597b7e69fae2b09d2956ec8ce036554b1e495b92dfc94e2508cf687942935528c162df8292342a4ce22954e30cb83f218c8cb6841517f2908a3a28394e1241ca9e2fc91fd040d17e24140ff03f800204051eb28c8d6647a596b0c8a345047c702047596719b865e3ab8631657c1d283f44e313884d606359571c083050a4c29285c59478e891a964fcf462038fc564ee2660a19b9d64cc29a0d84acb29ba365200cc0a2dd829a87542cb0b2880282b42c72fc8ac9094c2c6094805d56ec78e1e595b964bc1568b7592b2d5a46147acb5647a58cf2dc98cd45bcd9a45b46971e78695646d7a29585917288a5654a6c4f24a64ea32dca35d2a9caa63a84d2f3028d2d2b7cd0a2b7590b300a4fd640cb72884438f0b2838d100c3d610058f730298d9309cb7630941370ee81354a8cb8693e43af0eb92a163bcf5286a58e3189a1fd25bc9fa27d88d625b444b18584161048449056cbe6056a369636c3c284d58cf3bc86da3cc58cb21b8c162b9c29a2b958c73ff901a4fa481f777881a2079da962fc3be62cc5ee218540f3fa94494dcdf6e7f484f6815535b4d693725038dbe51058af1f8885d4d6d35a36d8dc24db535b5028dba4d6554b3059549629c86e21da2d5627cb762ffa199625c87621c8a7207189f1623c86e21c8b8229f8122250588b3008c61620cf6a2f9587b30f903961ce08a7f38e5a823586b32b8c9683058373e48be20d856f32f88f955abc5de90256a72f88bba0ef83611cfc73e2f955e328d89894a9cc422ab88723c292a540ecc2221d8aae40e55db3d48be5552cb7e95050a72fb8a0a25690a62d454a3281a3fd4ffcfda32f535f1f688594cacc162b952a70ae8b4948ae43e0db5207308903945bc52637f503b3d483362f94fdb40590123f98ffa50e93de50d8e1b1f8a3dd374d3c221f93d5112c6b6111844a0d1a11a1d54d2f29c83c23194c272ff8ae52b7cade22a4bc31fea3b91c9cd3a3678cbd04dcc0a8a3400b1c9813a05f88620028bc204d935d2f0c72604e817e0c58bae2ce88552ebcbae2f09a2614299792f0c4f66294baf69d998213f9a112cec7c661747271be81391afc02600e818d0c5d03a0c5850a1459a9d0c5d98214499c104ec31604e46ab0258d02881431705f800a04d80e61c986aa69d998213f851668483166a746ab002813603987261aa999e13d851265e831667046ab05f800a04d80e61c9850a13c903a689831761787ea4ca413b2f0817e002813603987263868d2e1aa8316049813a30f8c3a05b8a8622b8fda3fa94b65d58a365d143172ce8b1660d83151aacc3a311922904ec17e0028136039872638686be45b873a34b86220fc8bc22f28c3a2ce8c462eb8b1604e84aa10f8dd2017808e0c483d20d8413b0fc87260028136039817e30f8c3a311807e04e920601793ca4f793364b992a628981a20f486aa627988a0498c2655d52071c9800a04d80e605f8c3a31194a145bc17e002813603987263868d2e1af862618883f22f08bca2f18c3a31193fe1d6916e05284e6481807e01794a3043922b0f493f5481c4be12a8d4610f8cbe0178cf2023866d386cc42311881238693fd34bc13605c8d2e1af83f21888166374805d45bcc4231193f24cd87b24de4d2f2f0872605f81068f846bf2f087260028136039817e197916e1af857212a8d2e08993f534bc7260028136039817e34b93f52f0c7260028136039817e4fd87021b387260028136039817e30e8c460f4835605c823605e816637488ae3f6920648a986a2f053ff6689ae61429a7d48acc3e30e96aa5ab8a0a5a9520730f8c3a31195da5788a0a5754fdb30f8c4230e97925dd8a0a) (ReplayFast.packedGroup 6 0x28b95065cd87325b686f31f486f28f447330c882a23fa90121e98c4e48a90ba5fe90a28db8ea203b97c11a7c2e60ed8c2228b8fea4048b622e9944a511959254197ea0a88a2606889ca0c78b9a0c88c0e5cd921e4898f52886a15644e91ca4288f960dda3be3ae92aa33f878a22c8b025f08e0e1d5875a3ab8d9a8f98cbe1cc85fa0a896da19186da3a8869e037841e17984b1272c1a228982a22d887da0da97da85589ca48788b62d497c25fe8eda2b849cb42fa156475921e93b89c92e9ce1a0b94b973f08fc6383878a48883722e68ba6303962e27347db2898bee303921e85591ca8e542e728b8fea40690123ff8b625e5950260283b656382a20b997326b38e0e8ea8e465f942e74048ffe40697960ed958e3fa980a28b95022d883222e597e61f6a15648782e65f58bee58d42e73ff90123fa980a40697960ed958e28b95020c88b965f987da42e90a20a88b629169aae95a97be5fd80ee0b947db313981a5b5878a93c42e7510943e3a882f20b996d61b382663c287da3f3a1828d88ede8d5656b0c882a248a878a1e996d693cce466dc5aaf2588a626ab645b3ff901228b950240697960ed958e0c88b965f989623fa980a2808a4a5ef9aaf391a1392e5c2a24048ffe2d88a26068836a42fa156475921e2d48c0e5fd8b962fba56a5f59aae5ef624f32fa11a89363ab28981a28ea9222487836a2e68c0d8eac1a285591ca0dda45a4aa63972569597068959542bc35642b629f35798cd6abc29a42b522342fa156475921e93c4a2f3ff8a2e0ef901a429d0125e54a2f0ef901a4048a2e05e975928bc976830a29e3d18c4225d8c2248883be0ec901a404977e87e8f963af8ed636c8a2e0cd823605d90a68ea8dfe5db8b262f38d8e27b4a2f404901a5ac8ef255386da0a8977e2d8a5725bd90b642e83221e9a10248690a228b922a8f88f320bc974a2809aad8a7d01a0efa29d488c3be488a395830ceda0a6a0c23e36397406a29f3fa90125e652230ef901a4048ffe67d979528bcbee2d88a2e303921e488a156840a3fe551981a5bb462b18a82610dec5ea8a7431b0c683790d1c3468e5805d95cd6b231396f5608c336608656f1409d89959c06a958ccde1015a1333783fd3e2d0fe884a0ca3e24adf05e9a11027c09e2b7654345e90f594de0be3e6411f0a3811d94bc2ae1e68375947d0ce101554b1e8954990fc61690f4827206882676b5a3705c9a3556ec44656e650b2079df593fc3f20fb874d93ec7fa837619b3408cfe86664e347690c60da57033278df9285d7022918a165c757035c08a225c264db32c8df94aec2a24ae8369933c0be01764bf0a882ae54b647f235a12d91ac99e592622b88a8371906c7fa90664633c288063f15933305993190fc7ea91f61b3829897155cc87e86c92af28192ad556dc66887545f1b7a0a9226c89a62754575158a2a2939559515d456286945d558d56255c8a1e5195b9f29e9b9d906c4d6938640b1b586de54b64031e696993f7c7b23f761b386ca3e18ffc87e8f86347256a3458f8cb5a2fc8ac5697da5e2f958a36b59a6a07d98a18d7c1a2256a35d8ecc52a06f63a313ba3918dacd0222763673b58ece32f5a1305d9a11471c43a12c498729091c626162172e0a2158d7c3768eca345697cf5e697875a8d2cdae25c419f06787b58d1ca12272630b2ca8fc1889cb7688962f36c69aaa1449b818b7cb822318a6a2504ec721c8ec5471c20241f91c58b5cf521d6a0ee1398dfd8b4d07208062a31ba843a68062872dda4ce7ca61b78b3a1b5651d1ba651625b05a927d88dcf363f249872908dbe261622b85682016b0c5da6b059b317699b12bfcc362bf621f3c28fc12bfc95a0688a12689836a2bf91fe42d621729a8c59884ccee35d4907256890566cc43a66c6207068836a8eca48987fc43e12c61f306e843e17a985e16861c73b58ece719504341090f186eced237a8f9986dcf963e48eca82e61b347591f1865cd5212e618f3298cb63c499a9620ccb632b8876620617b3258ca635d61479198d7517dc6fa17da13517cc6fa17c886184fd09e22761370f188611fcc3363088f528a188461fca215849c03a0cca2f1845ccfe45b4af329b8af12b3e1022b360eb94d86613dacc8e3248f69830cc162bba1766d6a241823d85e1665fff3268cb237f5ff33228f117dfe0727fa850a7b35f2b2dda2268cc8c257c8c92a02088a579bc3522f95def324a46969fcd9a13a572f12fa3e669f56975a587ae1e996d15a5d72e1ec969569fc4be12a8d4683247cf1f39a7e3185ddf249a1b9741c5e62145cbb0cd8f5e1d65cab33b8d763278df56f8c8ce04489496e7ca7225c5b776dd9ded6e1c5423805b7f3238caa3b85ab73bc9ab56dddd060b79bbd51ecd0a51e5b376d39b351acc2a28dd46af1ac86ae2d25a5730586526955b733c28fcd6dac53e3804b172c58be56d8cc42859814a2f98f5a13a5b5b33f8d022bb5b4f3248caa37d596b30d99696d2c8ce25341bf052818d06dc1b6)) (q (ReplayFast.packedGroup 5 0x13803206365bf342a24125ac96a27f65b7968979a3fa9789968cfee405901a600659f5818fe6582659b96680fd95ecffe3fe96cd95cc7fe0d0a3ba8378b4616183991bbe1de87d86ee31f860995acffe3f58ffa600651f0f09285094c35609464f33318d2a2408e7a35a64ef33398fe938c88246390e5916ccea947643b2a583c65d2641f75684f27625a5f3d78c4269763fb056a3f96bbdaee13a641736a84e98fdd94a6538be58facc460ca96358f4cc0a31663cb0ca83918efcc2225551cb472a15656563ab30283c631863970eaa0ad63cc8fe220574707a922a5d18a4e5e2552354886650dcc3221e483715c9cf0a39188063f3555b8829559552d54a1eb87925dd554b5ba87a25c94e135bf8e125bd4733472a1561cc54e304498f1408c3365384f03552902118bcf0218b42c72d582c58d8c7ea8fd42ef2db82ed314cb6e314444b0f98449244ca4e2444ad32868ad18d5cc228f24b9f2878b9d8cdcb568cd490b2818909067c80a3f34197065819d8c6ceb619958676198755273c1a293889cd8b5d7f640797818afc7fa8af62a71f1a525860da822f95ae7472a15606883760dc8b068c65aaf0a883754a9cd061038dfd303c7023034b8b2e292a54adc87e4ad5a4f024a3b158dcaae907562f16d8201548e416197522b48a94a629497494aae0727d484fa7eb522b2928a4652e52270fc9a4d488c96227d521f1b7952142bd08e4654ebb17085b65874c0f049a1092fbcc3e8a94ba7269899627b41d30749ae52e5c9ae3e34b632cf80d92d4cd6a2208a2f46392451ccc1a21cc49cb49f86c50b0c2860b047334aa8b06274440b03b84091a7c962298a1390b9d0124068fea0b98c221a793e64f8979a3d187328868f9633f87db1fea2891ccc2e63fa901a404869e5e68f4628b94ba2d896f60c887325d68bee28f87da303976e487a15695c8f0a272473328b9012406869e52e8fea5e682e62d4976e28987312d4cf464f893e63088f9694e8dda89d89cb3918fc11cccf464f893e63088b62068a43a2e5469f0b98c2228b8fea40483b61a78c3e2e9944a51195061cc8f520cda21a3e58cfe2728a0228f8a4a5f697c22588dda23190ae84e8be68938d3a2c48ae31aa893d272cc223d48f968868cfe0cd89ca1f1a2d5272c3363d4959230f8c222588be61fca3ea5b686da2699ad51cccfea4048ba628b95061a787322808a3e29297da5f0896283c88c684e86fa917856e21547332e98fea40482e60ed9592) (ReplayFast.packedGroup 3 0x97fc4ee37f4a5739589be29550473a7824e41165a3968a5b64048fe65e458c7631a5fb4f7900250d5203480840597dce6e3a68e8682465f325d818d97bc9fe2a254ff53f8fea3ff950953fd4fe3f594f9521ce5a52165eb3959485979e5e601c807a74e65e774380767a365e30938275339cce601c8405442c13288e81a641b9109977ccd210146ef19e86ed976cbe20e665d78719c71913c6d2913625f2dba25d974c7e68f7433b0ce83898b4c32a0e65bb725d8aba21f964a6ed473306887328b4628f0f2a28d0b8c2e20b165cf0938271972c8ca25265c7014803606365c3))) (q (ReplayFast.packedGroup 2 0xca986152cd4ea52c8fe653c661b618a3bd942c2aa1b682e95bccc225bc54b39428e1a52c650b40594e92e4e2764ac48272cb8b122e440832ff80827ca481f942881e2099dd9985c5ca447a1da1e066131f184e9983ccf622a401b3608019982c97a23d8881981c92622766032e18c69) (ReplayFast.packedGroup 1 0x94c296094662b1f783a621462bb71c8c063d48f9633fa2628aea0dd989ca66488662330283aa318661f0ea90e9986cf520cda61953ccc46))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114340),(3,14315832778760),(6,20493045356047),(8,7154040715702963204),(10,7047339142091398),(24,20149851936784),(32,4060854153686100105),(39,32935873173),(45,14311925773832),(57,25814925356),(63,18151611834377),(64,548755403131451269745732),(69,6836921314120841),(71,42021521),(77,115353),(78,114368),(79,7050432593597062),(86,2310156276534588028047),(87,4511425704497862283),(95,114353),(101,3589081871039508782596),(103,8988397954235534),(108,6836920374337156),(109,3735817411837107844),(111,14041903603844),(114,6836922119429764),(115,3735817413582200452),(116,7296518382493316),(117,1792762621682012202116),(118,8988400770710690),(148,13357122403989),(152,12252775786643),(160,6836921314907270),(162,66942647),(164,28641955993),(176,93843),(177,23376050819604),(178,48054431),(184,1533938094001367048),(185,42254879),(187,558310852484048852626452),(189,8948669604976656),(193,12665898739848),(197,16247773284397),(198,13479879285156878),(206,11016496293518),(209,2309344500427554098308),(210,17349448419500),(218,19657937923086),(219,19662099985430),(220,19662509981198),(221,19662099983374),(222,14315164078215),(226,11016497343630),(227,17548070436506),(228,13078217176206),(229,13078217174158),(230,13078081645710),(235,34284602015),(248,21035958691349),(254,39203129860),(255,39217813541),(256,39209687077),(257,39217809924),(258,7327705999880721),(265,39474187782),(266,25146769567),(267,39486770694),(268,20217230544390),(269,16317984118956),(274,6838850032856741),(277,300148345282963164646997562500),(305,20217232912935),(306,20492646373419),(307,2346201817042747686455),(308,20492646372874),(310,1792763361516972743812),(312,14043916869764),(314,16105367230090),(376,39489129993),(380,50682528),(381,59081361),(384,25168269336165),(385,21043475934259),(386,21043474884114),(387,21043475932690),(388,10774259678340626),(391,33618519735),(394,6592073953781907),(395,17212682106551),(396,16655125669522),(398,17488628743233),(420,10911423485731878),(421,6768202503454263),(423,31998188233),(426,62236869),(427,4006810751191576243),(428,10068163423646225),(429,13081444705446),(430,5912704603226672196),(431,27425579143),(443,13690644608066569),(444,98999),(451,8316592448919611),(453,15968868846756),(454,39474187791),(456,10387101273607231),(457,4530145099213014178),(459,31868166800),(460,3875789103709713),(463,2309849960702910756523),(467,25550480554),(468,147225),(479,20904830329388),(480,39489129999),(493,7009925527627107332),(499,8987506343507616),(501,50687647),(502,8989225404429986),(507,4151347050742367386),(508,34007774905),(512,64078549),(514,17005708940430),(519,13081442861121),(520,14319200804929),(521,28360124552),(544,11406618723912196),(545,11406619797654020),(546,22280833894933),(550,16798347274957),(551,15696548434117),(552,14595962014340),(553,15695473642116),(554,15696547383940),(555,7860432292323373),(558,2356471858601504113826),(559,30256763552),(566,15833181032070),(568,30120423513),(571,17484860670010),(577,7516303142908893722),(578,1660426326808758280),(580,2038200171181124625),(593,15970888681608),(596,3501489495608204420),(597,34019063995),(602,16386830994574),(603,2198916836179791387780),(604,16108059989642),(608,11687544483519044),(609,1043901079115808383502),(610,4088820295309897),(624,2021204812185214991),(625,2143431678293348262020),(626,1163494918183321801921668),(627,1016014860589587770385),(628,11759150178274318),(629,11759150042745870),(635,16383207118022),(636,14321487285390),(637,16383207117966),(638,16383207115918),(639,16383071587470),(645,7261749535613498),(651,185157),(661,3101056443290811899919),(681,14821020293719602),(687,5840788570236004868),(689,11970670340647492),(690,14252096430734),(691,14679866453826068),(692,1043829303344244231188),(695,17557482731153),(696,4277590092987601606),(697,59091652),(698,66433237),(699,16797136160916),(700,7297001301549704),(702,13246176042201144),(703,1126911498020117294097),(706,34006197421),(707,285798488128400087401924630),(709,8811240487490714),(718,31860293291),(724,1034912775659350690308),(728,8701967509033095),(735,1996074744839839223940),(738,17550495542937),(740,4602589652758660258),(741,34021153477),(743,2649236575264828042257),(745,16387099433670),(746,7786519121491432474),(747,15348110280749),(752,66972859),(763,8811239547181722),(771,27017948308),(777,30254925972),(778,19735533101081),(787,38401764895),(788,1551520861901215186039304),(790,30256771280),(791,15491466895520),(792,30256771232),(793,30256767136),(794,30255718560),(797,7859334798730413),(800,219929),(801,7011619336587609122),(825,39222266389),(843,59088529),(866,151305),(884,3826243522003241536),(888,2236333553466789681826),(896,33885100204),(898,30254932128),(900,4582425417591062586),(902,66976449),(936,37595394568),(942,6415384208499217),(945,7085755747341444),(960,8949636802314815),(986,17488635873978),(991,12674085459118152),(994,8989434525890760),(995,66447596),(999,10384339718376452),(1002,12674015933009969),(1003,13449173917031486),(1008,34291182830),(1009,34291182782),(1010,34291178686),(1011,34290130110),(1012,17557085609150),(1014,58820209),(1015,3465321331036290591),(1020,3716040354034884623),(1032,12531010440324),(1033,203625),(1034,7081983121665035268),(1035,32936921749),(1036,7498148007314492438),(1037,20080191621636),(1038,34015381179),(1039,15489718099083),(1040,5316572067735800836),(1041,2237908869945502212),(1042,208749),(1043,221977),(1046,203529),(1047,207625),(1049,7588219999861902358),(1050,199439),(1051,207631),(1054,217873),(1055,221969),(1057,201493),(1058,203541),(1059,204565),(1060,39486778407),(1063,66439877),(1064,215833),(1065,17343110496832),(1066,4474692973064),(1067,166677),(1068,15969947823752),(1072,10102389892739120),(1073,221983),(1075,201509),(1076,28641167508),(1080,164639),(1082,17557482746016),(1086,4902736579635454472),(1087,34291176167),(1090,2002345645007969798),(1091,213805),(1098,17349162915493),(1099,2092913038010362900),(1100,203571),(1101,215893),(1102,211767),(1103,17419644291804),(1104,215863),(1108,203577),(1109,204601),(1111,261619953289292855430646852),(1112,3912690523461669),(1113,12815647582245420),(1114,204605),(1115,16317171196587),(1116,10351841726713381),(1117,204607),(1118,208751),(1119,7895474917122637),(1120,215881),(1121,2143575507669046550545),(1123,201541),(1124,203589),(1126,207685),(1127,208709),(1130,17418838687892),(1131,217929),(1132,491939214894153164399112),(1134,213837),(1136,166693),(1137,15967526668424),(1138,7442766772962079761),(1141,217935),(1144,207697),(1146,3981685555472392),(1147,59093152),(1150,7444104811786046486),(1151,7516303143849202714),(1152,3912342493732356),(1153,17415879103675),(1154,7083676930625537058),(1155,295536211217073629822477334),(1156,199535),(1157,208745),(1158,215929),(1159,3357092132583666230),(1160,16383207119502),(1161,48318100),(1162,7050087910122048),(1163,30239437460),(1164,201581),(1165,10492233063878159),(1166,19662509981206),(1167,7335878509758284834),(1170,15973171958408),(1172,59093137),(1174,28103232149),(1177,156453),(1178,39489129990),(1181,16455824414892),(1182,3699788616697973892),(1183,6838365632402564),(1184,4439367835568378503),(1185,59091616),(1186,4511425704498662042),(1187,28507736741),(1188,30255718605),(1190,16241430648357),(1191,13081847623334),(1192,34016166553),(1193,31871047845),(1194,4403828865601927213),(1195,22967089928777),(1196,34291969262),(1197,3027304757196594909704),(1198,1587239527471389704),(1226,29046966420),(1236,14041896525444),(1237,14246448278663),(1238,17344739760237),(1239,17549418917536),(1240,8952246788472876),(1242,17205419664531),(1244,4258728515105497133),(1277,15348108705837),(1279,4367733418503521393),(1283,34142478433),(1301,3718013432088535576),(1302,7188076619407896),(1303,1587558317795324436),(1310,32939022533),(1313,6561154026617987628),(1316,16378902418055),(1320,3753896878680609340),(1324,17414519564304),(1330,14183645126737),(1336,27017157767),(1340,17211733940895),(1343,17488628752400),(1349,3898583486015310984),(1352,8883120382239892),(1362,4582918421183233567),(1366,4602202074095644322),(1368,3718013432088273432),(1372,4088957734001225),(1373,16240626391589),(1378,17484851757080),(1381,3085761198471752987665),(1384,14868143221896),(1386,13287601297063),(1390,7084654624051335),(1395,8175443316379783),(1398,4565468900026316442),(1400,4088820294521361),(1408,17419639812773),(1414,5064866169173584910),(1416,813100675710062962705),(1419,9575655502258702),(1420,8882501906942100),(1421,17209723291290),(1422,14595961211524),(1423,8316177702246505),(1424,16864778488452),(1425,32939020485),(1426,28507738309),(1438,4602343361617167522),(1443,7011512053919388678),(1445,4583551327031819807),(1448,17414669570232),(1449,33739319441),(1451,25952349869),(1458,16317580155052),(1468,66443419),(1472,17349178411180),(1481,66952887),(1483,1159216066543669386232968),(1489,7895069034315793),(1512,7262026296771153),(1540,35593931268),(1541,142089),(1542,19662107328025),(1544,65631907),(1546,39486770703),(1547,17205014651546),(1549,17418834493588),(1551,8425033531744392),(1556,20493317462059),(1558,8178677569393288),(1559,62223531),(1560,8812409389685402),(1561,17205014639759),(1562,62228113),(1564,2199422119911302156368),(1565,2272432997678289333385),(1566,34011449019),(1568,2347283951862628054170),(1570,30255717024),(1571,30251779729),(1573,30253352593),(1575,32808217284),(1576,3808369102938468369),(1577,16248049867459),(1579,34276204704),(1580,25952338065),(1581,3356741605425482884),(1583,50688145),(1584,39620463108),(1585,33881687744),(1586,56732355),(1587,25854119800345),(1590,30256763537),(1592,34289608379),(1595,66431675),(1596,5840366358307803652),(1597,59085457),(1599,39487557129),(1600,28506665049),(1602,30255718093),(1605,7895344994361935),(1606,14183645102673),(1610,2039292057778137096),(1611,4602340057162012303),(1612,55918746),(1614,4564479745154684038),(1615,34291969183),(1617,1971564737634885011806788),(1621,21515020424),(1623,31998184587),(1625,6556962062936210),(1626,7444350964144305695),(1628,32140284639),(1630,4402421487757457456),(1632,4258306301824622637),(1633,12252776573075),(1635,17557085577895),(1639,34291952267),(1640,4511848055745124499),(1642,16934844335766),(1644,48061064),(1646,4257390680574286350),(1648,33604335277),(1649,4295746328354415212),(1651,66942637),(1653,4403828452479785005),(1655,4257884227614307896),(1659,4257602202076471341),(1660,66437845),(1661,66976439),(1662,8879258239005741),(1664,25147043494),(1665,34006199981),(1668,39220172837),(1671,8989431160199842),(1673,739295614441812929553),(1675,17557482739899),(1677,8914999502250630),(1681,3607953961098975760),(1683,27425327760),(1685,14664677542548),(1687,2355930439971835049626),(1689,4295322396969738382),(1691,50672264),(1695,16311525660298),(1705,8917963847602824),(1707,19662099984910),(1709,34139074160),(1710,5985184684608623661),(1712,60911277),(1714,14937676148390),(1715,34288009915),(1718,32805062804),(1721,14536653850295825),(1723,2199384611858842474150),(1725,1206513730503195102030865),(1727,4405479644109385),(1733,8346679073872457),(1735,1206513730503195504684049),(1737,8811377389573274),(1738,34291964124),(1740,16383071558791),(1741,17350253717708),(1743,16796194261652),(1746,8177645701632135),(1747,33886689996),(1750,16317309627028),(1752,4601426637877237402),(1754,33885100209),(1756,34288008375),(1757,4257882987718301721),(1759,33887213268),(1761,33885100197),(1765,34276195990),(1767,8248633055847050),(1773,3608518558708175368),(1780,14311925762056),(1784,15971962423431),(1799,66450668),(1815,3026854114932902867473),(1817,8988677133927586),(1819,34022746337),(1820,34291968225),(1834,17349178923208),(1838,34275423914),(1857,25953923232),(1911,16039743163012),(1915,32677140652),(1932,4295746323652600430),(1946,3428939870628241453),(1947,8811378329097365),(1992,2106899606564699736713),(1994,7931148401453188),(2015,4403828864796645421),(2044,17487962426038),(2047,31863167139),(2055,8880231461195840),(2083,8351777896352910),(2086,8390120394246725),(2087,20079520532996),(2088,19662509981209),(2089,17209723298955),(2090,1587452352362197524),(2091,25543392918),(2092,8319469927309884),(2093,17548607307414),(2094,4566173758381447842),(2095,4566173758384342178),(2096,66431692),(2097,62246545),(2098,32944540872),(2099,25543124622),(2100,151333),(2101,17418838718651),(2102,59087561),(2103,34288008379),(2104,15489718391438),(2105,16383207117454),(2106,8601641915870372),(2107,17411578092186),(2108,27836912270),(2109,30253355662),(2110,1206236493492571726492822),(2111,16383070510219),(2112,213845),(2113,13353362459780),(2114,7084723748284552),(2115,8425243860378778),(2116,59091664),(2117,16868134970027),(2118,8847113526539938),(2119,2125489689979423114394),(2120,2347050046295766572186),(2121,8914999502250635),(2122,21516594318),(2123,15489719176334),(2124,16864778488455),(2125,30249676976),(2126,16383207118025),(2127,17414535352517),(2128,8106174218062984),(2129,4205392174315573398),(2130,5174290599591316502),(2131,31333126341),(2132,66683005),(2133,211743),(2134,147217),(2135,20217227660815),(2136,7155734524663464994),(2137,27295045803),(2138,203557),(2139,187173),(2140,32805857940),(2141,32805065364),(2142,61182147),(2143,10703753898648108),(2144,1182643179598000991799344),(2145,16455825725612),(2146,201523),(2147,8952115276639382),(2148,199467),(2149,8425038900453512),(2150,16317309628629),(2151,28506688165),(2152,17349179200172),(2153,27432946341),(2154,66450645),(2155,201515),(2156,2310066204542041168075),(2157,2337664474165199592098),(2158,8918856801299117),(2159,156455),(2160,20287294825004),(2161,8989433856361634),(2162,4511954502486697114),(2163,8354875116201114),(2164,2328567203056293877914),(2165,16797136956052),(2166,203559),(2167,199463),(2168,17556546614943),(2169,15696548432516),(2170,4439367835568381575),(2171,34022746317),(2172,16387093897863),(2173,199475),(2174,66450676),(2175,15966583984263),(2176,34022742757),(2177,1016014860795746200593),(2178,8989294401258658),(2179,20287294824976),(2180,31870799048),(2181,30256766665),(2182,66447547),(2183,34291178679),(2184,34021161115),(2185,32808217236),(2186,1443336614530523662),(2187,30256767177),(2188,13287999749782),(2189,34288008315),(2190,20493313791503),(2191,17549419692191),(2192,30655221957),(2193,21448947428376),(2194,34021172956),(2195,566865534806481813436712090),(2196,25950240921),(2197,4241209039393228961),(2198,6838367111687812),(2199,9856648229432337),(2200,34291969214),(2201,33999107220),(2202,33999107225),(2203,5590769657777778198),(2204,8918858143471788),(2205,8989020060222626),(2206,7444104398663094806),(2207,34006188180),(2208,16865848279194),(2209,7931630646825108),(2210,8989225404431522),(2211,30256759449),(2212,14041896522889),(2213,34291942071),(2214,29039083673),(2215,25869826420249),(2216,95927),(2217,99003),(2218,34022742221),(2219,17347418055212),(2220,32797451427),(2221,34136425004),(2222,4602588754026788514),(2223,34290130107),(2224,13245351411626040),(2225,34016178336),(2226,34021169307),(2227,8918925657080994),(2228,25543126158),(2229,8881056097813076),(2230,16248049867460),(2231,15489718126728),(2232,30252831392),(2233,4402949244878872597),(2234,8670227180917398),(2235,13353360106118),(2236,8601232952322093),(2237,5588619561984085017),(2238,34016174281),(2239,16864779538629),(2240,20217633197574),(2241,34291965118),(2242,34291178707),(2243,23932512403),(2244,29577003156),(2245,34007760532),(2246,17281401581716),(2247,1034821363151666421764),(2248,59089056),(2249,17350253728940),(2250,34016174240),(2251,16383207119558),(2252,16863704746628),(2253,1071787896534284404744),(2254,19670831480345),(2255,29167271566),(2256,6836922120737924),(2257,11757019469455886),(2258,14183645927050),(2259,2092772303757417033),(2260,17350255036565),(2261,8916930101606060),(2262,11757088458445326),(2263,1425851497592925201),(2264,2272450906523683067012),(2265,8918513877615778),(2266,16315023724741),(2267,66431689),(2268,7191378926837897),(2269,10068163423644689),(2270,7568867561991580686),(2271,2180830838716248724680),(2272,17350252153044),(2273,17350252669128),(2274,2051559162478464947866),(2275,187241),(2276,2309849960703174189188),(2277,30248877718),(2278,7613663612571753),(2279,7613663596827205),(2280,2309849960703166842925),(2281,8353081678959748),(2282,59093185),(2283,612804715951486085588665498),(2284,14041767813252),(2285,1206513730503195102030862),(2286,34290105531),(2287,66443451),(2288,7047339143139972),(2289,17211460253338),(2290,25543392910),(2291,34275423922),(2292,59093200),(2293,4367909821669803170),(2294,66976500),(2295,34291942078),(2296,23380213668420),(2297,8530729728574626),(2298,33612203679),(2299,7085412149957769),(2300,31186575524),(2301,4511354510035203152),(2302,605631542721451687497252506),(2303,23380213668425),(2304,3357089383805907999),(2305,25953136816),(2306,8878989144785465),(2307,30255718603),(2308,15968868846728),(2309,17273598334602),(2310,34283550381),(2311,5992634739876397),(2312,34291942075),(2313,66441957),(2314,159513),(2315,17484857008172),(2316,3500820990655270020),(2317,997784500822728020500),(2318,1931366740956192739392),(2319,49114797),(2320,156459),(2321,17205822315162),(2322,17484859633248),(2323,9857680237408788),(2324,17475986571806),(2325,17484859621430),(2326,52765673988),(2327,14321487285439),(2328,66974903),(2329,8213862748890262),(2330,28509049029),(2331,30252810385),(2332,7588184402096852036),(2333,34157436944),(2334,34288015038),(2335,15489719147655),(2336,17484849659920),(2337,34131198488),(2338,11759150178277902),(2339,8424486197076111),(2340,185097),(2341,529875341137305143610372),(2342,34022726317),(2343,25953919121),(2344,29569924756),(2345,25543392915),(2346,10315903189158404),(2347,8314523726673965),(2348,13081841319566),(2349,8847524773337796),(2350,185125),(2351,8878989144768023),(2352,8987851014896802),(2353,4602061611485199522),(2354,8354456611145864),(2355,3500503231390880388),(2356,31602362568),(2357,16314218419850),(2358,17349177596067),(2359,16936996032198),(2360,10386271933336068),(2361,2338025255404732766882),(2362,34279881915),(2363,1894190812847936004),(2364,12673878489058825),(2365,17556679805061),(2366,66968763),(2367,49903267),(2368,8175853869495859),(2369,50691248),(2370,19253279076884),(2371,25953923245),(2372,50691245),(2373,8316592178887725),(2374,17556679805063),(2375,59091601),(2376,66976492),(2377,99006),(2378,14252095660689),(2379,19662508932622),(2380,16655125669525),(2381,1197068967218923353506978),(2382,34022738637),(2383,8174891812573229),(2384,188199),(2385,4404040660652468370),(2386,31333140553),(2387,50691232),(2388,31863166629),(2389,31326309001),(2390,31328406153),(2391,2199205067248520760457),(2392,39220169220),(2393,39220169225),(2394,66699389),(2395,5992353016863269),(2396,34274629279),(2397,2021310365301481487),(2398,30112545334),(2399,14389802781321),(2400,5282166917628467244),(2401,20079520533001),(2402,7258857692533897),(2403,185127),(2404,10387100467251272),(2405,2021314014958603782),(2406,20969110380553),(2407,17484853329950),(2408,66699456),(2409,17347406264432),(2410,33067462294),(2411,39487557126),(2412,39487557135),(2413,34150121584),(2414,14177456430726),(2415,32936923333),(2416,27425588880),(2417,27431622800),(2418,8178677567555720),(2419,18973426985476),(2420,34291942047),(2421,8989433047385250),(2422,17274131786894),(2423,39219120644),(2424,9716665983969796),(2425,13491067975685),(2426,6561154026619312172),(2427,2198934745580054323342),(2428,11839113594957),(2429,16386965430833),(2430,17347424125024),(2431,16317982808109),(2432,30253596825),(2433,8213655246444741),(2434,5840507096467247620),(2435,16040144767620),(2436,8246431608559242),(2437,2021522502998576655),(2438,17415879105211),(2439,17557482746015),(2440,59093151),(2441,16385488820878),(2442,25952346271)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34676,get4 s34676 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34676 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x740925b0b7806603e4147024823a267963a063925a30581460d860c302784fa141963e36c9b6e1209dad78fc8a28cca2262a55e0f3478d6a77cd24287798fd768cd2a35aa58e857528b025928a8e45d870f7813202a87b5760c09e13e850658f8db26db9dae121848a1169bb27809d6f75d9cfb34a88fe01b8cda93b98fe36fa5912afc0762af409f58f9d520279ba61219e0d027e0c2761963e754809e2379df2768865a1919cfa7629d8201982de144824e75f845a75b80ae78f60c358f9d521209e0d1bbc24e1bb5df358f9d52762851275f848a3c99d95027d63e7549df26e99e0e122845a1209d9675b9d868309d8e0278f26768409f0288d1222a8aba027864673e9d8201982de093a5e21bb9081830de0e58f9d521229d961169d6e77c9ba602b8482761806e23f8f26768865a1919cfa76082de0939e3f03e86ee4145df377c9e0f75f85127625df358f8486754471322280762b0871177acd2a02ca59576cc92a766c29204a5c8700582716dbdd5275a85067565b3f15a92b1648c096229a176879529f4a7963f145a56d4a7dd9a13f9e0542bc1362a550979169245422ccd2347890235a8efb49190ce9774d6378b88fe7864c8778f963e78b48c30ac9df23cb9e350accf223c79de904bc12e0ac929e13da41d1c4d0ae09f442323781290acc12e75f9d521429d8904bc4ee5b68092341818e0cc812e0ac9d8e64ca1e50acc12e13b96da0248d060639d8a0cc8422196a2660d882b2381442304b9da213b809206381427219d7e0cc96da341a5c69708422760864273ea2666cf8ac238194b236381ee6e9846216844237688ce26479922053833234184ee02485fa1c48e063278d928478be6305835e73e9b6e1998ac210847130cca2661938f22761412f04b865a193871213d9dca3c89da91c4ddda3c89e0d04bc4ee024818e0cc96da341a266381812e0d882b33059b7d04bd6da13b8d06024818e0cca2663818d8e3648d7a32a9b3e58e812e76d84f677e412f0cca266050812e01282b21c484f67409c9277386367769e0e2b094b207b9bb2125a6351c4dc8a73f9dc67729da601d8ac218d9dae76a88c244084d21c287661c4876e18c9db21f49781230e1da422878209f9d720b784626ea42b30cc85fa0ac9cfe7728ce24118ac21d79dae19984231dc876e1be96ed0acc12e13d9d027838e9e33888660f780760938ac209e94b24209096864a1f61ed8c8646784d218282b21088efa230888a2af872a2da80e228d8d6224391a244e8f221a856db5b6a0c276684f678160c314484fa7625b6f73e9b3e768904658e9d8d5b6dd7e770850676b50472b0807641156d740597d95b3c3ba98056bf2e08a6a903a1395acc07e04a569b1e486d64308c4d274c8b628789d1587da6a698867a67455b33968e7e6db552b1e687a65bd461f3d2861d042c10a8bb4b973088eda0a68aee2e5a0c1523cc1a37c89554e1c7468e25383391819f91e819d438cb6a3b0a34d17dc5f65ac8eba04da65d3aee3de5b68b1e5af96d63ae95b2987a5793aec5f65ac952a5b3948e5b6a3de1b78efe3c196be5b58f462cd8b2a30893824e1a1fa3e5a36682ea1ca5878eba5a6a4021d9884321090e282861cb3088336872a3bd5b3e3de5b68b1e5af96d695396ce0f090e9997d01a5b3665b03ba25e20f8205995cf4686a56db5b6a57b5b3a54f17da65553ccc223d1815a53c8f955b6d6be5b585f65ac93824e18fee5b68f469758fc18f7d6da17d8fee5ac4da336889715afc5f640096b117dd6be5b585f695e56bf17da6625b345f75af85f652356bf99a95b2996952a8f7a54e5b6a65e42e90a25af665f8ce87c65a656bf996952a99796ce30283c622f96be99a95b20a8a25e1b385e621866731a7859683c654f1f8a3df99c96d68f796da3faa54e5b3667395ea54f0f1a54d99bc3c64a1666b0e987de95366672c8a621998cfea38696d9996e65a997cfea3ff96da38696d5996c1365b3665740696b1994c3f20fa86b563cccce63c5f670d08f5e1ff875948de1de864a15e31e92356fedf6623f9bf97acc8fe7ac529f75f9dae13f9d55429ccee37d4fd320381e23f48bda2f889fe2d08399214cffe42947c318587c24a7874e1528851057e166366815e13a434712f84ba104843e0d142bb0ed82b91d8c3f20fb87610c2c30a126830d0e3c32a0e3664f4009441992c5b64c059570a399556aecbfa6ae64031e4a401991c32a4cd9332841664386c8be5054c1520ca81e50a4c29222857033229701246c91a03288d998fcb6e913594703b90a9469c2663af9946469629b8a6a0b28148e4e815629b816a06639ea06d61dc23208483894a6d87655d929a7c458777999e9a13e9e4d0aec2ba1bfa29a69b8b1e61d663b0a39a6e121865d0cfc33e0e266373cb8f2281a663321fa33553bd4ee7af8cda7ac54ef33a8cde821415b3d18c220ca8c460ea90ea2c48b1e2c88fc2056a12953acdc236d966952cd4ea52c94ed98bc6fa21854eb3fe94e9) (ReplayFast.packedGroup 6 0x3afa2c22524dd358f907a509934637494314c7d0164c0988e50c52f70da931e4bd86de0bb8052011933e0f481e606886ea7235653037a399593d016510563f406836958dc1a288a507b41e836a3f6901a50c559f1b4a25d41ed07a0da94263fb9449509d0160da507b0da907a405940541ec36a41e94263028f4661a8f95509d016993507b41e93cb203a6668e5507b04d82ee41e90164c9507b509a0a242e90be428907a4f290164c053cb28793c9509d0164d154233fb9002513537b0a69ad9374cb82988436b4f9836a4b9886e32b8cb632e8ca6325937a4ff988e85e93ba0f0a51e91b8dd2785541f309865a627537b0da92e635993ba6238fd90dac2ee4f9941e50881364c5942631088763018aae3d18be60c78a2a00d804699181a20a891b20da93ba42e90be836921a47593c2256a48a71ca3b63978ebe3c298ce4de559b2dd98c9509cffa4fa54233f693e5507d3e63f993f1506c3220a89a251acc3221ac54171f8a50d4fec7e22154ac72818ac52bfc2a22bf4ac72fe8a9e21f8b5665a91b6479897e3dd8ac54f2c2a2068a6594cecc3a302833658d42ef0bb93ca405941d4c6c33620442ef0bb931a508933a506937f30e90394cec2ee4c6942290895994c6d6520bb83c630287ce59342ef58f94223ff8fd650694260bb83ae4ce42ef58f942221b8ae65058ec232d8c0a0f1959e4df82ae30d8ef2016863204d931a22f86da4fe82ee09986fa548563f58f8e1a509563f3f9941d567d63e506965e5679421597d63e594cffe506563f1b9963d593cfd6509563f0f1a2ad567e296566cfea509529f4a79b6d547cbd22f18b4938bcd7e3378dca85ba58538ad50658481a25fa4c7b38a8c7a38b551b1e4973518ec63a5e78ffe5e4536f0a8936d520cc06316547f873a1a14d8c57e21552b73a99ff23b8523f0f68d3248f4f8b3d18f89225c94e25188963b151ab2f9898e8e4461f3b3861d047c3b204751a721f9c5d3aec56e15aa3c9227e0d263f47c31b987c10bdd3620bd889e3fb80e63ae966a8d3489f4d882f63ae96522e09682405a3aa03942f73aea2b64d89dce4d892860bd8b6a3ae81363028c6628091aa227966e5998a722999482597968203b887e2fc8ffa35991ea4ad9686469a335227cfee0398fd63f9964e0bd936204d8c0a31991aa4a188de3ae963e51fa33259f966203ba136299a13e597887e6ed889e1288f2e78551ab3ae95190bdceba4d881360bd91aa546d51e3f995190bdd3623028a0228782f631951ab566959e03991aa3f9964e51f51ab4d8959a0bd928622d8b6a3ae948259ba46e5a0965e3fe8d662b4895a21f8bf25a1810245782663af8db246a559f3aea2b50bdceba4d883c60f082f6039559b3ae936246c959a0ea83c689c51b303b8b6a0a891b23cb9619566ceba8ae959e3f995998aed3623028c622c88eba8e587de8ad80e589cc0e63fb959d597ceba597490b2fc89092e8e2c62c887de8e54b9f2e790662e8a37553cc19288a5133179a1353aeceba53c9131586c1a228788b60a8961a89758b30a887533138752897566b2e0a3a9593d3620f3963e62c489f778a2fe2278cf623054f317994f158acb1e3f054f34d883c658f88614dbcb6e03b91b13aee39e3d193623018eba49483c22c7a46e89c92b13aed3623ae93679888b1253c4ebb4d881364058eba59393664db951a51f959a03b90aa58a87fa8ae564f4d88c064d8964e88596613aed0164d8a472566a47a593a0da51f9016596895a4d8813654682a24db93663d18c3a284a3b62ca8f0a8d58b963ae966991ec1a251f6473405a47251f81a25666473405947e2da901667d85f65668ef294b82ae2e741032d5887e28188b6040642f24d8a95907c3be218567703b9c21198c48a198536359d936187bcf4a87b9ded8abc7d221656778aba39e4069675900e16e10062af8ab9676404967d8f7e47247458f301b98f159de2ae59d9672405a39f38680e566ac04601682d266a638b0a392258abcffe3dba2ae59c490b21f89098dac32282a565f5978fe6596634f5948fe6593633359b8fe659a5dcf0f180e50b2c3aa0b25d830c892b958fdd8258f5133039900244c5d831be80e68ad86fa0399dce3019d828988f463c18fca3e58d8e40593664dba36687e536390b90124d861770f0a3210b8c0ee0b860c30ea8811760dd82773c6fa03990164069671760c6fa77380e64058fee7605dcf58f86fa03990163fb96821be8f461fea1aa59a86ea1c080e64db93663aedc723b38ebe3d18c063e5a5d64ac951a3ae962a2c78b3e3c1a0a242a925282f90b642e80de51f965a840921a03ba3e2633a39e5935d83566880e5a054a3237a36a528563f58f86fa40080e558fc6fa0399133405967d184cd8e8c9401f0f784d24409132858801e184563b2679ddd027d63e0278db26db414733da241027e0c2760809e13e850613b9dfa76b9dda121848a1169bb27809d7634a80ae0519dfe240a4f2490924e877905e10c867a7738642)) (q (ReplayFast.packedGroup 6 0x1a80ae4b6966159fc0962aa963a2679a4251e8f2669656432aa86aa692809634a8e7a35a88de3c9964269656675998aaa59b56232aa962259bccea3379a321aa9a49588d62243990ce599c40601c9663635963f0d5991d588da2a19f8aaa588a1f6432963e8c084326908c6e101807a01a9a32956983158fcaaa00080ae101a5de60c8cea690a55a68c562368a867e4249a2a19f8c7e5889a161828016109562368a867e0fc842602c80ae6249832576c07e2ab8ab6050a4cd56eca8a5329a39559d56266f850665d556314584fe692546363a82de611545f63782de60e4b172c48b15295c1f225e8a55516cd321e0a54238954571bb905141bc9be1e090f241b81a5513d6d65d854372928a525ea540f2aa9b2518ec63a5038fea50d543b82e895550dcfd65e354235088a4228e94cd508d4c629497a5503cfee18e53df5d28a3652e4607439a18a18153b343391df01a83f9464c40240ea0451cfc7421cf4a574d388f646491de29553af4eb9fde39d9fe54ebce523979fd94e8c0ee718539b23f9c694e5c8fe22153933318d1e459a38e35a47db3d787d94e3c06e93b537f01ca45944cc07a44c535b2dca509411cce241141032fc8101020cb76020534f336a609013c052013533f8db96a1006c4fa006512b14b91291bfc6fe8e24abf3388abd4bdc2ce4bd533b6258059058c1628d2532f6298059115e652115498716f8985112c6ea112531f5159561013c04e849530f2fca4350dec1060de52f704495b92ffcbfe8a14fdf1e88fdd0a6c29a6954f6312b830212c445311486c518bcf6218b52ef20b85c94b6c2de03e513333aa4aa100503b337a09d3f6ca8a6228a913f4ce5617d4a0b28294e5374d45a51895862909565321ccde9614ad378c8ad23968e6678b4ad37708e4e76f47e733792011f0c072480436744685c90bbe0b62d1a1e10aece463f442b31039631016cdd20ac805a2b482b90acc05a32b8cb632e8ca632593fe50c405b04d8ad232d8c965668ee2016933a3d783c630e87e60d98ca61f08f1266a8b820ac817605e986a85e935a1be8c850acc0461f9836601481e6016933a3d78cb63298ad2325959a3b883c61f08f1230e99aa2e082ee85ea4760ac92f5374cad2016963e37493ea4f7933e4ce4dd358f8ad297e8ad2016933a3d794212e8c036014a5f12b4c05a2b48dd29088ba20f2c3ca50c4dd32b48ba250394312e8cfda2b4d37e01643cf2c792b10f2d01a4f9405b01683ca4e390164ea43cb1f9836601682ee01480464ea8ba20998dd24e4a17a2da8a1a35992ee0f381e64b681a258883ca72643cf4e48b6a22d93aa0f3913291b939a2b49395374c05a4ea966a3f64ba301693aa3f6805a4ea87e60bb886e309939a30281368ea83c64c38b82319939285e8a023599e1646c887e4b6817a4e543cb0f2930d1f9c05a40e8dd24e88ba2302a3ea1f9938e4cb8f464c7532f016903a1f9938e3fb93b11f9cba20168dd240e93a20ea8c0a0ca8c462ab87e540ecdd22e88c464cb903a50d934e0e98fd688f94394d3d32e3748ba2311903a97e442b0ea84294cbcba2999932d4d2cffa4f9533f3d793354cbcba24cb87fe8e5532f2e88342513932e0eaa2324fa93373f593f14cbcba20d0944e508531f40093ad374cdd22e8507b3bc82aa47e4dd33128cae32d8cba3298c964ff901a4f98fea3ff805a37493ae97493b1374cfea3ff8c464c78c4a97482b92e8cba24cf805a4cb907a4cf8dd24d3a42240693352e8c05a4cb8c3a2e8903a4d24ba32e890024cd4ba330e805a4cb8c0a0f1903a1f38ba1513cc3a21d8aae30195d9509c1a2733541313b81bd4bbc05a4bb531f40e944d4bbccae32d8cba3298c964ff93a944cc3ce4a1436b3f59411016c05a0da8fda230c2ba50c436b016836a3f6837350c8fea38694490aeccae32d8cba3298c960ae405b0da8cb63258c0a0f1959a22fa17a0168ee21be88c1016c36a0f18c0a22f837201691323cb86fa0d982ee21b8036014804662f9de2079812a7239bae06888fe4bb51330da83c630288be85e82b278d9132780870a18fa28277596f21c7985e76542b30f186fa0ac42bb3ff93fe510405b0da805a1f482b9016c70a0168cb618c83b61bfa63a89452f70689c9d41ecffe4d24dd33fa933d2eac6fa84d4ba34d38fd64d24b8b7d09f1a1429e551f9c3ae2e898810dcc36a0dc83871be91310dcc3724cf90124d143730da83726e58b461f983a63f38eba21743730da86fa1f58c460dca18e0e98b8a0e19d052e2c3a61f7a3c90dcc36a0e98b221f7a0ad0dad63e41e836a0bb94264c781ea37483663fb83724bd8b8a50e437306883724318fee0c8879230b886e21c8b8259783ba405944a4c98f0a2dc90aa0a8945e03782662508c262808a7650a940a2a78bf22568baa3cda3b5597cc0a22f531f58f907a4c78369509d63e41e836a0bb8dd24c7886e21c81a20dc90ba4868fee40585f650c944a3bc86d64008b8204d94424c98f462dc90aa87e80de) (ReplayFast.packedGroup 6 0x2f58bd22aa98d617580e620c87721da9a1a18d86521d79a5a3e09a4a15086aa5898ac268c40e7175860a6359a221719a0e00c99762f58bd22aa840e03985121db9a4a1aa9a3219c8636194875e6968ac25bb467368885d6182803265d840e039876e6358bd62f48b2e2c49a1a1b89a4212598320c482de452867254c46e33cb9a1919cc75e1919a59175c60a68885c6683803265d85d6692851219c9a1a20c840e039467363585d669285c66839a22144803265d8636685865269682f600c8d2265d45d7635803265d8aaa1aa9a3217586361949a164119a59175c03265d9a1a34998d600c99761758646685824e6868aaa1aa9a3201d98320b782724208f2e1bb9a4211999c9175da221719a0e68688322aa86aa68c860a6358b2e2c49a5a4788ac255185d60c4460b635803265d8bd22aa8b2e2ec8b1220586fa686860a1919a5a45391e219c9a322b085d60c48f9255f45d700c85d665d467300c99761919a5a68885c66838ab22aa8ab64a386aa25d899e6929a3a1448cd63a28dd64979262454916a1de870a18c86721b851e36869a5a00c99760b79832175c496175514f696914b3de9a21182d8d618286fa686803265d82de60c8d271259549182d8d6685824e1be9a1a2058d26672867a1b8914a453a1de87d9086182a5ce31f800210c4d271be9a1a00c99761199549348caaa4119a32062928d2a6c40e0bd4a5f2cb8b125684a5b2aa8b262c4894a253899e4a345c7171983200c9976296865a6358066116848212299ca6869a4202b8d2a2979a3223f92da414a1de10c867a1919a15297c0ae00c997619698d60198aaa86788de19192da5159a15296da5a00c997629684826864a5b00c997612285d73c99a41171c032121997500cd6621719a1a00c8a5a62480721759a4259b90ca877a5b211d99c9296c0721759a4200c85c6686820a647830259f9a0e59b90de485807e576a3c20fa88de6728e92213ccd2206cd2a35a47872228a362af45d700c85c61299a19088d0da466888900cc22200c9a0e171849e686422360c9a424e39a4260c806a59b90de4858cd208885d66944223690822207a983201a966e436905e00c9a0e1e185c66868bd62cb881a62480aa03e991e0b5884e0f4856a0e6481b00c9a0e60c806a59b90ca8779665088d83201a966e436905e00c9a0e088938e60c45d734782a73978d69088c0f602a80ae624855e672403360c806a20684ee59b90ce446822268e81fa00c9a5239c85cd00cd8320889a3a07e806a59b90ce44690de48590da478905e20684ee6038a9a00c9a423a582a640685d500cd8320889a3a07e806a59b90da4178aaa34e8a5a5a183ea00c99ca02b80f623788f69839a31296d8320889a3a01a966e436919a2068aaa2c98b12692934e68c8cf602588aa0628b7d088d83201a966e433911a29788de4e38a5a088989207b881a13b85ce5b59a4234ea211088ca5e29688de1e189e20888a91296d832297938e2969a41297d83201a966e436905e59098921e182162978d2292398323499a51348e48e5a04a5f20684ee5d8478760c967e1e19a424e3983259f87866908cd2683806a59b90de48590da41796422979891088c2226474a5f3a48d6a34a8d1e5a899c91e1da0e3488785296ca5e694478701a966e432a1de1e18a5a694478701a966e436905e5909892275919a435916a20684ee278859267280ae03d81ea6478356635878656e976325d899e44c9a311e1c81a13b8ab22aa8d722499a322af9a5a3b88f6e688883a1e156d73a19a495a8c5926944d232378d21349c06a59b90ce44690ca877881a13b85e24bb99ca1629a29348ca5e6948d3a884881a0fd8545297c06a59b90ca8778a5b1719a1a178847a67249d72ec8b1231642a707e806a3348e96240964235a8a5a03d80fe2978d1e3498d222dc895a0a9906647489d559fc5da206566f20684ee0fe566715b855e69485e2672556334e968508fcbb22c4823d4e3caaa5994e1323f938d08fcc6208f8c59206d562384881a1719a1a127849a11a9a4260c99ca588c89e97755630bd9562688481b6839a2214282f5171d6226729a222069a0e20c850a552966e433911a59f85c55a1cab22ab8cee8f5567f683967e6249a2220c8592172968339b9a5159fc1ee11f983159bc81a6839a2214283fa0ff8e123379a49384caaa01e8e11552cf2e6904e131aa9a31206c5e66889622672855a68a881a2f58bd21d68b2e157839a6248b262f3856227f9a522ca998e384954a3e995ed552d54a1eb991e26f81a268e823e5304e1338496e9599c8de23f890268ca46a68e564302a81ee03d56232aa966e5889642159966659f867a6858ab219c8ab618c9a221c290d645a9681590d66659f867a6858ab219c8ab618c9a221c290d645a96425a0da0e20c850a1dd5643599964268c807a6249202694856a588567f59990ca8779622424842634c80b2694859662456434379216436905e2aa809659f9a3a5909a42956a60e60c88de))) (q (q (ReplayFast.packedGroup 6 0x5909e7a03e613f4bba12715f9eed82dde667a39e8272981ee01b967202a905b447905a03c82de74383567565ff37398e2e7385e3701aa0468019f9a7358cde20f9e3579edf8a0b79dae0d59d29798c402791d0ce446967178dc1ee8c75e3315d91e1785ccea01e80ae23da4e249a5deb2409e0d778d242491a1de463842e0008881775ca2e3ea5dcf163963d75fd8f228b8f7d754e1aa4a35d073348d2a2139242491a1de433842e727c0028275c9b01b8cce590a4923ea5c6743792163df5a4725e9131291ca4650dca3e50d5917308a3be5824a0b28294dd5f4c2c201757af178a54264e567307b85cd3dfce4e3df54c748d90ca1004a472918a3a6914a475378a465314d37340a24102ecd3602e842d595c4ee06355d73019b2931acb8231a55c764597ae28c97c5565ca32536551b01fa3911ebd5d636d95e91e5c7961eb951a5e6479757996121e595c51ebc7a21eb96f54d7d5965ff935e5f45597719967236d965547fcc3647f90b64739595723c4ee8358f9a9059299722c09e78149c701f89c5719cdba37097cd55bc4ee71a9c65114cf0e114556b55b958e370956955bcdba36f956d71adc6a36e8dbe5d75c6b5e58dc25d65c673809d45717d74a21f9759629c6466295bb73619baf02b9b9734c842e9508e216e2cbe23f0557340590025ff52af55ca3de4ab5b83377a0ba8f9a5c96ded01651d5b6f4059499487c6d64875b173af9b156d7c5b616e950548fd23e43d5b578f98a768fb88956c9ccea1015393393939164ecd32389496f61a896d64bcd4a64e4a5701b8a554e5ccce4e5563b15f992d40dc06a40d534f01b934d37bc09658e434737b83455cbcdee5cb54a325d94a1425c072425507b2dc9079506ca125065adb3349de9696e1ee3e35a573d9a1c9438ca06438536f287936d5b7c9be5164edf40095011d8e3421d8489b3b7889956ec87221d9625111d5ba8a242cf0b384461b0514b1e696dd41fd07e0bd440b29384091d8c3421fd876245257f32aaa19a874500720590065fb900a5fc5a5327c8059692c3ea0fb8599690e1ce37e41b301681b168ecbbe8885a3320fa00168ac96a2a2514f300914d638ca668cb41df077a47d37bc3ea0f984a9378cdee378543b63896a290694392e4cc1a3d1a53a3e58f92376a1c62e458e33b398e10e5cd02251411b04684b10aec80e0aea4a601689510aec80e0ae81e22d18395689c31a3f05a234ac8dde89d5a1b08d8941685c98e2688be5683da0e77655771519575683c83e76b59ef391805a71959cb7e29f9619f9ed966ac5da0bd571b0a285f55c1defa39d9efd286d5ca1e395b5285ca165ca8a165c18a162869719663e29e12c5603287976553ac4b258084b9523cbc22c792914d7cdbe0bd51db2f68bde911518339f9e1d31aca6a31a507f53a8dbe5fd46e71b9935d2dbda662a349d32ed8bda3e4490f52382f5081ca4e2db80ee068936e3978a4e22d89d247491da460907e2438e920815977804850e7a0562727f8059202c962391880a8af500f95c9f65401e2d640390065df557f589957d65acc0a0ea8c6546cca1e46c588f309988b267a1112e2cb8a62384fe622588f6239e9164ecfbe647cea63c458d708d9d59632c0ae34aa49562fdc0613f9be962dcb1a2c78d59629cf521d758970ef9893124886131bcc6e31c8e25623cb8a13d9e71622df4213c9f9d620d87a62084fe1429d7d620dd5613d9d5161edd5a76284f276b586b21c887627b805955dc2f64a6d29a55d986a13d8512797586b79e850679155774a6957614599ed4dac6224da560b05295c3617a4163e555af5a595ae57087aa582583b123886160cc14a13a582b01e980f33a92015e9d7a67a09f2e13c9f895e9d7a67c3850a79257a713f84f67984ecb3048f4a3b28f91241cc2e241579305298b5254c1ca25457633018b168b1530f256930d5b5de2e78688f27884c8b322a3815b2c4d60bd56a338f8f068af43cf0f3a2c55a7d65e2a2502319799660d8803e408431b2f68fba27f430727b89f238381920c68fad045c70604583055a1ce5639c9dc15a0cb2a8fe53570caa3424d5993959fe3668b3a1f959bd6660039c9607b9db9599d66607d81fa6e256676ea81f2722499b121899a5994d8b03c8d8a1785667867848a253566332296c958fc05a9308e49006c4fa07b801a91085cd1cadc366fc872a70656273fe957956ecf563d69c6693155a37138f767114dd30b78dd1552cffa5d648db35388d9515e5027fd538f2ee8c614b6c7921e6969d498cd0693251e3151929a0bd515361e8059453ca66258a37d452c7f607550934248e5a3a29b5d424db7a39c9b55410d79a3f59795375ccf69814d2702c9041335ccd66d94d236419b822b09b45335db823c99ae12abce6e20f877b17d86da553477719e85f514bc52e0bd46e33dd8dc919cc3ee2ac8aae3668d0632f44df13782f5182c83a1dd45d78349829171cd32424441b2f4a309039c41a0bd403358f9a221719a0e00c9976) (ReplayFast.packedGroup 6 0x1eec57635f8722790468f0bd9e6289091e201a850e6c29b028118cea15d9efe178a222439918e22088e623e85e243b917606482f6052857e1c8a51635e895e385882e13aa35a1c291d21ef87ba0ab868e41952670628061493c4ee89091e24939e9a7a38d7e3368dce495904a877912617896727908576729524f13ba242478806a46490ca43790ce877904a44685e259ca18e2958e1f15d9efd295ccde52140634788a5601882f6387a29a3be9f9e7999fa67ea9fa2240806a3378f7e491924e463905e4d39f9a02581be07a98ca03da13e02a857672f4efb8a69e623be9e9a7a59e9235f8cc634789023ea92428779212178a13e15d9ca626f8e253bec06a143a05681889023348efa3ea4e1f4788e1e7999faa88a9fa6337806a7e881be0259f9a23f905b3be8f7d387c2f64789e623879e964169ca638b9e8e02598d606f509723788a5416de9a7a58cc608581be0259e8e23f8faa490a1de178857684f4e1f0bd91e2143a0623879ce238ba046025a23206f4e2f23f9c99387ccd2143821606f808e0259d4681188fe4258fa9018ca5647884ee38ba242387905a81ba05a7a78c8607e8061416e24213b905a499a25213b937e815a0622408cd240da4ba3ea537f13b8cde32190de48585767be9ef62408f7d387ca5613b8e2e0378e1e10784b138bde667e99faa7e893ae3378e2e3218f764379fae4858f7e23788fe96f9f99387c4ee2958e1e499a0667399e9e40d80aa07b806a4369e0a417823603d88de23f81820d58a968129f2a5925267890937e7a69ce2818967249990354dfe24235f937e7a59ca63479672445911a48492323888fd6459537f8908cde32190de433921644696727379cea3df88de23fa5be7354e1f478a2ae89084ee295937e387a062334903643792163ea8f1e23788fe81ca5be811537f89491e1387c4ee4788c86433911a4bb9e328494a57478937e2958e1e0bd9e367e79fa67ea8e5635f96de1c89cbd78dd37e2958e1e0bd80ae8909e6217890f2417a16e1438d7e7a496de78d9ca585be0567a681fa01a80f6791c8de23d81468115e3785b82f5387c0ae13b9e367e79e667e99faa395806a3218d7e3378e2e34c90ca43690de484919a417904a4d3a5ea7e6814623780f62848fd63875e3702ba242416a06e8169e9e07e806a32190da466905e4d380f681288de051505b17890e687790ce44585ce07e9e92321a055295d37e03791e24169f9e7999a767e99faa7b68d4678d84ee15d9cbe7918a567e65e3701a9f9e32190da466905e4d39f9a05188de15d9cbe02a81f203d505b4df91e278d82f684f857635182f60c580de4789e4611e9059791d86a0528cf60258146879a28606fa0e62aa8242058a28978de2424df84ee8669e4678da06e7a7847a8ad5e3713b817611e9e358aec1fa07b9cd978de2424df91e256a9e368ad81468159ce283981fa3fc55ab7299e827a481f220f95aa52e62b789091e201a9e363378c8605190da237905e5909cce736883e07ea31d866d1e2866a2af15d9f01866d37e47884ee89085767909efe7bd806a3378e2e07e90028c7616f35fa2ad798e06e1439e9d4dfde6237b91e285ba19a7999f9a7eaa2b672f8782439a22a06f808e4df9d298ade19a7e99faa35f8e520bda2af478872334c857e1788722945629f26e97ad8a2c35a0d38be58a1c3ee846a415866e24237ba19a8a19ce281b9e9a811806a60362870bd850e7a79ca635f8d3217881ee43da1de45e91163888fee174619b478814a08581be009808e88889ba079a19a24ca6222a362230bd91e2888a06e17890f645e8c7a15f8fa694562231439e9e35f97ad866ca86079815230283aa0d8616f02b8dee13ba16e7999faa01a9192432a1de49a616f13ba19a3a184ee866a16e8889ce67a7967201a9266464622317890e687790ce4458c8659c9ca5866e06e7a685e201aa0d2464616f13ba16e7a39e9e3368d7e34c85e285ed0e643da1de48c917a4458dcb3728e223f885c985bc4ee478806a46490ca433a1de44685e24bb857e80d5e6379882f684f8dee478847a15d905a7e99f8a15ca516215882a6459c69416e24285b9e8e7299e8201b905985bc2f6888a1c984fe19a79060b70ea8639798c4ee84f9e627b69efe7c08e5a7915e6337b91e211e9e627999e9a7a78e5a82d5e633518dee01a9192437904a78d9f9a72f9fa67ea8cea39486e233c80aa37b9f9a952a16d78de24278d9e6215ca179720c35672062730b7a5cd84fd1e284fa25315d9e4184fc4ee37b91e201a9192433911a78c9eda7bf9f02396a13d890ce8639ba06d88fe2ce707505b02a81ee20f905a174623308d9e0588ac23676b622301a82f607b850e804a04620f8cea87ec5d2447a1ef85a8405878dd460d59e05872dcbe1439ce1866deda1439efd863dcd672f9ce67388cea5215e477b69e427bf9cae7918c8585edcd672f9cd27fcc40249992ed1b8dfa67ea9fae35f86e173adce27fc8f7673a616f10090da417806a)) (q (ReplayFast.packedGroup 6 0x493903a000800601c885e3cb8a561738476445968e7334a5707d9c82724485f80b9cde750882e07d83562174a2f8148f2e11da0091a2c47e337857249391d1066c07e89091e2082819a81ba05a15d9f021c1a04a955a0661a28293082807e0a4470725e9a4653788de292a3c204d97cd066c07e478986a082a24278c819a95587068189efe74188de0a447073378d7e955950a02f820a05283ee1c8903a0008072180857e1c181e626e8e2649c9212876911649a92ee7bb470707882525329d16750868b2379d05180e05274f902e3c7a05d066c19a8118402433911a4bb83ff15fa031066c57e06641a7337840225e8fe27bd40bb020a2420189c3e7119c4a02e9b9207d89be173911e445a16a41a903a000800606940bb018a2427119c4a02e9e326f743db23c9a4502eccde34c87220ff40830208efa02089a2263a24201891e218084ee0c587066f280ba0f6847e7a584763cb9e810f6d99605285aa1cfa4168a29d5902ed1e213b99967a6899e7a38cda2198d7e6669992268897615f85769459e423e9882e29583da34c8e227a5927249ba1da85892323ca8f163c785c602e8dc61a1868a3dc920d1c1c31613b89a2263899e89091e205283ee1439b06711a04601f822e01e8cea1c1917621380c615ca10694591aa3e9882e9058f5e5e68476215484f872920284f470747884ee1439b0608b807e267a04626889760fb80be15f8576945a13e3e9882e295a06221388de8f0870612b484f33a807a2208a2e21347070c082fe1c193e649e4a5715f80be08b807e0fb89368f084a604d93622a493e65e6a10693a9b61180ce1602043672959256497a1de85a840240e9ef20009269020e24201891e2180a06e7a79e62712807e08b8ff2739836681991327c0a5b243990ce02051330319db28128402433911a1df857280d4ff30188602712822e478807e7989e9e89085767c08c86237893624aa0668128ff2213436737ba04a12984020d9a015180c062180823608b9bb1180c0624788602449c2f606f807e412dbca1439c45180e24201884ee1809e9a6f2904a72991267a58f2e7a08476790878298590e64009232459512711f9e42985883e1299e81412c6027a68d7e13ba2424788dcb15d9e4234c857e7a28fa64bb8e2245e9125180c4ee89080624788602372934e4129ce27bfa0621e08f1e6b690e6781a07223790ce0d5a5be9799191412d50a3378722020c40240e8072412913224a964a2a580820d59285542cd1e34c9ef94d3d1e213b8dca4d39c46521e0623cb8476804537f0c09e054d3c18213b8cde15c924e100903a01c913241280c676c485f21794b9493d0ce1c8911a34792ee80b504b6e683566ec4dcb37b8dca412924e738a046499c7828348401493cd3237b8cde1c891d3100903a44ce5e642bc35677e504b6f79ef210090ce44685ca20f84a67ba4dcb37b847e70e8402433911a4bb857270d460313ba2424788dca78c9efe15fa0323e992ee447911685aa1da484926a1809c9d0d9d0ce20f8365372d1e2018818213ba24235f8cde15d857e066887a3728d321c8903a000a17a49a419b33781993fce4ba1004fe334c8721372def26f7892a0a4c2928f04c8702f87bf42b8129066c19a34c8722100903a80980024bba1be49a472335f90ca43790ce484904a4468dc9066def27fc9eed018c062066872205e89767999fa67ea9f9e3958d7e1ef8fe23219fa53f8dfa67ea9f9e3959cbe07c868d1c8c0621c88efb7988e1706282f51c8c06205e819a3859e927a68d7e4788062890818a0bd8efa3f89e425b787227294fe389091e211e857656a4e17018817a0668062890818a0bd850e81581fa478868e15d857e7bfa516178882e883468f87292223fc419b0188976267868e7999fa67ea9f9a337819a7e888fe75f419b1a380627ea89767999fa635f8e521ef8e1672f8cde01a819a4809ed9066c68e88a806226389a21a389767999fa67ea8d7e39487be385917672f899e7e6886635189767999fa67ea8d7e39487be13b9a7269d91e2052818664585729458fa606691323f8517721c962544ccc8e33c84ea7eba0de3dd95093f8c3ee8a18be610fa105066c0aa01a83d669c9a760529dae0d5a28a74aa4161d29f82093a56643292121ed819a31e4e177e98e52321cd7e47885761c89ed91efccde9608c851a3c06226789761ef8e160bd868e7988fe27a59e8e38b9ca53f8c50e872a06238ba045385c99e25d84ee493a0667a7a04a23f91311efe242018899e25d92660bd9e621a387be7a69e8e7298d7e33681ee3859e4234c85e243990f6877923245e91163718e223f885d1385de9a2679e8e336898e25d817a3519e9a35f99960bd8316478814a0fb85729458fa620b85d2445911a484923231e8dc626e8f760169ea233ca286111a28a21794c11efc2f6267806a143a1ca8118cea1ef895f4809efd1efc99e0bd850e8118cea07b82f601a91e215ca51620ba1f91a3c2f6798a24228091e21a39e9a) (ReplayFast.packedGroup 6 0x88f87d211085a217d84ba0648dca0379d81401c16e024a2420f98cfa12583c60e983b630783da3e3a5223e58eda3b38bd22f18f4e1c894321c895861c1a3e62e3a14649f85f637296765ee4dcb1c886da56146af00686ae00048bb40695711abe2421ab8ede04da0da05e818a0bd903a0248c1e0f988ba3e399163e58d0e8b3844212e949204a48bb105a2423be86ae3b78136836817a06282f640e8c1e0f988ba4a18c626838b1e3ca94ba5e5954e5d28fc211880ee3d58ee256848bb10681368368c3a05e818a0bd903a0248c1e0f9834e22e846204aa3c23ca80ca03085aa316898e83e48bb0d5817a06282f640e84ba4108dca22ea2893b7c17a06290060bd46af05e818a0bda2423578cfa401a0da04d86ae5bc8f8e9488eda196914e89983aa3b785b6553976e5d2936e57950436b1883e518954d1abc3e6890817a06282f633e9006836813a119849640e816e8508efa3278ca23508d3e43fa4c68af8bd22f6a416722a0da33e8c1e0d5988e867952226d8c5685186ae0968631401d006948a5a140ee64a4f9500702085b62174ff33fa96153f8c1760bd4f771bea41d3dcc8066dc4f2b2c68b1e35696793bed0423fb90026024edf5418e273fb94b928bcede52e429b0a6928d213df067bc8ac2745411f2c689fd041c82e68c401b006811e08b986a089a24200083e612381069079a0e05d9a365d6979692b82f5047c01a04780010f6c7e21b8411f118884d02ee1124a1a57e0f6401b00080ba047801a12e87be00684ba1be801a12e81760bd8a2e10586521939922373de026ec9e0675b9df928bc01a12e817689083e608d820e0d383c20d5835a61a863a10586520a6992221790061a285a21f69b61006c45e907801a5bc8f8e3088f963d1865a28b8361006c45e05d82f6371a24208383c20064dcb110a209006c85e20b883e80085720064dc72189a0e71a8c8781889c33cba011047c0ba0008492119811e27096f23e38c223e58f46196a2665a98a2f0f0a5a1270e2422708d2e63da51e0f08baa683975a5e5976e5d290e25df49c305d82f689089c228b82420ef8356321883e5539c6a55b82de7114c87805a0127ba9cce8028a5735f96dd28bc1760bd82362189a0e71a9e05270c20e2189a0e217c8525e240bb02e884e00040cf03381e5213c0928ec844e16847bf1948f8d1c8c2e63fa96111c1d4f63fa95051b8e56a96998091a3c37e0f4468b6c69aea2b098e9113c092050844d173c3e621ba3e6869444f103818d0f6c356309436787085e10a4c1ee6ec41bf400901a53e41a752f8ffe52d419f11397d102ec002119845e024a3b2890840e063814202e8f2e006dc22733a0120069f2d02edf46710a0620069cdd020d4f63ff9501018c50e818400347880620009fa67ea9c0635f8e5202084ee02e819e7e781a672f922226f96de84f847615c9f8a215a51620a976d069c19e61a84ee02e807e7e99faa3949a7247883ee02f8c1e645a10615f81a69458fa66028366854419f13b80ba01f9fa67ea8e527998cde69c91e205283ee08b899e26389a26459f9a01e819e72f917621380c615c805e841a51683381a63e9980a38a8a6695a419f799807a7e98e523378d7e478857615f9eda9458d323e98e2287b927102ec07e47881be0899dad020c0020189c060bd80827e7818a7e99faa3948d7e79980ba72f96de7b6819e11f9fa1067dfa67ea8cde0f69f9a06792463c78f7e7eb88de96f419f7e99faa3948cde433923240e86e201c902e74a40bb01f8e52337820a1c19f9a95582927e888de4e48f7e3dd92467eb90ce40b903a01c9d29020c0620009c0601f9fa67ea8e5235f9e6608b80ba0209cbe0679fa217380c67b6945a74189ba180c8de2a245cf3379db21ef9f9a2379c66100419f37b847e7e692667b640bb33789762678dce9009f99020c0620009c0602f822e01f9fa67ea9e663379db27e68402437921632188de24d8f7e7e8400301891e2890808261a800202e819e79886026659e92173922272981f626f817a53946030679e624788062020800202e986a890850e6c1a056173819a05e868d173c4ee01f83ee02f8c1e645a10615fa5163e9882e069979a60283672eaa569069e0de6d8419f3858001066e05607d9ce102ed04a385400301891e200084ee449904a0899d5a1439e05000c082890806247882f60009e9a6f2817601f9e9e35f9e923729ca607d89be5b794de5399e4225ea0e60319d9a7a34003020a24202e819a000a06e8169ce60678226782419f07d94de25ea04a955a06695d9f0211d8f2e805400302080ba0bd8176066a24206780028159efe7388d3207d89c1000cd7e3378602069a556542872240e800201c8a56173911e445a1da484926a38989be72b41a735f83660699ef25b79cd5180ccde7bd8d321c8840240ea03e01ca556180419f066807e0bd986a89091e205283ee031805e1a2a05673881f626f94e6135857211d819e833a03221587951a2c68a9558a2e3378572)))) (q (q (q (ReplayFast.packedGroup 6 0x17d8baa1c18d0e0f9a3be40e81a6113859a44987de12388620ed84d688f8e42175c722372960650997dd113c0ba0aec59694941a71648462449410719696a502ecf8e948818a5bca5a202e83c2196a26502ec18a0f98f8e343a5223088f963d284da474865688f8d4a041a5a2175809204da3be5bc844e166865212e80ba8368646196812a89982ce83040bb06283e63e38d0e9488c223e58f4a13691d2195a23e3538d4a390810696885d604d8bc62f4a3be5bc8e0e12e80ba51e865a10381a689982f62e0893e0ea8b4a280829e0ae883e80484fa7cb42bb5d694ba5bd95e60ae976d195d44a3fb93e5041cf8e34383e6354845e163a23e04193e5113c0929688136164844e836a3c219484b9175cc228ef9039136cd0e0f98d9e34e84921258726392a0ca21ba2de96893fe218a62a135c72250c418b308a3be478960a06084ee15e858205285860fba5225bc818a325a426427839a47484ae1be87967a29eee80ba032734a02601e85d5062cc228ef91e25828f9636785829488f8e5bca51206284ee478857a160858696884d651e84da47484ae6b086568a085f697983aa4839e8a7bba02e80c9cd2175ccde175a09d136cd3a392a0f683244d74a1a1122dd83563098dee7c884b10aec32288141a73e38d0e0f98c223e58f4a103a5c68dca23e1c9a195066c002066817a13581a6836813639184da06281860bd82ba16e85be1dfcffa52f42bb28b85b64f8976e553974a46c95e60ea82b9069c4d606282f606987e221582f61be81a721785be06944d7062817a0bd84d62ea8efa16e85be3f544d71b885be53f419b135819a00044db0f198ad0acd01e214419b0668f6a0ac84da0f0a51e05da3224a382f608b8dc61178dcd136c2b20f98f6a3028c423918e3e38c805a10599ee8828ab2453969e8c842b33da91e236982b2478814a36983ee3da8baa302819a4748c4228b857a16085863918e3e41084b201684ea01f84ee1df88de0448b820178c5a668891a3ec951e13685f648ca62248352337a2a02e7419eed483c82e54a95e51dfca8a532a0527bd9cda80a877e86fa5b13dac19a4748f6a217419b3108d3a06683e633e849235d920e302965e885805a8828e3267b8ab2453520f4fe885e3a1a01220f885218ecffa5e3419b34e91e20fb8da63da863a1608586391963e35c82b22a294ca0668e8681542b3052925205d8b1e2f084e9066c9c62a28a2e8c8819a2ff83560bd84a60ac4f6b1f8a50518ec14a36983ee21798c63a18e9a815854605d84ea39187da35c8a81151ce462a344d700084d60bd854618e8baa3be85be16e91d23f58d3a33e98f635d463b0bd86e218e85be474989653f45474788da61608586945882e1518baa3be85be4748fd634e8d2e392454718ea49e48344d7135840e15144d705d8da61608586135920e30e8c0a2ea8efa3a18e9a4749b068158d3a392a2162768d767818f6a8a2520f1b8863a53f8e86474885673884a607b9c45474ce863a4a061464e34284a439b8d0839945ed1e2160a505066c19a1439e9207d9ca545de00a07e9c21459c4a658c41bf0d6914d069c1be069514f86ca289449d0e2117859a2118291438d83e2154fd75308fd652f5043478858613582f644981ee8729ca52ffe2ba70f81f66e442930a49c91271d2860d58bfd175cd2a17545cf3c79ea1006c9c612f400317390e200690420005133024818a0d391a9410d32e8368c027e99faa39483e641096f23e3a3be9488f963438bda8b3809205b865a2eaa26662386520eaa19e374879626d8d4234f9f96315951e49f8811410cbaa7e99faa3948efa4108fa27e99faa35f8e5212584667019bae7b650e3173801a0009fa67ea8e5230788ba438a52205e8f963d28f4e39486fa1c183e67e288620ed83a63cb87227e8943256184968f99c0603b97b9438dfa67ea8e5222e86fa7e98e521b893fa22e45cf006800217390434109fa1412c652374cdd27e850433c79fae3cb90071949f89374cf2e7e248bb968a522217c8ba21745cf00680021199eda1259c061249f8a3748baa3029fa67ea8d7e3949bae3e88efa3e38f963d28f4e1739f9a01b85e24399086191865a401503b14a9609374c01a0009faa12484961199c067b69f8a40e9f9e410a41e21883560ed8dd274a50437e98e5235f903a7e796de72f80929688fa29489bb62179f12683820e8ec503b7e98d7e394903a907a29e2a3503b0249fa6394a5a23e8a5226ed885e7c49a0e08da3b1401dd2a89c9f811abc6467e043db6388b1a642401b000801a0f686fa1ab4f2b05587bf07980ce87a46af1ab87be3b7c3c291b47bf1ef818a0bd845e12386ae89084923be8ede8c8899e3734edf05b818a30783aa0d3835662384161068092117932e8368c3a0f98f2a076914e31691aa3d78fb6905a20a1688d5a03581e51abe2423b743db00680021aba2429078862215900606288620f183a60ed88560f983da3e399168efa5223b68d0e238872250c9606561972a) (ReplayFast.packedGroup 6 0x410c1f67244d3f0008d3e0824e6b37f8dcb33fa21900ac03a00a4d3f617a2a6968473f1cf85a92e9c14a8a44b8f34f8ba5087c542050a3a5082ce6a08293fa08742ff0899839087d0420828dca0bf8b8e39a800234183e616882b2086821e3d192b261aa21e2cf8efe3c1a276123812286aa0be36590fe9578d3e683976e5d6974a528977d410c20a39a93fa08282fe2e3808639a800216882b24ac8efe3c1904143fdeda7ea9fa27e28e5e45885f67eb867a1ab43cb4ff83c9410c3e6150814206389a661aa0bd082c2fe2e38e6a000a5a21b8820a1684ba77ea8e5e7e8420b02f808634183e6150820a050848e06388562698dda1f7986a59f81e62348ba5372cb8e12582fd2e3ce6a37293fa2e38e6a37282b23d18c2253a4dcb2e38e6a350e4129684d3f39b8e928194b8f39a82fe2e398960bf8e6a2e38d4200085a20ac8f4612490fe850821634f4d430bf8e6a9688b8e49185a1020d0420204d3f4ac8efe2cf8b1e3d183e661a894282f9d512e3cb8e39a93fa00082fe15080922e38e6a16882b205092b249e818e3088b1e2cf89a62508f892e3ce6a0bf85a2124a5a221588620df86e21c1800234183e6024854205082f606383b60d38b962698dda61a967e1bc8d3e35b8d422e38ba6033951e50885be45d8dca17d542369d9a7261852470839891458cf1e7e84e6b17a80020bf853a0f98092458814206389a661a8e69458c0020bf809214e83e656e8e6b179817e96882b21068b923d18aaf308a391176c17638042ff0bf85da168820e05d987a0bd49df30899a28bb42ff39a85da4fe82fd0e0d24612a42ff39a841a31085da00085a20ac81428c18f464ac8b3e0bf8dda37998622e9a51a0e081e50bfce6a0ac92b22cf8f468c185da168814227784ae12c949201f818e30884ee3e48aae07982fe2f7834e95788de7809e0a756916276b42ff12c84ae5088f620bf54231a3a2812abc3820dfa281277ce6a0ac92b23c18f46887a30617685a2000a21227784a6049868e7769e0a2ab9dad277c00239a82b23d185da168841a3108fa25088a8e277a28a7829d767629dae6ec8e6e6ed54234ac8f068848b3e2c78f46250a1aa1aa53fb1f8859d1c1c7069204e6b96885da16787de1bc80021b893fa37c89a60bd8b8a39a85f6508884661e54230bd88625e983b637253fb96886fa1b8a5a2176859e1f785a205086f200084aa12b886201f949233ba42e0ed818e0798c2261a812a3778d6e24ea13a2f38bda3e4991e015e2ea0b4805659f4e6b39a8e9a7ea45db17a85e617685664d893938c182b14d8c5e696843132cb83114d7ce12814534f2698dcf2db8dce308913f2f6913d373cdfe3658b6d217d4ba40694f5176c5e696882b24ac8b3e2c78f461068c42176800249e934e2698a8e2a58c22373951a25242b30ac885d4d3c41a31085da0008f464ac8b1e2cf8f0627e927a4a0893e308934e829a28a365899625c534f00085da49e92b22d18b1e3d1841a3108c223e48cfe4d389763768186618a51a0d4830a04a9e0a75d9d5a77f9bb27859df94d3d4ca77f52831288942884527b1aa89ae025999e063526f6659a7213c8031499c69e07947074048705497c16e0a09279495cdea688524f1f88fc9491c8460a44bff7e688fe7e8418b2ff818a7014b632d18b6148ddce213e9cb148ce20e178488f223a14d062c18a7e742930a49dad45ecf4692640c303092811b8d17a1b8520f8438d4a3ec8e49478df5281c85027a851d35638ffe561517b3f990123fe9805453c67a6ac512718e912544cd4626b1512781890d3394a06518ece5e39da06d000c0021798639412df2e80485027a050434048ffa53e48bb155814a6b384e918ee5a222ea5220acc2b2405863940eca4e5084dcf176a5c697088c635b8d729688446391a20a159995e3f0896a93d818d0bfc2fe0d84dc73718dcd407de9e1409f4d3f5ce127c14f6b88e9ca53a0cdc68108dcf2409c39371c8f223d9c412a4ca928184d9f6f29c461409bf1136c4da8154d4f2e594792eadf3a7a2850280c4aef0d59c89135c4d67bf4a937a585027d14a2f729850272c491b3e99b95214def66f781f272b47236bca28a77f46577a385027cf44db7d085027a444d7790844f1409ed1066c58211141070d3a10e06f40bb0d3a121000c0ba000844e0418c223e58f4a3e3a5221369049041c44e06681061358e3e1f88e4638c963e33e8d0e7e88f1e7eb44d7113819a69c9fa669d86e239d9fa234e8cfa12484661258d767e288562189eda70188de16085960ed80ae7c49cbe0d3835a0d5a12274aa6720b7925a55a9236414444f45e8199069d0d28328aed066dfa604188ba9688e763a0a5227e89f9e6318d3a0668cfa8828e46069817605e82f64d7901e71a41a769c9a762a38c1e44c9dad066dfa622e8e767e8a5a294898c63a09f9e04191e239185821118d722a0817a2a4418b07c9cbd041c3e60fb91e102ec0020668f8e9488c223e58f4a06284da47480ba04186f2)) (q (ReplayFast.packedGroup 6 0x34d4f6b8c49021266c99a4a341e339b92ed072c1e201681c93d9cf668f14f633fa97353c1d0124f84f0374c9fc62b09fe93bfcac276d4ecb11084b12e6c5b65a649873c88911080c5be068895a080898641c8b9a4724aff2bf974d210c7922104aff52f8afe5544e9b21f8b5622d92ad3a0c7fa93a4e6b5d790165f54df390a82f125fc95a22d8a0647e91b625f4dd3019a271242cb562424dcf0689ae641c962d371c32247f4ac72568ac5350d0163504b072c1a25d355cc360ab8ef28528c4d350cffa3f9979d2e7c8b62da8c360ab8ef22e7a37934fcfe65d44bfb39183d92e3d00258344cf3c084cd2bfd77246c95e92b2cfee5d24aaf3fe96f52a0d54e3fe955124ec0ca84b46b31aca15a24e4a17400958d277cdba37095f5172c18e8e481422cba129010ce42937402b16e85c9009c02601196b1009d6b200a802601080be464495392a840524eca2a43e491f2908a4e5ce48772fe885f0c88afd205c1a2569479f0b79ba91a5cc8e93444cf1a584ce5ae474f57a87b25ad46973f786951c5c58692c46f392989511a5c69656945db3bca2f5172d4de16d9659164c79e1e895b5163dbaa76d88fe76f433b30283aa8cf8c5d0bfca3a52a40573a08e69000c056000858a164820a0158002162a525051c3361d6400300081460158562156820b4e4a5a1051c5e6000c20a00082b1020c35665940030828056000847621587e21b84003082814600080821b8818a1f889a64e08a8d082c056176844205183ea000820a9688c423d1807e0bf95ba10692b24958efe82f8aad0bfe5a23d18d8e88082fd082c056176847611884420ce83ea0008816215858e15c820a0bda53e3cb97a5082cb8e56e84ee82e8eca1aa820a1728dd1176c14601583ea00085da968838206289a62a38e4656e925637345db0ce81460008e1a1c1818a1be89a612f90e21508dcd151ca0a53d433b0ce805611f847205183ea000854656ea5a20e082b206292564d345470ce80560008cee36382fe968433b015847a11c885616387e2015847256e847e0008d4605183ea1b8870606289a63738b6e377a366274430b2698a95051c5ea05142bb6fc84f26f2420b447911685aa19208284028129cd688e9f3d082de9e3da9e4d066c06e4e54147051819a0ae841a56e8c4201583ea0008f464aca3064958b1e2cf8d563bf82f682f843e15c830a11e845e11d8b8e0828d0233f894a27489fe2a085d62e2430b000805606682ba4ac8d560fa95ba3bfa0be4958f46887a3061068c4210f87fa0c2820b37f8d96082430b3418cfe83a42bb0ae82b2015858e92742ff35483ea3919dcd0aec19a3d1805635480023638c420fa843e391858e016963e37989dd066c19a968420b12aa2ed066c056927819a90784762118241066c23698b40570ae80560ac4147000812705e85d9015c20a049856e000820a0158126066853e3d18c423638146128822a01f927a15a8fc62c78b462ca8b3e24f8c223e4a39233f8996618a51a8a283520c28129051c00208280560ae8126066853e1558f4636382fe49e8e4638f856a21783823f18b1e2cf928225384b63088f9233f863e49d874e0ce8a1605194550bfc5ea049419b08e89a615141473a38946371974a40697b9049c0560828e3e04980563108f460008df20bd820a36382ba2178de60bf8e4601683ee06641271bc80020828d8e0ae80563d1885e3108e4604984b2051859605080be3f1a58a30881525a0414700084b207987160ae805616681460e041e714c8ba5051c80e21d8f620f44127082805639186f20008d8e0ae8f4621787163108cee86184ee14c812616581423f18b462caa51a07981be82b4127166880e051838206281260f4887777f904276b414705194ca7bda03e7a49cda5319f411bcc0020828d8e0ae80563d1885e1c58e461bc8d3e12c812208985d677f46f308286f2000485f0f98d064a98c1a3e4a3663b383c91c5c00226980560828546000820a36389a64a9822e12c86f305da185175d91a5ee97ce28197dd12acc220cb8be50e0c85e404901652d42ff49b89968a298790aec0561f8a525015c05696882ba082405796893620e084aa12388561f786f2218800234183e601586e20828d8e15082fe49d89a621d8d3e1758e4282fa36669645d717da5a20ed85d61c144ab96893621c580570e093621b8a5a2000820a3638cee34e84a61bc8e4a8848856049811224e891e24d87de21d89f22f389d264b80550e0d362082800235092623638d3a392a21283c9276150a5a212a83821c18aca2bc91da211a08d0e0c38214c859939ae05270f88fe80f4d3f34f8e9a3a39fa134fdf9e3a4a051214d7a2571433b25d89ae269a03e70f935e21442bf0af833922ec32a4c6487721c8876694420b000820a3668d3e22e8e6a6b38f0643fc6fa5054f071f89aed39acd3e082939215f8d3e000820a0ac95ba0fb92b24958efe3c1a0be39a48bb34f80020828d9a14988ba0828d3e153939139ad85e3668e69) (ReplayFast.packedGroup 6 0x378266107869a12e85fa3578afa19947f3505876a1fca405505c5e61da40530ed80511dad45a51298021da94160bd942e9489346495545b51298028f6876b5ff978a1da944a60094160bd99ce5ca476b1da8001512cfee5e2440f1038669505d78a50597fe1dc8001505d44a5e294165ca50c31e490c248e544b886a3be33f942e1f6a5a1510e21a8ef8cfe49d841a8d5525f061925d0cfc33e0174acb2b297c113cc03251084f613c9995510da7213f997d50edc8e052957550dc36a13354337bb9c36809a02e73ea03150ac08e0d498628e454278048f26818540b1419f15501d40a5019fd9502c4f61449f75501c5067c753ff0d79e6d4fce0567a4850e7e753eb0b7981203e48e32389e06756850e76b44533698cbd00dc03611449cb00d89c94d7c0364d7476300d87614d8c0364d8534f00d934d067c03606741d300d81d1438c03643841cf00d81cd1bcc0361bc53e700d9559497c03649741db00d81d94f5c0368a1519300d91910e6c0360e653c300d9b814eec0366d553ab00d9439378c0363784b9300d8b91495c036495535700d93554e8c03659f41d700d81d5111c03611141b700d81b50d1c0360d1539f00da365042c036042538300da3411f6c0361f6534b00da2ed4d1c036871533b00da24d4cdc03668d532f00d972d094c036094532700d9a1d49fc03649f472700d8725112c036112531700da3ad4c0c0368f952e700da3614b4c0368b3428300d828148ac03689d51f700da209115c03611551f300da10546bc03684651a700da11d45fc03682f4cbf00d8cbd017c03601751531db8001413cc9a9364feb3fa9ec613f9f753fac5161419e59018cfea7a580627e84feb3fa850a1459fd93fadec61449e7537fc4f66f04cbb7a89ece1449e7d32dd22a5d194b52cdcb2a2cd986132bc16e0618a09329da828b998dd282c0368d0a0ad277c9de2824c9701c827d2e8c5f636f8dba5b04b0767e971236e9715282d60e36f95f9151cb0628285462848a265f345471518b0745f8b062888a2a5364b0745f94d629497c5282d7de2828a3e5f2411f8ea83c604793810cec21208e8339230cb1631748733d4982121bd2d24e78a524e943cb0f1a32905ac16a0bd437367082f50dacc0a0eaa4a1063d9ce0bd41172eea4b5016c0360fba431014c03689a828e1bf83320cb811500dc052016803632b8cb632e8ca632593fe50c94423faa656512405b3ff8ffa50c80535668037014900201480365934053063805a34b805200d93ea09b818e32b8c9637e932e97140530dc836a0148ffa5024053014818d0dac18e00d8cae32593360da826e37e932d0dcd34a063933a09b8ba1063ccb6325803632b8cba32993fe23040530168cb632e887232599ee6384047301a21500dc046014940a00d83720f2403745493aa016817a4c08a66836813600d996a50193264f999464d140533298cba32d8c9632b93fe016887200d80526388e463f990164fc405340593c100dc05a34b8036014826e0f1a322299818d011c05a00d8cae32d8cba0148ca632589762c193fe301a21635d8d2e04d9016011826e063404700d804604a886e4f593ba4c592e6359887e4e84b0725d8dfe016943250a8c06885940621f8c963298d762d6805a21b80360118d2e04d930204a932628d80ee7188f1e3cba3e247c91f646b904e2c191a537fccae32d8cba3298c9631293fe0f2826e3fa8dfe9489449508c8f271654171d980010f2ccae32d8cba3298c960f253fb26992914e5c96687389b54e4c7fa8f347ef2679be1114c7ea11487ed1ffc3aa1ff82ed43ec5b243e90fd304cc1286e52ef28a8a1e5d252af2a29481404d0127f39fda3959fdd404d01239e8e627f950134049fd143fd87239c8e8a82550fb3998e968244fdf39b8e868254a471419ca123bdfc274b8ac27f848e3238850a1459dc1238dd561449d6917cd9767e241b307181b1177cfde29194ce56594f5103c5423e3426f09b840e43f85de49b440f09b90fe43e92ee1be8b9617c83b60b991fa23888ee0a883225ab9696912a45660686da42ea0aa10392ad4e0cc068ca88be2a25363304a1b54d7cbd22f1a4668b3534f8b3a4e54c6e24a83a4fdf50d8fdd067e6520674fdf3f797ba28d97cd217d72a5f7885e5f349cb060a259067c19e27252ef4bb826f0f185f1008c26e09a80214bbd0fe1b84ff30b98ff1177c6fa177a6294abc266450a26e197528339e9fa149ec1126d250fb1be90f949bd1769674f633d888ed498c2a22849ae68d7909a2bd82f1491cbe28a0436739b836547ee48656251db23288d22a24b9f0688b9d45dcfea91450fb1f1a50d438cc1a94d4ff33ff8ff10bfca520bf5073289976d410c3f28ac46f31f786f1404ce4e7f54f634048f611c5c40e19a42ef0bb87167d9503b2fca6313a6ca063a642032838201373ca12373402b13b8029408ce6277a48530229db1176c6da17645d721485d53f7c1ea40e421f085821d12acab612a4f7f3318f7d34dc9ae))) (q (q (ReplayFast.packedGroup 4 0xdbc2528c543071daa5261da836e09b87f25ca8b965fb8b5a5f38bf22a786f26008f3e3bb8c3250b878a1728bda3d38f4a19283b60e983be2128846561960653da33a0c882a221790ba43190664af88b23eb83063838a9669993024d4858a01f84b9192c5ca2f8878a1daa26a89982661f795860db87f25ca8b965fb8b5a1bc98025f396060c8a33a82a90b63c88acd172c76a17285ee1da8f76172cc221da836e3e5826e0bd87f25ca8f9250b96624e78d9633f92765f38b965fb8bf21bc98023cf8afa53d86be172a316192960647c834e01f9a6e561885e04b856669945cb53d876a09b8356023828e1969352561800a69985ca2179605192c76a0db942e09b8afa1fc972a3088f923e596624e78d9619294f633f92765f38b965fb8bf21bc98023cfa31689996060ed8846561865e21780924d49a65192cc2209b82f6191864a002a2662f9884a13c4d5f3d487c60514afb308960a8efa21a5989dee3668cfe32f46f338687690dbc76a0db942e0ed9a6e043925d0dbc76a50b836e0e981861bc436f1da86fa56196060a887f25ca8322505876a215878a0db90ba48690a24508afa1f485f52bed4161da88561e295862e597ee2d78ea24d685da1b68ef2) (ReplayFast.packedGroup 2 0xf0a46e63da51e34b8b4e3fb954e5d6974a5db977e3bb82c50b6c5ca05dc87e77e8a020d8826605d823a4c382f61449db506dc1b625b42c7281887e2fc8a9e242898246d91be89e91360b682c51bcc386162464b986a355172d6f26c59a39162c76a8a983065ff876a09b82f64549729)) (ReplayFast.packedGroup 1 0x5cb4d382f50b6d09e3b4989d0b1c6f216282c65418c0a0f0a46e63da51e34b8efa5138c6659297c25fe97ea28082d90b1ce2604d9252))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,114748),(6,4186389996666695824),(7,539329297474124327441930),(8,3663212247013032989702),(9,7047890914582665),(10,7187517728383533),(12,55399466),(13,4113875006730613910),(16,16936190451398),(17,34016173769),(19,33999102603),(20,66421401),(21,8177094318133820),(22,11770663865476),(23,11152187264132),(24,8319478396932141),(32,6556962062942866),(39,22859012653),(46,2347050046295766572193),(48,8670640303837831),(51,7258858632322698),(57,60115500),(64,4088545417140809),(65,2310156276534588577953),(66,13834396443273),(69,17280318675652),(70,8176610605353093),(71,2337808482699170881678),(73,66181777),(75,7189729393057837),(81,33604335274),(84,14177053777542),(86,17557482739871),(87,2310120247737564354731),(88,27702433451),(90,71212),(93,532916145894007946828618313),(98,7330463116982289),(99,66942508),(102,22279225379337),(103,8668436978537604),(105,8213793760184468),(108,11152189103748),(109,4294759441364492932),(111,4511848054402947233),(114,11153934196356),(115,7294318956584580),(116,14246713302660),(117,3428446532185695364),(118,17555470253218),(119,30253357703),(120,20905635635756),(121,16313941303433),(128,3981273231277585),(129,3981272690733585),(130,32002638014),(135,16314610818692),(136,20150530116117),(143,30254391953),(148,25543917205),(155,98989),(160,11153129673862),(164,6203463698511889),(166,27432153765),(169,12674015933548616),(172,66175168),(174,3068227337549273608),(175,21516592782),(177,34120712208),(178,59076255),(179,16929735402631),(182,34017231573),(184,1533938094001367057),(187,17549017039007),(189,88108),(191,3681702606172103232),(193,34015862880),(194,16316635648144),(196,7614348917024904),(198,8989291306385038),(206,30245469841),(207,1497074178374707514500),(209,2310029047573875074184),(217,3909869936594441),(218,59063956),(219,17411981526175),(220,33604335148),(222,27959304839),(224,30115176464),(225,115393),(227,34273575071),(229,8354669894144648),(230,3428446532183594116),(242,34016174273),(243,17557486158496),(246,32002907853),(255,8315282064964668),(258,7327710429065745),(259,17418823490196),(262,66968787),(264,5357938585176137),(266,30248103583),(273,34285386914),(274,25550483109),(275,3068295850866527269),(276,8531072930371234),(277,1144975071891638001931396),(298,17419640345747),(307,8950049662385215),(309,4257390820953446950),(310,4258728101975980077),(311,61691436),(316,14523476559917),(331,31854512684),(337,15420865192017),(354,58777696),(355,4186248707267662384),(356,4546042854865142335),(369,39489137703),(370,4566173277083485228),(371,16789591586852),(373,15420865220689),(374,21311373724697),(375,15420595707985),(380,4257884089357463597),(381,47767606),(384,14390073040969),(385,20287561690163),(386,21723557159468),(388,17350254254764),(391,66447031),(395,32812922551),(398,16386940523068),(402,17415879095980),(405,3536814735755343917),(408,16798873380017),(412,16317441463973),(418,8599512944781884),(419,4041993812634050703),(421,61723336),(427,8632287951348784),(428,1043666256827494179336),(440,66713824),(441,34276208288),(443,13690644608068105),(444,50651232),(447,50677401),(449,34150096912),(452,8050397425685),(453,32795875988),(456,8811376716324924),(457,8847939646900386),(458,3429010235613804040),(463,576499088427752460810800270),(467,2327754932231699726399),(468,674370982311033580561),(472,4510190258885301380),(477,12521992119847),(478,6767926816309305),(479,8879675262926864),(481,11407787625294353),(485,8950049656070207),(487,3176172990714884629),(491,2327971456855651418142),(494,149801062502264671425659873282057),(495,1163753641891088125992586),(496,3912342493735439),(502,34285385378),(505,3912960969022980),(507,8177645836931719),(511,34284598943),(514,17551303472782),(517,1774171616173075472911),(518,12674084652486695),(528,1173051027419577881),(531,4402420800562690086),(532,7367579018531462),(539,7894103085851194),(540,66418339),(541,1155122046089725489681),(547,16042564098757),(549,1097585026607238968054920),(550,30794951373),(551,39353339401),(558,17480567057563),(560,4511531257345687706),(566,16451656322694),(568,16241461903405),(571,2254689025698213964336),(577,14680278366460442),(579,34010920492),(582,3948291779481094),(583,3681987379679494161),(590,7930736203600519),(596,3523669570898436),(599,1116011573120380911754756),(603,4294759441364491396),(607,146338497365299407103660951574),(609,2111665485310602257),(614,4277026866274329253),(624,16242520937020),(625,30254930120),(626,24607278231),(628,66447563),(629,59090640),(631,8880501774637598),(642,6696184768697476),(645,17337738625560),(646,2327646845840224714270),(651,3068227756445686286),(657,1570932611300325607438),(661,3948292186852879),(662,15971291318920),(663,28368253576),(672,17343117819928),(676,4259572526912403501),(678,84524),(683,13219136831546),(687,22280832846357),(689,2254795924505392671),(690,17481641025608),(692,8390129538383985),(699,16240652613677),(703,1191939977968722131351616),(705,8880505532740653),(709,17209454072986),(717,17213083196058),(728,16996028190855),(731,4295322534408691854),(738,7330466882428973),(739,17338543931934),(740,34291948194),(741,129749),(742,1173051027284573713),(743,2820188418096657),(744,8880504995867693),(745,14041903603849),(746,4258094783273662509),(766,34284609229),(767,4186248695570784265),(772,17419642186413),(794,30253355680),(795,25166390020686),(798,25168269336142),(801,16248983312444),(802,33887211220),(805,18977859579925),(809,4402950631502948912),(811,14113036648607),(813,7895069050839616),(814,4403828864796613156),(815,16661580728482),(821,8601235780104300),(840,4403831274281687125),(841,2722085075703178204164),(845,62230725),(847,8950600205373504),(848,34157461617),(851,34021415109),(853,3101869151645215),(855,34007774890),(856,4259574313082982921),(866,2000972076481252356),(871,4257390679756397064),(872,16451657373322),(881,576978741138353686330897),(882,34019330747),(883,1425851153999216145),(884,18974239369737),(885,16040147130565),(888,8530935485389474),(891,61186757),(892,10948394556337160),(895,1570932396893947578376),(900,7225763712521),(901,105004),(903,8315282064963622),(906,4582916079096487951),(907,3912690120793609),(922,17344738949196),(928,66952891),(934,7570571696713),(942,32124518559),(946,15973969119368),(951,59087505),(958,34157461616),(959,3537025568188162069),(960,2254761083292252940848),(961,25812582976),(970,1163753641891089874493583),(984,34150118458),(985,31591069338),(986,3969654125548873860),(988,66968759),(991,24753938420296),(994,17557484845256),(1012,12521871548982),(1013,2253497255758065334281),(1014,7614214443188368),(1015,8390129521840177),(1016,74284),(1018,4259572526912404013),(1020,17488612244577),(1025,8632287951351856),(1027,66942623),(1028,4295746327951761968),(1031,4293419473298552877),(1032,3912694289944073),(1037,20080191621641),(1038,2093335253710311944),(1040,64057507),(1041,8536936703509),(1042,4257883677040603181),(1043,33885083811),(1046,2003440560095906308),(1051,2002450850902709254),(1052,3717729202016124945),(1054,14537616327732761),(1055,8881053409519693),(1058,2021525324790239748),(1060,8390126728176177),(1061,15695472822345),(1065,17349179200204),(1067,26345769020),(1072,1173051027419577878),(1076,8389838670975036),(1080,4566455716014561954),(1086,4295746327935244337),(1087,2199422119911302156337),(1097,16386971722300),(1098,33885083301),(1100,7436566794369049),(1103,17417897359563),(1106,2347282538016536821279),(1107,7436142645636647),(1112,15966571624496),(1113,8882501901691017),(1117,34132771358),(1118,34291948205),(1119,8918308121844386),(1120,4186669813905793073),(1124,5710884772582532),(1129,4151346568494662810),(1130,1182643179880368784875652),(1131,17279518602914),(1132,5438644695569),(1140,17347412811800),(1142,15902304210576),(1143,39203129865),(1144,4403828452479760429),(1148,21783972996),(1149,17557215627426),(1150,34150101016),(1151,576978741138353678988305),(1155,2319524362032626900122),(1159,6556820571452473),(1162,17556679805090),(1164,2021522502997254153),(1165,4257389157724477966),(1167,5318266220830557223),(1169,17281529770656),(1171,34291178689),(1173,8989432916302498),(1174,9293629689696774),(1175,14109278024326),(1176,730035684880284918280),(1177,2198862579401712538758),(1179,34150104094),(1182,15971964260999),(1183,12597447169156),(1184,4185540683639322672),(1186,2309849960702234670224),(1190,16241463478317),(1191,16240656597037),(1195,4565574177728336016),(1197,8954181034813622),(1204,17419776673954),(1206,4546185241202818591),(1209,4438134179901281412),(1211,7050079449677841),(1213,27025808519),(1216,16661581501090),(1221,1196884210842746260898970),(1222,4566242952986324132),(1223,7261744984531480),(1225,17557482724002),(1227,4422058357968423048),(1229,17407812903558),(1230,1107159247668909790020762),(1231,34013026488),(1233,17557488000674),(1234,21781619334),(1237,4564937141993149572),(1239,4566490142589666454),(1240,8917482275691170),(1241,34291958431),(1242,33604335251),(1243,3664613341934097),(1246,64072388),(1247,8316245487441980),(1248,11153935504516),(1249,4006951489215751851),(1251,33747742880),(1252,66942642),(1253,2171499380150898100378),(1254,2180467588098120782405),(1255,17418972417186),(1256,17417494972578),(1258,17557472762530),(1259,8390129538359856),(1260,52759120393),(1262,1144975018764681676924042),(1264,1196995053225049180161160),(1266,66962079),(1269,8847113520764554),(1271,3609645011995761216),(1273,8988675925962402),(1274,923636248432810920964),(1276,4258728514292840493),(1278,31868694733),(1279,17209720673429),(1281,4259572940034570797),(1282,1755617209982091812909),(1283,17209721459866),(1284,14041762301997),(1286,1425851497190273553),(1287,30254925989),(1288,2143249838917807275016),(1289,8319479458355260),(1290,2310120247737560672912),(1292,1116621849788350836799533),(1293,4583586924280227903),(1294,4566244057059248173),(1296,8989430760175276),(1299,17482177903692),(1301,4186037739807864891),(1303,3807240723739467801),(1311,2328567378978154305690),(1312,34016178384),(1313,8319477181896764),(1315,17553720187579),(1324,28491950096),(1329,2430751112710671),(1338,4566454888413875336),(1339,8317831813843536),(1340,2578878003681178641),(1351,17281662946454),(1354,6768196312657439),(1362,14044575864896),(1368,16455825729186),(1369,8318034482592301),(1370,8880500969331224),(1373,31721608356),(1375,17345802184728),(1383,5046604515971968017),(1387,4583551327048089663),(1388,8389851825363505),(1392,8916789433030282),(1397,34291964129),(1398,28362481289),(1408,1959072599088933666833),(1410,17415604361387),(1414,2784589441151505),(1415,3807524265697766960),(1416,7220789252612),(1418,34291178713),(1421,1443935713211724817),(1422,8988944883603087),(1423,4313690222970371234),(1424,9293628614382084),(1428,7613663612555785),(1429,14038136850477),(1431,59085472),(1432,31870261420),(1433,6203463698522641),(1434,59085505),(1435,3753198699685679121),(1436,10703752284610057),(1441,8315627945385553),(1446,2291115287666719),(1447,7930873793036432),(1448,66965179),(1452,13764334260870),(1455,32002907849),(1458,49108524),(1459,59089049),(1461,4259575142562191433),(1462,16241463476269),(1463,3948291784199695),(1472,33885114028),(1473,8319477041362982),(1478,34274598966),(1496,8918856259682458),(1508,6556135948094596),(1515,3948291783413257),(1532,2328566991812086306970),(1539,3910212189953540),(1546,7637133183503),(1548,31455795371),(1565,12184728448145),(1568,12117487992877),(1570,30254930629),(1571,30254930580),(1577,8918507553639066),(1580,1317130824826237457),(1581,16386434642598),(1583,3176524833227033096),(1586,1034912703361480397316),(1596,22279223282185),(1608,16798207543956),(1614,12885191691901991),(1621,42021512),(1626,59089055),(1635,3471164271889109511705),(1642,90668),(1650,3429221758189727280),(1659,17556010027170),(1667,12668048015932),(1669,8811376986659482),(1670,3898195769643311752),(1673,4602343358522293902),(1674,2199403296000600252558),(1680,2328567203056293861530),(1682,25547589262),(1685,17417627083963),(1686,34021172908),(1710,11689812225725485),(1718,3947874892925455),(1737,39209683460),(1743,17557488238257),(1751,8946743043711533),(1755,12801167094800),(1758,10877021731856),(1762,34290130075),(1765,4440942390562310),(1773,4440942374047241),(1790,1921998196476869644842),(1815,3681987379546327616),(1818,8880506338050093),(1825,18969802313220),(1826,16240655497261),(1854,3842321375579657),(1857,3947874894237221),(1888,1587346799245663240),(1889,7009926146103710212),(1896,2021313873753951759),(1909,11442562909900849),(1912,6506793550043187751),(1916,48480144905),(1923,2021525327349566985),(1925,2002453400643193353),(1935,3772200670762967172),(1937,2180920340594936805385),(1950,6486027157910025),(1964,1921997983236976035849),(2093,17488620372639),(2141,59089041),(2168,31703726100),(2210,17209720673441),(2214,8390129546748476),(2266,1587452561877381652),(2311,25952346257),(2443,50684064),(2445,32809973817),(2447,9856649445257748),(2448,2310066204542041168026),(2452,25549696675),(2459,59091649)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2168b3a33f826e4548f86308808e0d4865a40b8f16365a1ce5d88b162c9800200c84fe562822a08ea52a25085d666b558b4d4957a2db99ad3c5cf1609b525f217826d1bfc18605b805d187c6fe4974457187845553dd4f670855876f99bde1419bd94c8dc7671085066ff4a3b2408a3a8084e63652981e65499426588e624c8425f097863155eca02151a0e617755737649dfe13f9d6155bdd62788851677f551b4278be553ecb2e2c98ab653e4bab2c68b220364a475468ba928bd9ba28b851629144db136956e1418516795556f7db84fe7af55676f085066f54a4729199b9556c4fe644538f3f38fca2c7938d457df7a81b84fe7b24feb0948369274c85e36589d23c5ccfe97f4a933fa8a9125fd15e3c5897d211cd9a3418845553cc062c5948154fe6368038f1e806404b4f0a21100bc04a00b965554ec50a794551b546850613f9ead546de521459f61544c1d23ca52db255930d48fc1629359575305c836000443348f84311f3ce621f349673238965286d2da2864b9f2878b9d069cc16069438f01b838d31dc26e31d540b0fa9409114c3ee114421f024821d431d0c609b4c2f0fc8eae32f4b7b1508aeb26b8d361aa8b7a2ba885d25fcc2e25f4e6b3b78e690d1d36a0d141070d681054eecb824ee529b4b48f95326cc9a0f98cb22119299542d8be6f14f6700c87eb1fa84f61419a991fada7213e9b0518bcb821fa927e18b8f6618a93b9541d6025d054ff6e485066e354fb036805d53ddc321419bed412d04a53d9e4a1459f3553dc4fe1419e85527d4f62bf8766572949e54f972246c970d53dc7721db96ea56f94965b891b254c54df535997e536d9be1449995535d4d614285166a654d76c1850e69c54cf55980326c1850266554bf26488924ce54b74ea913552bd9fe6828f8267854a35999dba72581ee6ee51c34708abd51fd47e7f442970a58286017547b52894ae51e9bc552bc50e1449bc9528dc166f5850a711547f1459e7151ec51670154670a18296016545b27e89f62c6a40d512cd8604c84d1502c142034805d4c8c06e1f34f9f02b8f9e17852476a1a181368da926a58be50c4cb120c4445334e845128fc9da368440b23781ea0b5840924ed6b202f8939102c9626428a662c6840a27c81868f04a3b23f88f270a42ff28e82fe32d4a3b28e94b6290858928eca3e28e94b90bfd24641c869e0bf975941cca2241c94b9491c58a5d5869e2884a5348aa2bd288ca225da8a2a52d4a232948a2252b51d316d85ba51d517b098805d051cf52051481b331881943fcda613a50fb3418769404d01243e9fba13d9f6143ec512502501380c9f3a13e9f9532bdfb239e9fb52e6cd060d24b537509c420b7a00d285d01243e8e7e43f496732789664c547cf33388f23478b511b9cd060f9834e0d6a1ce4a993264b498610e3ccce23f98c90bbc38e56382ee09b94490e3c7ce0bbc6e6544864a56482ee3d18c220e3815a3e5878f26999690e3c58a19295921b995120bba5d251642ef1b99512192959220386e654487ca0bb83aa00042ef285954e1f286e6544864a56493220e382ee32b85f654e885e55a878e80c4a171f286e6544864a56483ae00047cb1b9951219295922858b9a563876e1dc953a55387ca0e982ed2e6ca161b995121929592974954e1d9900e54e4a1709b954e28587cf09b954e1b99512192959245e815a40685891b9d1d216294661f385f619295920f186e51f3c64a56491d2162946609b8b9a5638c0a99b83c68ea957a1f38b1e3b0953a1db87a61f8885a3f1924680e54672e6958e512d00255351d331291d22e6c64a5648f463088b9a3b58f912e6d32219295922e6944a16294634d19c71512d44a516d01a5534b9b1929592512954e3d18c424c8a21e94892b210685f64958b1e48a9a5654e8766406858a4948b9a519544b1928e1a564464b1928fee553464b3e8a4861bc452704d805296844ef16a85ae0578525103c4ee19242f710382f5510c4ee510542b13b942950bc4ee570541713b98310d2c4ee0d2504f13b904d4f5c4ee5e44c1330482f5272c9ca0bd53634d882f509bc26e0bd47171c582f54d4c4ee4d453c313b97011afc4ee1af4ba713b8ba545ed17a0bd53ab13b93d54d6d3c20bd534f4ea82f5378cde20bd532713b9a41495d2560bd507f13b907d4c3c4ee58252bf13b9661057c4ee057528b13ba1a149dc4ee69f51bf13b947d46ac4ee46a443713b843546dc4ee696515313b9275184c4ee184513713b9289431c4ee984509f13ba4153ebc4ee9704f7713ba3253cfe43e0bd4ed366c82f5389dac20bd4e0713b9ded380c4ee7ff4dfb13b9b612c2cb0a0bd4deb4c982f5377da060bd4c7731d82f530cc4ee58e4b4f13ba3712bec4ee8d54acf13ba165260e0ee0bd490b37782f5150c5420bd453b14e82f514ac52a0bd453714d82f514fc53e0bd453314c82f5060c1820bd452714982f5148c5220bd485f13b8e01211c4ee38144eb13b84e91fccdea0bd476b13b8df9) (ReplayFast.packedGroup 6 0x2ca94ca54186d21d9816e53e8552159875a0679691044d8fa0b7800d042e5a234183e62ac99ee106409b04280da1798099036c53a34180162f38b26269823a087915297b409b0268bd62ec89d60d880921208486026831208c83e62f58ab62cb83d2075880e968409b042809a0d58486122845a14e8d0600583e62c98b2e044915221782ce4cd821203642cf2c996564d4a0fe2a294ca652411312183e6269816e53e856e25d84862aa80168678e61042c10a1908aaa005a19e04286461a2811214d85061858031044c10a2aa801686786421918d21042c11214d861600c82ce19686621418109198c4821228cd50b3c61600c848a1208aaa005a19e12183121989b466b899066af9b6661b88fe0b782ce1c79535198c53614182cd185c0920f9854a052855212194f90b3c48a1208aaa005a19e2ca8b2e6b19aea6ac9afa121845a209984644c86c267888fe19e952509ec86601d819a7619189044cbd62f4982d005c672005811209e8f6e2aa86164a3411309e8f6e005826e198919644a801609b82ce19891963e68b2e303827a0288aaa4a38d120f98ab22ad8b12267814a017927a044873a114a2f24978f826a6990661b90921fac2de0bb466300580a22aa928e0f9848a3c542cf196864220d826e00587ea02883e62ad91960b384ba044814a01742cf0058f9a2ca8b2e1fa86421b0865a09e82ce8bc94ae1988dba3e0914e17d46631989a991fac4661188a5909ecaaa005928e09e8fd2385873b0058aaa95686523448ab219682ce191848a4658452497873a1fa9a991cec512198427b09e86731248fd109ec27a3f4461783682b109ecaaa00586aa09e42cf2c98aaa2c48016266919635b867109ecab609e82ce18580160288b2a2cb873a14a93d6538857e96a473b005848a2aa928e3d98e150b3c2ce09e86422cb80162aa8fd2956a10a2498ab62ac86324a38d120f98bd21198d6e12290e23e6902e46586721ce8452497909221588325e551972aa86aa3d9502f674945e54ba40a19f8d261f19a793e6cf9a69a4fd300580a22aa928e0f98f153e6dac62aa85121aa9ae13c5cab62c4816e267927a0174d275ad86da55442cf2aa8016385928d09ecaaa005928e385827a16c80160288aaa4a383e62ad8b2a2c48d263d986621449ac66ac899e0529af20178e8a0b3927a11985f619e99e1349c0161ddcaaa1aa466300585b20288aaa4a38d120f98ab22ad8b2a2c49ae26af8f66267814a01782ce49e846611499fe424877509ec0162aa8b262c4827a349899a1988cd5349c01609e8aaa1aa9a9909ec27a20d9a6909ec27a1fa8837198848629647eb0058db20288aaa4a38d120f98ab22ad8b2a2c48f66267814a6a2805e0b3927a11984525878fd26a8427b36c827a09b8bd22ec8f9a2f5853669c9a6214a80321d7871e5be427b14d883669c40170058a99042c35664d4017005809a40b83e62c98b1204291963d99a4e0528f16085822e53e8466252410b2c98b1209e801640b8b262c4810a252893e0d5822e693812d042d02e0f98b262c484965588466250a55208785a1005d02e2f58bd22c98b2a2cb8b12005864619487ea349894a8428a9a556810a12280321d78f6669a9a62119811e517871e1b0921e54c555b3498b122c9894a1fa848a69c4d2734985420058d261218d0e40b83e62c98b2a12584624548d5a19c95da1684d272a684860428f651fac01619185b2556810a00c8d261fa8a9955ec16a0174d270f995da0f7854213d849611898ea6ba9afa6ac98aa6788076219824e04c8d2696c555b0428b122c9894225285b20f98a9a3d99562087846616850432f58bb20d84017465801604280326aa90426c651972c98b1209ec48a1218949005c8de5568ca66379a822af80764629196877908e637827e09e80160939a6218d9a6a51784961189a9296b99d1556c10a00c955a4109ae9556c8de55698ea2af8076467906255e8f1608d993555ec10a024902e2378a9a3d99352341915262a96421688462611555b0428032410c4f62a6410b40b83e62f58ab62c98bb22c49a4e0d8810a686502f3858f1629d83e62f48092269902e1258492119848a3d9814a53e857e7079041497c3126c19a7244c9b1239682ed410c8560ac502f3c589a60248e160f98ab62c98b1225284863d9814a6f8805d3c5cb262c48942125893d37fd55a64d4bc73478d327e884667b646ef1bb90823744b8b3339da12cecb8a3a3a53d1b9d50a14286e5047c6fa04746e737f9bc517bcc2260d411f09b85ee2178c2204790424af8f924b48d06308a21a1f4931917bc11e09b885e30892be3e4885a2f48bc60d586e619b411f09b8cfe4978c223e1811e218a41e215a1360e9834e2ce86be454a5fe27485ee96e935230f809213c8be517bc9d22db957a000817f05fa1ce6a384f668f417f00c84f66a2411f047884a949411f4978c223c583622f78bd605f885a2ce8cfe09b91523e185ee8e88566024811e2db957a55c4f1705f925e)) (q (ReplayFast.packedGroup 6 0x407915d067cc228ef942d020c8fe783404b02794c1003d3ca0038c0201289a66ca836e29e898e2678a668368976088855615a85620c68f5e3d58fb21138136061816e1848c560d5988e020825a1ba819d020d522120849a127a5e619a8d9e2a48ebe0209e8e3849e41096c63200f825a236951d184c556722431b3108fc62c78b2a8a28fd9088c36e012a4fa0038a7a2698a66076831a836844e04d8221113c136527431b11a847211682d319c8a91088c04a076800e29e899e2698fa22bba0da25d988e088848212284860b4831a4c883cb3cb94f50c6c2ce0c68e76434431b0bb8b523848f2e80142d374597067ba87ea56142cf8188e12811422397982220208ebe19b849e3c78a91088de9a7939e427a78e5235f9bb66e582ce6f24083020a3862a482229778d2a432a1de63f842e36782cf02996b1088c44e7bf408367585027d4404b003a0da30089760db8c4284492923198b122c78b222e18232523808206183560d38dfa0b483da3f392b23f0949e159855a2f68f5a0b389ae3dd93260128d06330a5e6088831a18486160f2a0761f3a04d185dd3a1f39d49184de8e1f39e9d0f2cce6436919a2229cd681292027bc431b7bd9cda7a4920281642d30038c024a48b120db8c6608c948e2e18b1e2c880820d38dfa0d58186844a0da25d8c4215a8e46158a2623f1949e2f682ce26b86124c9804a34182d2088de96810a06a750822233942d354f8f1e126a04e3f59c4d0b3c9b6983a19e5918a923c791e1020c80e3f38fc615ba5d9003c0828f48b1e2e08b8600382ce16c836e65aa32294883c22f0856a391949e532a05680a9c6a20a83c9003c082844a3d22e0964a2e18b1e2c682ce0db8fce4aca2be3f0854e2ee8bda31989ee08c94ca2d3996a15684da003949e122a0567bda03e73ea0510b3c85e1988f46520915258a4083310861610681da020885e2748f468a283cd076c14a1538fca837909d020e5220b3836e1858f72106823a30281363eb802e1af85b202086ce126846a1278a92076880e15987fa0b483ca0c6965e3188a8a2c68b1e689431b28b8c0a08e8c423e88356315834e0c691360258fb6547891678f431b0c68cd23339eb50f2dc6a2c1956a2778766210431b4578d1e397831a49c8e223619e5e74887c27b5431b34790268768d6a1e0958623f9f09076e5220db938e076a0de29183aa32483c9020c2ce1858f7208e802e0c6938e83780810c6c2ce1858f721068c0a08e802e31085661fe996602383568e8965e3188a8a2c683190b3c6161068c0a08e8fae31080921229a4e11693528e885ae3ed82ce10591f5185c23a3eb855638f856a3918e3258f8a8a3248b824c0a622198841600b8a9218586733cb9049198c85e33f9c71185dcba0dba52229186ea0f2c3ca18c870e14e8a1a5be453b4008aad0f2cb062e887a6277436f1be836d0eec11e30089a631943b308ea3210ebdcee737850672d436f1f883c6216431320596a90bed3ae3a48fdd0b3d1da356423f7e69c067e88e127b641973698d8e55d41134009016540410b042946a3fe82ed042c10a51490160bb410b0278e1a51b40db02f805d027cfa21c18c4a3f982c5014c10a0be809e0148111027c10a02782ce4b380da4c2810a08f92c62d98aa221a81964b8a42235592d50b3c10a0b382fb40692e10b3c0da4c2a296044c1124c1423f08f92ca04292c21f7836e027410b042823f4b8819740592fd042d2f22198aa221a810a4b387d64b28c364bf81124c192a20f2a66e8a5966a4b18a02640930a4ba82a23bb8d662c341133fe92fd042d2f22198aa221a8c0a0f192fe99b94b22d680da4c283ae8a392ca4b1966a8c88c3641e92ea28091a21ae40db3f992fd027cffe4c140770e783b20ed809a0f98bce2ac8aaa2c994b229782fa57680da027807663998de643987e20c8d0e57781a25d989fe3908e3632f409f0ee800101dc0da0ec8aaa52c8a5e0f995da0e783ba0ed82d60268016867809e6a09a6a6aa989a01d827e4208c162aa8016867809a6a0807621993ce5778196191824e698409f0f983b229795da0ee809e2aa94b202698a20428e1626985126b8410b2aa94b202698a20058a95036caaa0ed809a2f48bb23af8f2269a9ac63e4883a3de9781027caaa0e783ba0ed883257782e65de409b17984861208a5e027853612280920f98356042809a1418032152814a15494f9026c09e0d5848a036809a1208aaa005a19e6d19ae26d9986e64188fe0b7955d042c09a1208aaa005a19e6ba984644c9afa23f955d027c53603690421968662185809d036cbb22c4810a04483560368c5d044c10a0b3811212084866108aaa005a19e6b4810a026848a11680da08f9ade6769ad628e94b25ed8a4238442cf12084860c4809a2aa80168678bd62ec955e0bb83620f0848a03694b22939b5200388fe6d0411312184820f98bce2ad8b2644c809203681120b381d227c42cf0268aaa042823e52c853a1168092121848200583e62f58bd2) (ReplayFast.packedGroup 6 0x7e8887a02486ee7d184fa81880fe4d483564de9cde75081ee18a40ff01b80de21e83e62698976814805607e8882467906203f964203d82de73780a675081420a546ef02494120d5897620d9d410f8c45a2ec83567be86ee81a83e273780ae01b9d422b0827e420a1de1e08426819867e15aa02d1bbc65a1919d421bb9ff50f8c0ae08c8092159935280b89760d5867e1549d420b78712109a06a43986468629ff651583e12ecc2de2d9c3567504b5b34a9de235a475733c93aa30b87552d4c84223840db01f81420364a3f2638a3d272c9ca5474517145806a73692027bd4b0f81685167b04b0774e9d167509cfa7514acf74c9d2a1459d092abc99e02594112a8d5465d9974258695dd297ccfe12f4a5b45296151acc0ee1ac4a537449d2613f9d491dacc064a644bf36687690d1c4ba11084be10591ae0d14a3b8029f8e13d9f31288deb26f44a13030805d1f5c9a6265816e05e8c223128c3a8c883c665a93fa836834e2c48b1e2c59206898909e1f582c61e585b6284871e286ce420f64a132869f5927bc9ee2849c55286c4f680a4a1381e88fe82049ef27b9c52240a07d27bc8f650849d70fb8c9906bcace54641ab4fd93fe64499261429935004c1aa00481ad271d086973461f67195b26a48e4e6a8410f043861d26dd86e1449845266df1a1419f9d261c5121419d19260c4f6700497b74884f674c49172369406144850639e9f19236c8da3a29281236e05239f9f9d21adfa68188e6681b483b4a3a2e286748370b787111a2c0321a284f632948177329cc22b09c7d1ecce7a3a59fa51d1d85e1d29861057cbe22f28bd62ef8746057462f18b9f7d1d0cf5e42746f3308943918bccba145850e7eb401f3a7801d18acac252c425b1258d3a0658e49075c5b220d95760c5884207585b21f1a505075c5b220d95760c588420d6834e09688da05e862a3d79a162fb873a075858a16e8a21075c5b220d825a236834e0c59576210862a3d79a161ce835a2fb814a1fe881605e81861f382e641c91d24e08622075462b16c825a236817a55d814a1f5819e16282e618aa0b6474462b16c957609688da05e87d616282e6052819e82d95e5096c5b220d95760c5814a0d688420d5834e1f38c4a0da83c248b886a1f582ee1bc82c616d825a579818618a85f61eca51615f87421609a1620e462b57984e649f862a01781de5db91b25d28b824bd862e4ee8ea6544486b16c883655d83162108f5e8a2886a263948d21ac5b220d95760c5835a21087fa0d38869236c5b220d95760c5835a210834e96887fa21ace8269748430528ace427a289096c5b255d94122e9947a16d81fa1ce8842025825a42c811a12f91c615c857a15d86fa17da5168b495e654a87b283786f1096c5b255d8ba651e85b621088360c5814a35b8d724eaa28a2b38a3e48f825a29aa5b655d83168a28dae05286fa4318855210c3560d38a9690e922e03b82ed1bcdb5e5e683a61bc82e65844827209850e1449e9d20ecc4a1ce8c5a97d945a2e082c616d871d20dd4d6536482781b850a7b248174e48df917bccfe111922a6cf459b02f80c616690fe16a453f49f86c9103c53e8ef40273b7a0da3028c3a0da83aa65aa6220098e1605b89a62c4840e50b88263e343b33508fe6405a5a230183b23a48e5e3a38d665d48b8288598da5dd94c2988873257b43b30ec8e160ec901617b8fe201245ef07a8fe6405a5a20ec93ee35085ee57b83aa65a818205a965e4d58a8917bcfe65139016205978696881365558a420ec8d4230182a217ba21634f80ee21f898640e45ef5138a425e18bf22a7813655593ee3019776256936e5d48b8220d890a1fc93a232885ee1b696ba35b8e2517bd7862a7944e2fc8a425dd895a20d936e5d48b724fb85ee03786aa4d648378ef8f965bf8f36371481796899f235045ef5dd81a249892ba760878a0c789825bf43b30eca5a235090163f985ee8368d3e04d88163b7816e555a3be530819e10280ee5bf85be5dd86b257b836a0ea8026209c65a19845ef3af8fe65138dbe968901617b804a0f098f6947a32234f9786280898917bcfe65138dbe9688d42301901617b83aa57b82025dda21634f89c6578978517be5a24058fe64a1965e5e195e234f43b39688d424058fe671b8f8e46d8f4e3d4985e209a5fe51382da9098d065e1a53e0ec802e53085ee0d5866e19a88331ba863117bcfe6405a5a204d9556350965e17b8d3e09980ee64a43b30f083b1209cd423e388173f99016968813655589a68368ede65a8d3e53095ee4db840a5dd47eb7d59bf623f9f5d1f5c5be16e80491f3c3e60fb95751f0c9a621747a74a799a91d6daca318474f2049436291473b4fc947e144850a7af471f4bb976e293973d1c3cd8e48a41d30749b3201746c3738897a73546bb1fe9cb919ec0924d446733d4909d06fc35a873986206f4663367956614584fe70046175ce8a125cf46131d3979d113c35a46a431b7379cae53f9cfa735425b0fb84e62944223))) (q (q (ReplayFast.packedGroup 6 0x437866e423921635a88de23ca0460228d0a22a813e0168aba0b5824609d43fb7a683d67518072489802200d9c468158e0e2f3807e03682460fea0628a68cd2347a5de43590de19b908e4858d6a23788f28f0a0460b58d0a22a8aba09d43fb12895750f5c02200d9c4602f835651987a655d429f0fe9e9900dc0367e9a056008829e1549e9a008855e7bf806a7d280f2147849e80440f317890f24178d8602b80fa03c8a1e29397ad0a7de9a01aa056383a0628a6908900dc0de00885b255d803615d84b100dc02216c95763879e9a81581fa01a8f9e23788f68118cf60258b8a22a40237a69ce20089fa655d8036711806a0a7a05626f8e720049672447911685a921231ba585004dfa68158e7273881ee0528e0e6c19b0e004851e80483d67bf8f9e5b7890223d8d7a818a04613a9e4626a89921cf43d77e9a05639c9ce226f81ee3838bce6c19b0e53989f62ed8bda2f791360f540138158e7226f81ee02a8bee03c9efe414905e41a9212448801231e85d21e8857280c429f73880227e9803671181ee7a6806a02a95762f3829e0b580f241590ce0128aae11bdb26811429f73880227e9803671181ee7a6806a55d8bce042829e2aba04633a851e804846e257451f0b7a1e111bc0227e99ce200d9c462f395762ab83d78118e2e11ea0610a7dfa601290ce4468e6e59c403701f80227e99ce23838bce00da05607d89be39c94e683989fa48885de23596ce04a403700d847e521403700895767389e9a2f39efe02c926a43990ce00d84028118dee267892a96fa062014cf1e81c40372ab982a8114023738802271180361489f4a88e9102876846e3054037383802271185b27389e9a6c09b0a126805211b84a2804a0568a69efe81896de35e8d866b69f4a1478b6a3c68f2623c88ea0fb9416443903281ca0460cd829e1a08d0a00d85f5014c0227119ce27a68bce128a06211b8cd27bf83d61af885201443d77389efe7a6899e014e04601e9201008c0de008404b40da06237b840281140237119ce2317802207ca0567a6806a012847237b9efe603a045012de9a7389c46317802207c9e060d59d46815806a02aa062334804a11aa0120b784064fa90d623788fe423a0463258aba91a404b7a6a0623349c4601a895e73840237389e9a2f3800231281360428022003804a40582c5008c0022f3805202a83d61488e167d28132442a23a26e89be440a05685a8a8a40d8b82597a0620d58dee751932a00894b1317c0020f19e0530dc0b241b4c171e09efd1b5c5f624086d61b6a59a1744c0f33c8c2d2cbe0620e3a0462678b2d2fbc0ae3624bcf7818bb30f080012e2e1120004b6711d9efd2cbc0de818841e34a838e63f84ba81190f68699216237865235a8cca81c48a723788fe229a0452acc3ee1f6cf5e3019c6e6ca8cfe1f6496b1fea4fe1f6421b02f821a5ac460734a80b21a1860610b48c30ec8ef9220cfee5fa4837020a5fd1d6cbae13c94291cbcab213c83ee3668cbd1a5c16206a44ef79a84f654e421713c820b8a29881054d4463fb93e1020cc223648d9a363890a376811e02082162f58bca0cb83360d486c61afa3a201f809202586961cb99560828c4a0f3875a6599436127846a13b815231a83b20bb82c62b280ee1fa9c3613f9bcd1d6c43a1ba87591a5cc2237686c6020817e3658d8e20d8b1a1cb85661a5483737686c6020817e3658d8e1cb85662db896a5a7472f36680822428dda04b86c732c82160cb934a0cd8d8e87c4217376811e308821604ea1cd085c17e32c86c6085822e0598c2202083620238ab653e843e4d246c730880820d8808e3648d962c5817e376890a36393521a5cc622db421f6659aea62a9b1260a99e1020c17e376811e365890a3638d9a3648cb2308835608d834e00b872e2c5a1ce50380321aa821e13c808223786962db813610683b20bb86c6126846e128883613f9ac63cb9af920dd9a665b99b62e298851b1cb26252849e44c84fe63498260b799891a5c4f22c98b2a2cb83560368566157894a051849e1b19965020c23613c8b260d58a962a2813625a8b4e159855e051841a2ca8b2e96a869650d9b2e67a984e6c89b3a3338e5e020421f2c98d8e087801668a417f3658d921c8817d1e7c3520d588c11c8cc22319834e553417f3658d8e05fa13a376811e2428d9a3648c2204ea36e1aa87220d381be2c58b2600584f224f84a225047233658d8e05fa13a376890a3668d9232c8c221c886be151a3f655c809247c47233648d96376811e04e84aa32c837a4d241b773f879e76a417f376811e3658d8e3648cb204e84aa06d872232c8d923638dda0478836308890a04e8d9612a81b605f834e0248bd68e8837a47c417f366a1ce026817d20dcdda32c8d8e3648d96047890a366813a12a81b6968841a8a2957106dc1b605c85dd06dc5d606d85dd1bbcb3212a8ec518ac23623843e348d9cbd03fc3e27e8806e037887a03f823608380567379642415918e2af8b6503fcce23af83e2) (ReplayFast.packedGroup 6 0x49f86ea3c382c24d78a1212d40270bba0da5db974a03b91b2009415726989961c8402700995e5039c9a655d40432348041033d29e38540a33d18721027c3f219a408b3ab86323b5863e115408728a9635016c15e1d14053281895a22d8a9e2fc887e25f40233b8a3524ca40130a09985001cbce00180020048c0a6ca836e008877e52e402300080123029b2a0018bce04440130008c4a00182c631783b1001c00201680127e980527389e060d3802231581ee711807e3028136001a06e2f39b066c38086022812a2a280c23ec9a15022cc5e04d8c0a0149ce200880127e99e06315834e01680860ea81ee711800681b9b066c3893629da0620418e923eea03220b95e6068976d021c0127e981ee711807e008800681b8bce6c19b0e848825a3468d52352a0627bf80c296c8e9204a90f6237892a485a0463338d69016c00681b9b066c38c0a0049fa60149ce2781834e84383aa0088c5607b9c4601f8c5e04d87ce2f389da299a2163918e422f98b4e04a80c23ac8cbe0399576138858280c83b21e5405301483aa7814053008800681b89e23028bce6c19b0e0508a3e7818c560d3a28a48387bd008cc5e0049fa61f3800681b8bce6c19b0e81581f607e9ce27119e06050807e165a03200081360d3835a0eaa3c2843a58a2e0858639089e627a8e4655d8496818893e1ec8d124ce8795004c0127bf800681b8bce1559f4a781802271180ae021a012014808a1228092818805a34a935273883568579d4643c80660b7905e03e88de23f80a1022c02271180860049efe804800681b9e9a12d806a15a856e80c9ce219f81f21c6a0564398dee05540530049efe80480ae001a06e1559f4a14d9e9a014a0620229ce2159a03219f84264ec90e5022d4c607ca04637ba055021c49e0089c461209e9a01a80127bf9622818405b0089c460049efe001a06e25d856e73882ce07c899e81540532279035012c1360bb402312684a23214013001856281b40070088006004845a016401300180221169fa6012a05639c80060088462117846610e9c4680486d68184007012a0567bf80ce7e98e72016805271192320228006012a0567bf80ce7e98e7201680527118bce15f9f4a0279bb5001c0527119efe033805a012a0567e98e720219ce25b78c3636180060049f49016dfa6021804a81580223838bce07d81fa16d80927389c46781814219e80be01682fe5b383aa499a3c1033c1e20339c46012a056008848a818a0b2240821a73896de30d8c7200198c9086c02207880ce711804a81584828048bce154851e7d2810a03c828e0199d45078c0ce711804a815802207c9ce278183561549d461209f4a019a012043c2de03c40cf1218021028e1a681140872a68021012c0222a680220289efe119a0620149c460129fa602181ee7388bce19e807225da04663c8cce23f9dd5028c052711804a7e9808607b9ce20089e062f385e2439908646380a219e80720d589768119d460b3888a124a07280486463749ff9028c04a7e9805271183660149c460129fa602181ee7389e06028837e17890e686b802214a9f4a614870a36181423178bce6c19b0e1709bb65eb8fa226e881296e80ce035810e3158b4a20f86a6804410f050837e033868e1bd8356385a10a2a140a30129fa60149c46178a1de44581e280c408b20ba031021cc5e0149c460129fa60088e0e021808a1199efe39b9231022cbce21a94b9021c086804804a20f9fa5021c052711804a0088e0e124845e21a8b2e7bf405b09b80860f9814219e805a1a7a58a1f783a6282405b8f083b604340530088496818848e270404b0088482121848a116a012711a0627bf80ae17890f2417804a014a04623f925a5099d46196a071014c0220288d12229925a751865a014404b0088486711845a7bf848a25d899e0b3403704d8001008db0e6c18bce008803601695760509e060129c461f380da09180be15fa0320229efe34c9fa67a68e16214a04633a840243290de8779216131a0120c0821a23789363eaa061091c07e0d58ba60d38842113874a8c399869628a62086404b0229efe00880367a68bce01a85e201290e601c8157433846d04fe28a1d28841022c022016857655d404b00d9e9a178a0d2012405b7a6805a711806a00d80222f3855e7bf85e243990ce012846e01cc99e0259351016c022126a012016855e1599efe80c867e17da6521ad861a036405b01684a2818405b383863900dc036711805a1268036711805a2d980228158036711805a3839fa639c95761299e9a8188cd21f380da01f814202f8bce6c19b0e4dfa3c22379d0659591f225d869e30781ae15f8b5a962a046094a30e1d29135016c02200d9c4680480be7a68bce6c19b0e0f59d4601c83fa055824609d8ce60a7840681c8cc233aa04624ba55a022813e2b68ad601682b6919830e0d394b509dc02215d9efe7a690ca87791720ff42470fe9e9a0f59d4601c802200d9c4602fa0563838bce818a29a3348d1e97790d6)) (q (ReplayFast.packedGroup 6 0x1e547af00287ad215c00a71748530029c69212c00a4f7483f002952920dc00a5d1413b002813920bc00a4f8481300293c51ffc00a4b747e300293311f7c00a4c447d700296b51f4c00a4dd47c700297591efc00a4ef47b300294891e9c00a52547a300294a91e7c00a51c478f00294b91dac00a5d9474f002976d1d1c00a5ba471b00296a91c0c00a5bb46fb00295451bdc00a4f446e700297711b5c00a5e546af00297811a9c00a5d7468f00295511a0c00a5a2463b00296e5186c00a54c4617002938917bc00a5e745e700295e5177c00a57745d700295bd174c00a57a45c3002950d165c00a2044573002977d14ec00a5e6453700296f9147c00a5bd42bb54286e60ae44e362d985911bcaaa005a19d118cc0a0ac444f1ba866d106ceaa8c643fb00284ce20490110fcc0ee027418f0029549033c00a14e409f11380ce02795f206382b24d983f9027c44e02784625ef409f113809e5c280ce1e494020638f4630882b204d82ee3e286de42a82a282880de42e91420fc85f6176841e53a85b211590c10fcd9f6063c44e10697c1027c2b211b809e0fc844e10697c2033818e30e90025ef8bfa510446f11380ce10697c22b783fb40097bd027c00a033844e10697c206387fe57c94d20fe97aa40097be2ac825202743fb11380ce0fe8dcd063c44e106818e5f0446340080cd115c76637a43b300283b1113d01603344473fd82ed106cfee033415b30e8af9033c2b2002815a574813655080ce5ce841a0fc844652986160a8895a06884565d3844e3d1a3b62c792ad115c00a3fe9749111c00a4ed83c25d28ffa111974e51883cd106c41a002844f5d284470028d3d106c00a5d280ce05695d234b94a62478ffa5d3a52271c8cfe4ed9a2e39184465b892b2495878a0c88b3e16f89d253c89fd033c00a033974a0028bfa0ec40cf002815a5748ede529974a30293b60fc871e11397521069b2a3798dda48a92b238380cd106c00a106444f002974a3e883b1033c0ce38541e31db8005056c00a5d28c0a0ec8ffa5d39b2a3d181e2056441b80797490ffc18255e43fb1e887921e697c25c697090fcc00a5cf90165ec43d731282b10f4c00a34943c70a88a2630aa3750efc2aa56743bb7728efe73f43b700281ea24e871d097c33609743a750595750e1d1f245e437f0cd91a5070c1c2464436f74a997a09386ad03dd57670180aa06480f60a4835674a997a49690050d9df3e03c9ef10b9c2a289742b300282e60aca5a20c0cb92057c00a0f983ee05742e70b9830240585890c0d01a0b9c2e630883023d1a5223e48cfe20d800a0b983023088f463e4a5220d98f064d192550d9c00a96882e60d9800a3088f463e493da4d1436700282e63088f463e4a52233f93da3f0808248a430f310841a3f0a1ce48a4303002a5a10b9c00a0ac42b709682de0ad42d717584d909dc67e19d9ee509bcbe63e19325002e5261f18386002411f622941d033c5be1cc408755d94de0c58b51002c5e600282d61be88620e983be09d8d060f9811e09b8856091878a26589a61f887063d8926e0c882e616285be02180ce234a45d0b5c276002a62e341811e307826e0d386e23108b9a1069325002c6fa0b585e609b827604784f2022800a21842d76178275002c9a626b800a0d5a2563dd866d09dc5e609d42830a0800674784fa74a42cf7cb84fa7e242b70ad898270542b714185126fa4283261897909dc6fa21888560a082760e987e23fc429f374981649642831798c226ca82763e3828255d86fa19688628c582e645d4283308930e09b42770a085e6162826e0008fe61be8862215825a0ed82750a0c26e505814a3698daa067924e1b842771f487e25b486da47e425b096850613d9f91096df0e1449f35094e21a0cd98a5091cc1a4b482463b38f91091d2d245fa2a9033cfe65f8408b057800a3858c1a05b8186091825203383a60d5834e19b9226197825a55d94ce6ca895621289660228a460b095ae0b9926d096c2460338356197866e0d3818605b815e0028e1637689963e1986212a84f2357884a02240cf033815e0918d5e21681860028e1630687d23da931a0d48f860969861094c15e38583c60ee929d091c6fa057421b8149f6a13f9eb9057c17a057421721c93a61d993e1057c09e0578de6376800a3858c1a269899608682463d18f9200082160028f4612a85ee918896a09499660d593fe096cdfe00c4253126849e1c09aa60f4957221b876632d4247027a5a1086c09e968815e3d1993e0ca8b35027c21a0578de60028e1630689a626593fa31980a21c88b120d5834e3d48f86027931619b824612786ea20484ce1f59e69091c21a05789a63068c660d589961c88f8619b93fa3d48b8626b816e028a0da385824612696b2166a3f220442471ba881213389ee0ec8ac9086c78e05741f73d28f8695141e30da89a6265879d057ce16533800a3069b2a3e58f8e96883b23d48eda3b5a0da054876a591816e0618116110929e0d583aa315874e) (ReplayFast.packedGroup 6 0x40d3044800a06284c6171835600180d251e957607e858674a9e667ea85760198cde7b680e363085e1034c11200284c6171834e0d6835603888de00187ce005813a0ee862a0a081fa0199f1203484921199f8a2169eda02b80f20a7925a7ea8646415a10e7eb918e4c0878610691367e640d3044800a13185c60d6818a19e813a0ee800618a81fa0d580e2005834e23787ce01589162249136034a10e0e7845e354841a32f439f7e89eda77c8819034c006044800a13185c6062867a04e83ba18a81fa7e88cc62459f12360835603888de1a79faa4088bc63df9eda49080d2117921296e885a388839e19245c76ec81fa76b43bb0388112002818a19e858615f834e15d80060ee8c1e00584c61f380a6139877e12485c66729a0217d477f01584e252f45c700281fa16d84927089a021df8779131c0e22378112002818a0019f9e70f873a77f84fa0d59f4274f858681685767bd80ae17890f243d905e485925a3dfa00a124a051038c112002818a001809e21a858a13e84c670f9f420388586816857615f8d7e7bd891a80a44c7001811216284fa002886a06281fa2879846612947a1e99bf26ec8586712857615f8d7e6f79c3634c993a49ca1da17184c61a19c22706849204f8992015458b002886a7e79c0629280ee0bb8136162486b16f8a4e7e74113044a176000485b001862a0a082de0b346c763d800118adc0613e9bf1044c0020448a7e027817a08d86c618a411305e82360018112948862a2148492683411331281ea044483b7cf88f67d0481f30180011ffe36e4a347ef6119aea23f9af91eccede000470716d85be15c44577ea9f9635f8e52246429f74a9f820a79f890aec13a48141af16f85b607a805620b8706611984a0ae89a2269800651e84fa6fc80a6000845604d8a768b685e60bb809e46c874d029c14a06b884202942bb61187a60ae80011e9c00651e84fa6939bf10aec85e020815a97f985e34182b91c1c5be00087061e7a0da02787a303b80491e7c1ea1af9352302813602382ee0da80ee96e878f885809d1c1c00207b85be16d8056280829262a9cd67378c5623f809e836924a25287c61d388b28d1895a04d83aa47382ee17991ba5069aba147815a1b546c786986a36ec9e0223f9df91a2cbfe701464f2e0a3d116edbde7129c3e2959b9116acf2e71044eb762835674743c72c98aaa2b843bb0ee8e8a3959fa90eedf9e396a0590afc3ba750414300e81420af43bb8108ac281a437b8b88e0a54543333f886c697f417f34089ae3f8812605fa5fd08fddfe77e88f278041b77e79fa223c9f9906cc0a61188361029c0921f38bbe0c78bd62f28bde2f883320ca832e0cd91f243f84ea0748c8e327995606c8492029835237b837a0e0800a8e8966e35d888e15f81b620785be16a85721d385e61628bea0f141b706d9dc676e96860bb40a70d483320cd81b212480921f391f210f80a643f823e06d9d7276d9cfe6ea9dc649a806e4399086973827e76986460ee42d77b69faa49a90e6421a5ce09f9f82191997908fc1b212499560b5809e16a9b76144823d16ac2ee16f800a63d82b10b5c3360cc84ea3238c9e95281b108fddda74082de6ec41b30cc80920cd84ea32399562f287ce47c843e35e8bde0cb90fe07480a60ca8be22f58bbe0b584ba19386528b2823e05e81b26488baa16a9be2216809e3e885ba163851278b8d6271e9be63999b9516ec0060ce83926e58e5a3939fa10e4dc4a81288fe819433b6f79ef223f9ef908fc4ba194864e1b382d613a8d7a32a8c9e02990fe1f3800a8e889760e480d60ce8b1e3c4a1d63e885ba21ba19e08f85be16d886a227884e3b09b9681d45bb1fb894d0e4c00a0a48baa21b87ee225433b3ca857e30c84ce0ce886e77d433b2e086e10b5c6ea57340572518056027421364999361449959070c16605c81c20fb83e63f898820ca99320fb83e605e81723f8987608a823a084833a2c88b420e48b7e15a8e0227e82d50cfc68e1db86190afc2be0cf4383382883900ac4f246586421a2400b0e085ba002802a1ff90164be402b00a870d16ec70631281130ec82c5002c11200244571fd8fe90e3c8c6027410b2e0809d002c00a1e3402b1e2802a20187fa1e7402b1fe93666de84566db878a201813604282a242a923a42d90ba840921a450813604286de71c8ebe3d18b724d18b9237a99f23f0802a16e94b23b985f68f88f320e386a1115d3661e288061fe879e405947617d949a11596991e7dc723af93663d18136042879e1ec87a64d18b9267c8fc21e894b22c78b3e60690b642ea10248690a28ffa3e26338ea2027887a594480f2038fe922acdf625c92051c3d5d671c8cfe898870e8c1477f04d82fd002c00a1df40270028025229c00a23042170028215054c00a05446130028611227c00a2a8471f002871d21cc00a2a0431300283110e0c00a0e0486f002949d21ac00a2bf42ff00282fd218c00a39a44cf00284cd1dec00a1de485b00288b91e5c00a)))) (q (q (q (ReplayFast.packedGroup 6 0x20c9c1907ec0ea70e807a33a806612784727089bde48084066e490ca159a1de45c9c35034c0fa03d80ea019822201580d233b806a127847201c897607ea03e06b9ef507ec06a07e82de0d9806a33a80e323d8951034c0fa03a822201580f6019826a33a847203888f602780ea0158cee01c89b203440e301a80e27bd422303e80f603a806626980a601c8cfe088a042093826b42b9d39093e04e0998ce6432a1de63f9ef211a866d088c0f603e89a6029807233f8cc201a8222099824e044a06a347a5de43792160a9424f01989a601c87c22079b5a33f823a00280a603a88de03b88fe0c282be04d9c721be8446560422302980ea088809e23f9d420d586a1088c066269807233f823a0849d4e019823a08480a63c79d41084c9a600b86be3808356023805e4d4814e5978b6d044d1c233940fb03d80ea01980061988222140800203e883a193809d03ec006394800208e800a03e809e29d879e0018e52000800e04d82ee0278a2e02a9c8a83d83aa13a8e2a0b78112412849e2a440fb08e87a200240f703a80666f29e8e7a79e4e219806e36183de03d800633680fa127847241284d602b8d3249a90e686b920a0848a2e16b8132512878a40a83263d085fe1cd915a3ba8f222a9421379380f600180fa0199bca11c84d61598a463948fa66ed40fb03a9e8e03d80063369e4e6f280662a488fe3478e4e7839e423df92428649212361843a157855a17d8e2228b8a461ea944903dc0ea7a39bca01980f60159e96269807233f85cd03dc0f60299e9103dccee01b80f6729855e1279d5a7a0835603e40f707c80f600241fb802a0068059e167ba41af178812733a98c1047d1520228349043c5ea01940eb06b809e04780660438126267800a2ba800600081fa155854a154a62604d82122c39c3e7a49ef673680ea1f94213027800a293931e03b85b907ec00a19884da03b8a4e01241af049899e26a80d1069ddfe07c9c91062c09a8a2411f0498002836811e86741270198126120928e4cf8066000816700388a5049c066025810e5048aea00286624d48a2e07c84da5959c8a0d59e3e0019dde2a48cc623780aa000800e0da903e39d8e2a044822215884d66b69da279341130018f7e3e99242291a1de156926a135410f025810e1b187b2228410f019823a2ec8e0a00040fb7439e4e0439e41034e22e00040670198aea000806603480f633b805633f8d060498082831816607a8c4a30e98f66e79c7229c809e0b18e4a1fb868a0e49206399985e94f40f705e833204940f353e873d034c0d2015806633b800a0008c3a04d8c0a8c88c5a0d38b122e091be873809e884a5fe21a858a34e83da16d8025034c00a01980a606b8066269885e020a5fe33f9fae45880a72698cee01ce5fe020885d019c112034818a04e80a6019846606980721a2809e03e80f603c9a4d03ec1a6062813a029806611980721a2809e034811203c867903dc1a67c483e204c9c0602a811200282920f78072062813a029806611983560a081fa0699c0602a9f1201c9f9a01b818a04e80a601984661a29fa203d80fa09e9e7a09386367e041fb7019f9a01b88667e8905241587b6463836e06640730699c0606280d2044800a01c899e2ab82920f8a1a64a3829a0d580aa237892285c86460a741a7062813a029806611980d2044800a06b80722678aae0f881ee1e940a706281120029a7226d8f6611b81ee06b821262a84920d58586497406702996da029818a02480d204483560d6834e46a81a601981fa267829a12e41fb7e89eda001862a73e9f99019c00618a81a67b680ae0a0806606280d21f38dee1248cfa216841a1c982d5069c00618a8282019818a034811200287ce13e81ee7b483e201c867a7cf81ae25d849233e885a10687261c49f4e4aa85e219190e62719f25029c18a02480d2044814a6938c1e26380a6481833646a8742229418b044800a001947a55d818a16f850e07b9ca616187ba209418b09a8112537831655d818a0ee9d2a07e8d460348aae7e6947a002800624c809e03b827e1bc862e65e81a641f871109fc3ba0e7847a197426b04494de0c5957606283ba74a81fa51e9e6601a80d22ab800a4ca826a43590da423919a10b839e7e0a5ce03b827d0e7cd460028c0e36b813e0e7442f74a9f9a00186f218b997a41f88890eec00a0d5839f15d829109fde6601a9d2a09a90d6423847a0019e66337806a17c9e7a72193e909ac0069589e6507ec00655d818a15e9faa03481122ab9e66337947a01a868a4168061062c0d204495762ab818a027868a51e9eda02b800a00181fa0d58292161857e11541fb002809e03b9d2a799806a55d800695990ca435a1de423827e973997a7e08cf23ab84521789fa9062d47a7b680ae0019e66337806a034811255d8aae7e6814a237818a595808e74a81fa2af888618ba5664fa90ca43685f2877a1f6417863e03e9f8209a80861c2860e31f842d07ec0067998cde01a919a4368405062c0d203cca76) (ReplayFast.packedGroup 6 0x3648d960658d7a8c482560ff813a52493fe00c84ca440a16a60791de64440ab04e83360d680ae32c95763658d922c580aa1c280820658d7a8a297f22ad80321aa83fe1329492440910685a916a02e8402477985502ed97e182999502bd5763648d963278c8e1cb8bae2f940ab55d8d923278c8e3078e1626b80e605e875a0d8872e2eba25501bc72e2eb820901accb255d80823238caa32793e622940677889e263969db9006c2b22389576052819e00688a5015c57a12c401b015801a04e957605294de21084e60d387ce1fe96a24e4875618f8345015c01a51e813a55d94de3028842139834e0d58136015800a1f3862e889866a07586261d28ace44d99822b088a65a88cbe3458d7202780ee55f401b01595762e9813a05294de21084e60d383561f381d6006866e19a862604f862201b93ba12989921ce809e01888f2660401b01595762e981d601f94de04e88420d58136623a0da322809e04aa132832801a8a89982018863e23c93921ce92b631580c1015c8e205c817a537957605287ce04e82260d588420d683c20d3820e08d80664d286220988b460678055019d57613994de1f3813a00fa1fe10f8b62015a0d63d48ed63b3a642114896d015cbc21b840370cd875d007dbfa141939a821400f7ef88fe7f34003003801e01980ea122805608e800a01a80360bb8002836809e03b80b9007c0aa0078066003848a449406b003806a196864202b406b01980ea003848a015823a00780924d496560538b6e04d80aa001845a12080ba01a8b060b791260bb40bb019800e122848216a9c2102bc06600380ea122805608e80aa02494121208aee19940ab01980ea003848a0158d062698071007c0ea019800e12280560078d062699151007c06603a800e122856a15b85561168482001831a0079bf27089bde7108d8204ca5b2439a1ae134872a1918f26713401f019800e03a848a015845a155800615a943202a84820269c8a04e806a0628bba2f8801e3288f4a3ad8f5684880021ad82768b68ba1007c06600380ea122845a00180ae120806a15a94320f999ee00786461ad82760ec85f502ac14e28f401f03a800e019848a155845a0019c8a120806a02e80ea019800e12284821168006155856e0c69c8a02a801e17e8356199401f03a8066003848a120845a001806a007918a467a1de41898fe0ce9ee64968642745406b01aa00d007c01e02ee04203fa069007c0060078f2681340af105800d01ae00673e9ee9007dcfa0669ee6190884d003c0660078562019801e155806a034866213580ae02e84da08e800a003849e15a8d724128a46027867e03b842643b915689140bb019801e155806a034866203a800619588f60279c8a08c8d72003c06600785560348662533800634e80ea002856e1278a2e15a904a07c8a461369c8a03889a20008c3a8b6800e02e40e30348fae0d680e220a8851038cd3a4a640d333b811d01ac066007855603a805608e856e00284b615a806a1f089a64af8d8e04781463808cfe0348e4a276800283881363fa809e03880ee70d86ea13340e30ec82ed034ce4671c8a8d01ac0ea019801e15580061988a921359cfa195401f019801e034855201a40d3019854a007406b01980ea01a8056007814a03480e21f089a620786728458f91038c06603a854e0019432038800601980ea015823a153800a0528002076819e44983ee3fa8c0a04d8c3a05282ee1e580ee139809e42c96be22f8b82836894a25c813e21489de2cf86ca1e68ba1038daea6789cfa6be40d303a9c3a6f29c4a6f7982a6e4406f268898e04f836101ac01e03a806611c806a70e9bca7129bde01e8cea154824d01ac0660438472127801e03a854e15480d2029806e7a7a04a739a09a8059f0280d806a02a867e630842501bc49e11c855203480a6001854e13085b235f80e27a39992666851a7299e827909e8a219806e336911202a8d32178867e75690e643c84320d590864179d0e0b7925a23988fa3ba90660928271038c47215480d202980060389d7617890e6433a565038c47215480d20298006337806a03880aa087920212780a6001a566436905e435908e0d584726799d167ba82de49688de210835a3748c967b98aba4e1898e58c815a2a540e301a9cd606b9cad034c00a069835603880063668cee97f897603d81f272980d273940f7979a03e7a49ef6816980e73640e336c80e27a494ee145a059038c1f27299ce61b080d37359e1672b401f03a80f603e801e712a04a0348cee33a806a01c897626980e281640d303a801e81280fa03d8066015839208e89a602780720848cfe294811281d401f03e80f603a80660349c3a6fc8cea36181fa0159c421f0823a2698d1e00b8e0601c8cfe713822211a843a156855e7089c360519b9218c8132706872a19d801d088c0d203e806603a80f607e8056269807233f9c4e08e8e061f09c3a01e8cea6f784b6088824f4809b91088c02e0198f6e03a9c3a1599352051808e6e69046)) (q (ReplayFast.packedGroup 6 0x2cd89960358b162698de636683ee01f800a00b85b616f813a4ce920612a80420f195da1d8871e1d385e606898b900bc026013802a052985e0cd81e626580d619c8b1626b89a600782ba0f18036027402b00b80ea009802e02289a626b899600a801e1238496027803206d807228e8f2e7f3407704d82b101cc09e009804e0028a4e2878a4a0c1813624e83b61d9971d00cc09e035801e013800a009802e057808a26989ae265801604e848e1258de616d803220d81360ed403328e803213d9f6a7648f260d3826e7dc403308f834e09b953d005c4962c9801600c95da27c809e00d85b613d871e6bc40372f58bd201c402b0098496013800a00780d63d4833600d82ba63b8646005802a027870601cda826a288f2368402f009807e013801e1af9656053807200b8f5200d808212382ba191801600a80765ac40830078bae13c920500bc04e01c8356009807e595802e00780d604a8bae13ca0a63e1844e07d4073013801e04b4027009801e03580723e59576052867101cc2b20098002013801e03580824c3808a1af802e380807233b8cfe71c808e47180a9023c36a0eaa6220238b22050805d020c2b20358f523e48cfe03940270f9804e00780d600980920529a4e4c3819e19c89968868336139813a191939e020986602640270f98002013800a0388d0601c89a626b8dda0918b9232880f202782b20ec8a1a14987ca094996a00980ee3fb80a103cc3e603c40e30359b2a03840f34c08945039c15601c40e3000801e3e3865a19483b20a085260ad87c9026cd4634e80f1020c01e035814a36686723e4939e11094e9003c9460278082026800e703409b23c89027024083251809e7f39c1223d9fc1013c09a007804e5b680d64b6804f0398002020817a97f8d0233b80e2007804e027858e043850a047404f039801e05e80f6013927619ca27e0388af21a5411f6e888fe75740e701380f649da27e19c808205ea5fe3408cee038801e08b81aa05880e6027823e03e810e23c9db6044c50a757410f759850a76f40fb758850a76e40f7038801e62040e305e80824a940a73fb85e5028d73658490aa14e409b0f082b1007c01e052809a02889a606740a3026801e052867206789961c882b1026c01e052819e007916e372985d007c09a029801e08a817a028808210d833205f8d0604c40a3007817a08a80a602684da04380fa044401f029809a0ac80f6022848a12180e202780a2044801e67ca19d028c2b204d80f6029808a038809e002809a12183f66f480ee00087ca26580a20ec40f70ac8136029811e04a80f61938b4d03dc08210d80a6026813203d8d3504cc00208689460279bfa13f8a2104acd0601c411f029809a136810e044848603ec0fa027a1a6007c01e00040a70ac812a08e811e26983565a780d608e811e04a808e0d5813e269807233f9c72029828e59593523408d0629aa0fe0278b4e04c413f2c68c6104cc00215a8eba158814612d86ea13387ea13f9eaa7a988fe6f3412b047823a269807233f8d0600b8e0619b866a1baa21a18c411f0ac8f8e08e812a047899e353412b128848612682d1047c00204d80d63e58f4e3e39b2a00283b20bb82164e7811e1228d6e0fc8661047c00a04780ee0278b82972411f4c8866212083c9044df6a8228506814410f12284d903ae0da0ac40e70718a6e03a409b043811230e815e28080e62588a1a077811e022809a105841247c9315047c55615489f5039c0e602785ea0028a4e043811204d82ee03b815e287874e1b7811e153870e220411f04380e6027808a122848212194f670b88f226b9c25044c0e602785ea0028a4e2928305043c2b2280a32a0ea8136039809e17a800a28d8a4e1f182ee57d80ee42a8fee5c49a2e5f640ff1d98001038c18605b83e612280e22de8d1226480fe23292d21bb40ff0388d12121845a0f9894e2c88f8e19686460e18baa15b84e209140fb12287fe25140f797f84360e540eb23180d683989f244f9151039c2b2280a2f9038c4861228945035cc060ac40d3266937102eca6a027403f137803d02ac59613384ed01bc3a2070406b3f8800900fd5763648d960658cb201b803e52480ba0ff8ab604e84622f9403f01b8fe232c8c9e32a9576378808232380d20d4835e01a80aa2ad803e311a1d102ac0aa03483560d78cb23278caa55d806e3788fe20d4818205a8d92365819607485462a3a3f502ad5763658d92034835e0d48b160d58c6101accaa02a806a034a53232c957601b8d92365819616885a631d93fe2ad843e0ff40d3118806e0608cb255d80aa01a8d92365819632380d20d382b230e836a8a28ab6038940a035859d038c5a6035c30e165403f00f8ab696e8c3e87440d301b818232c8caa01a836209791f20ac806e32c8c9e32a9576378808232380d2035a1fe19a9caa3b88b820de8dee30940d3065843e168406f55d8d923658c9e323806d02ec07e02bd49247c40ab02b80aa62040af1188c9e32c957602a8c8e0df870a) (ReplayFast.packedGroup 6 0x20b808a0ac83aa0da818205a91920a181ce988996a069810900cc032147801e04b814607886d5023c18600f882e028816e0239191028c03e20b81ca0a1836a0ac408f0ea82b100cc08a00f803210a82b1022c06e00f403300f808a1f182b20ea8136988836a4a182ee00c810a09982e215c408b0228132229408b403803f00f82b101cc38e27c403f302808a029808e06b85f61e682ae00f807204d90020bb80325cc8b7242aa0a23bca36a03780ee42e8266042921a45085da1a6841e17e8c5a01080ba5f597e63738a9a1c58ebe028407302280a602381ae17d82ae00f813640082ee00c80f25f5807242e90a289780d901cc1ae17d808a029879a023807200f9aae06481a220297e503cc07225d80f1029c03e1b580a61f1819a302818a4a18c628c8806a15c810a2808dc26bf419b30280a601c81ae17d808a06681361de82ee03c8c5a14798b2042419b02987c600f86d601c81ae17d808a04d877a0bb80f2147883e60681ba42e874e42882e602e40f31fe83362f08e822ca9a5d029c0a6300819a0628c65029c1ae17d808a06d80a6147883e0128c0260690ba42882e6036c10a0108c59029c1b620b803e1b5807202281ae17d82ae3d787fa5a8813672ea3ce0bb84e64da862632f889a15c8ec22fd912e09986fe077874e2e7810a01080da02980f20278cfa45941b706b81361de41af06b803e1b58072022828a14781be06d813621c41bf302818a3188c664a1810a065819a15c874e2b187c506dc1ae01c828a147803e1b5808a06d874e46c810a06e87c6010929106ecf3a21d41b75c9807106bc0723c2803e022808e400943e04d8c0a0bb82a20a2973242a879203b810a3168a0202e80425f997d6068895a5068dce8ed88b227241ab07a8421069c1ea180419f07a9655002c24200240e30388009066ca7a002419729c800905ec17a002418b0f0800905fc1ba002406f01b8009014cb5601441770d381bd043c10e78040fb03e9dfd004c32e004405b016853105cca5a17b403b00e8599058c01e0cf415f211852d056c01e297415700784bd054c01e2e6414f00790f9051c01e2144143007928904fc01e2754133007890d04bc01e217412b007904d048c01e304411f00793c1046c01e1fc40f723788a1027c93e02740f3250809d03ac92602740e724a809d038c12202740db224809d035c93602740ab248809d029c8ce027408f002807200f82b24948d2e9478c0a63d83c23b78b1e5928c66027900221897e65fd8e9a05d8e0e6e2408b179803e2e34073229803f00f80720f582c501ccc22023882e0ac808a71c403f01d808e20b803e02082b1011c01e385403f0078e1600f8f521e581ea01c82ee023851e6068f3642d832202a82b247991a230882a202987c62e58572241874e885809e21280ee897a3fe3cb8c5100fc08e01c80aa47982b230e8c2220b801e66a8b962a6857205a803e38587c63e48ebe3b3939e8f8844221e88562e093020119be204699a201740ab14e82ee0a8801e855913a8ce851e3d48dde2c2837217d85fa1e28ef600c8699029c08e01c801e426a15644e80a614e85263bb82ee0a8a33a1478f523778b0a0dc85f61de85fa1e28699029c0760bb909a855808e01c80a617d8f0a898828a1e2981a14740a720b801e313934e147408f02380a603580720ac81360bb80aa0078ed203790a902ac07202380a61e580aa035cfee5cd40ab0ac81360bb85f61b481520a8a0a242e91422e580d602a85fa3bc8699035cfee5fe40ab0ac8c4a0b181360bba0a242e90a20ef809e00786d20a88c062d7a44e0bc826603782f63b38ed61728c9e66a93022a68ec9029c0720ac81360bb808e0079c723af99f617d80820fa83e64e990aa82880de42e921a028d9aa663408f0ac808e026cf5260887d9023c2b204d82ee007808e1b48f3e17d408f0078dde01c82b204d82ee0a8801e3f8800a3d49c6e301895624287f22438c3a17d879a2c2840e02385fa05a863e6ad9a6a1a688aa451a21632082e6027408f00782b23f885b23d48136301895624287f271b8b0a5b28c2e1508eae18f84424cb84ae35b8d3a52496b1022d34601340730ac934201c80830078de901cc0a6584404f00792566ca404329d809d00dc01e4d84007236800500ac3820ac402750180067e884fa7d1401f009801e00a87ce037804e00280d65bc8f966ca8f8e3d38f520e984961968652191939e4c382b20ec81360d883aa0fe82c23c380da01082ee02880a63fb80361d381a20eb40373cb8fee09682ce677851d00cc5f61b682ed00bc5be461402b009804e00780d600a83ee079814a6178d9a37989ae26586720cd802e1258032491813a4ce92063518d3a57699d2626997e60a9aa100cc02600b8496013802a052985e0cd81e619c8b3626589a63798d9a0fb807e002801e16d84a64b9803230e99720bf88ad00cc02601384a600285be16d833600780d64ce92065a895da62885261de402f009804e00a814a61783360798672))) (q (q (ReplayFast.packedGroup 6 0x74d8ac27f2405b20580560169cf100ac2b20ea806e3028c6600080a1002c2b2002801e0ac80de00a90ea8ca810a000806900ac0060ac80de71c8ebe02699f604d818a005802a25680821f887de1f483220a891ca273929601798cd020c082037402b0ac80de2048081002d36603740070ac80de022802a0028082001400b00280c101fccfe01f8aaa025400300081a5030c00206340bf000a64102ec00204b4033080803102dc00204140af00080fd02ac0021eb8031029c0025fc409f0008dd5025c002874408f00090a5021c0026d3407f0009b3501ec0026e140730009b69019d1ea00c40632448031017ce5e00c405b3a48031015ce6e00c404b3948031011ce8600c403b36d803100bc00237d402b00087bd009ca0e00c401b28c8031005ca4200c40133598031003cffa00c400b4028031001c6a6000ce160388032000803a05e85be0048006293802e39d9fd1001c03a0008012029817a16f804600380962648016052858604c858202a800636e801a009873a00280f60159a8a012402705e85be00e800200480a60058582001801a36e814a04c800e025858602a80720118a2a39e86e657f80621e680f65b1401b000803a32b4007005803a0008012029814a04c800e025817a021858601c858215e899226a87ce00185be0119a9e7f49a9a7b89fba04f8be628a9f86483868614f96c61dc8719005c03a000801205e85be005400f00e8002004817a16f800e005c0263a380d1003c01200e817a16f8002003807e04580a61f3814a04c85820058112017401700e800200380ca00a401305e85be000803a26b800e00480ca00a803a05e85be00089ae003801203180be005804644a8a4e00b9e727ef9cc67b7807a049a5b1004c03a05e85be00089ae003807e005814a011912a04a805e2ad801a29381aa22b805a004401b26b800200e801a00ac02a027401b26b800200e80662ad8016030808626c8b3201682620d5808d005c03a0008b3a00e817a16f800226b800e01f899626c812a053815204e801602b9395000c002385849e02d849200640b7385811e0ac8cee307a54a03640030ac80e630780da00c803a1288c5a2c6817a65a813616c80ba02d856684b800266a40b705e8a4e011803a02d882203b8871039cc1e00c80ba011803a05e82b2036813665a8e1621a876e1d9814210280e502ec03200e82b203e83b1000c70a000404b02e804902ac0aa01241431c2816104fd38601241331c290fd044d36a012410f3a08049040c70a83a40ff697804903ed48e012409b026804903dc44a01240f38ee8049030c70a61740870cd8049010c7fa012403b38582b203c80e205e818601089a605b8a6600c80f616f81361f3880e00081aa030808600e84963ef8091030c13630e81aa021849603e80c23158ad243f96d903ecf6643f861d03cc0e226987ce26389a20cd80f20ac8c3a03d86ba5a884e6105933903dc01e22940f303889a60064003000801e01280fe1db85d205886b21b940e71b985d2081868d02ecc423d7a28902ac7f60d09a4a0e64057184859205c404f02a804e00c80ea0398a9a66a82fa015957502ac04e0ac80421dd8c0a02e8c3a02a86aa4a186aa0d5834e05da1723e197f1013c0f20ac403700d8e3a013403f025803d03cc99e025909603d8d0a20040e30ac80b30078165024c2fa00c40672c88b42027402b04282b1002c09276e802a14c800a1618065024c552002dc96002854a1559e26148994a6539d7a0248d9a617854e1c2812e050815a784805a7879e2a7748e9e1814093788956e1229e1e3938031002dc9676e800a00a852a14c9d627889a1243290ce877911a0249d7a02c878296c84267899e1e1299de619f8582784409377f847611f9de685f8e8a460402b024802a03889b2023c08e0ac40e300a96da019858600280e216f8031019c06600c409300a813e04380f25b68092052819e038800a06c817e0a540f3043810203c402b00a80fa043c12e23840fb00a80f203e8112024841642540fb00a80f2007815e341809242580fa13d813103edd8e23c88f676584966e940f30079dfe03e851213d9e220579d9100ac01e00a9dfe03e851213d9e2244a9d9100ac0f2043802a044c112144813308f849600041135b59e1a12588f66ef410f03c81033418032055815239c9e0a13d9d9d03cd8822388d9a26b8142043823e23c8111019c0665a19dc63a29e39033d1ee0ac400b5288009029ca1600c404b00c9016037804a67d80ce14d404b1a0804a0aa861603782b230280a604280ce31880da9888c5a14d818a18e85d628080ba1c38f4601387463ef9b1d029c0323598c0a18580ce14d9c720c0804e3af863a3918e3e1d180a60408701037c3b200c40732588071029c2da00d404b01d8049022d01600c404b00c9016186403f385909500cc2b20128032022803e0ca83aa0daa62265a82662c8810a280838a03b819207f9076428a63e0b285f5028c10a988408f0108c6500cc08e00c803e) (ReplayFast.packedGroup 4 0xa86ae2a78bf2009831e0c8802202b4027001895a00989ce47f8e0e88d402b0018c0a3168c6206280320138ae5008cb2a03c4003000801700a800a00880060ac800a00e810a2dd813600388721ab82a23a6804a0144003001801600081921e282b2037800a302813621c802e3188c5a0a8818a280837642e90be201804248690a245091d6011a35e06e80329228af62c087d60f4805e0ba8f321a682663af85fa1c540470028039005c2b2037800a30281362ca8bd221c8c62316818a280802e005803b00386e500bc02a002802300385d1005c00625682a26bd400303780420ac8c3a03780ce01683560d3818a0028c0a316800200b801601a80ea33c8c260089b7e3aa80bd005c00a00a80ce0ac818a005802e3028c5a000813621c8c3a037805a0d5a226020803a035806900ee226316806a0278055005c006005804600e80aa01287321b9405b3ee80b5015c05a3c0805671e81ee73d406b024805b02c99a900bc2b204d800a21c80ce0d5834e062878a00a80de3028c3a02e8086873802e340807201e853201f80a605d808e19a8fba17e80822d7805a01a880616881020c4841e1b382aa37c8691020c00617786ae06e876901ac05a07b88ee0179fee)) (q (ReplayFast.packedGroup 3 0x36c800a03782b271c8ebe2628f46007811a00f8c2200083560d38c261bd8e460c3401339183cd003c00a30880021e382b1002c0020ac8c0a1e3801201d800a00383d21f5a4be21c82b200587520624017001800a00082b2003887292f83d28c8928606586ae21f8061004c0025c980dd002c2b20378c0a000800a2dda6221f8800e1748f460488035002c002302878e003800a00580ee00485de4d986ad005c13617093661a340130018012006806640e82663af836a71c85d1002c06e06281968ca85d1000c02e00180160ac800a00e80020378c0a04d800e21c8c620a8818a) (ReplayFast.packedGroup 1 0x228002001810e037400700280060ac95d6037400700280020ac80de0048006003801a))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  intro h16 h60 h64 h70 h78 h84 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34676 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u64 (R u60 (zu 63 0 [61,59,31] (by decide)) 60) 64),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z906 u20 20),(R (zp true [35,55] [16] 1 0 (by decide)) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u87 Z1615 87),(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R Z167 u20 20),(zb 20 2 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,(R (zp true [7,55,61] [] 0 0 (by decide)) u120 120),Z1102,Z1102⟩,⟨Z1856,(zp false [9,51] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zb 42 2 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1275 u26 26),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(zp false [18,53] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R Z2784 u120 120),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z608,(R (zp true [7,55] [32] 0 1 (by decide)) u120 120),Z608,Z608⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [28,35,38] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 4 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R u87 (R u84 Z969 84) 87),(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1646 u16 16),(zp false [3,27] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 26 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u70 Z1140 70),(zp true [11,31,35] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z404,(zb 51 0 (by decide)),Z404,Z404⟩,⟨(R u90 Z1341 90),(R (zp true [21,31,55] [] 0 0 (by decide)) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2065,(zp false [20,51] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨(R u87 Z2832 87),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [14,55] [16] 1 0 (by decide)) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1507,(zp true [31,35,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 9 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1026 84),(zp true [7,21,62] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1754,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 31 4 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1189 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1965 u6 6),(zp false [17,23] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zb 56 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1368,(R (zp true [21,55,62] [] 0 0 (by decide)) u120 120),Z1368,Z1368⟩,⟨(R Z2096 u120 120),(zp false [23,33] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z2854 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z764,(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),Z764,Z764⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [31,41,61] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3176,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 14 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1042,(zp true [7,31,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk43.1.2.1.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨Z2522,(zp false [6,23,33] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z334 87),(zb 37 3 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1221,(zp true [14,28,47] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2012,(zp false [17,53] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨Z2754,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7] [16,32] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1410,(zp true [26,37,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2175,(zp false [24,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R u60 Z2958 60),(zp false [17,39,54] [] 0 0 (by decide)),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z818 78),(zp true [31,37] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1599,(R (zp true [35,55,62] [] 0 0 (by decide)) u120 120),Z1599,Z1599⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [23,33,51] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (R u60 (zu 63 0 [59,55,47] (by decide)) 60) 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R u90 (R u84 Z923 84) 90),(zp true [37,62] [32] 0 1 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1621,(zp false [23] [40,46] 0 1 (by decide)),Z1621,Z1621⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 21 2 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1110,(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),Z1110,Z1110⟩,⟨Z1863,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z382 70),(zb 44 2 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1280,(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),Z1280,Z1280⟩,⟨Z2053,(zp false [20,23] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2795,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨Z615,(zp true [11,31] [16] 1 0 (by decide)),Z615,Z615⟩,⟨Z1468,(R (zp true [28,37,55] [] 0 0 (by decide)) u120 120),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3047 u124 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 3 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z980 87),(zp true [7,11,31] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1672 u94 94),(zp false [3,30] [46] 0 1 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2476,(zp false [3,30,33] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 27 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1177 87),(zp true [11,31,61] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1348 90),(zp true [21,35,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2069,(zp false [20,54] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨(R u64 Z2842 64),(zp false [17,20,30] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [21,31] [16] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1514 u94 94),(zp true [31,35,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 9 4 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1030 84),(zp true [7,26,62] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1769,(zp false [6,20] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 33 2 (by decide)),Z300,Z300⟩,⟨(R u87 Z1193 87),(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1976 70),(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 2 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1381,(zp true [26,28,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R Z2100 u120 120),(zp false [23,51] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 Z2858 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z774,(zp true [28,35] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1575,(zp true [31,47,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R (R Z3207 u94 94) u128 128),(zp false [23,27,53] [] 0 0 (by decide)),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1068 u23 23),(R (zp true [7,35,55] [] 0 0 (by decide)) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zb 38 2 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u20 20) u23 23),(zp true [14,31,35] [] 0 0 (by decide)),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2021,(zp false [18,23] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2759,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨Z559,(zp true [7,28] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1419,(zp true [26,47,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2179,(zp false [27,33] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z2989,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z828,(zp true [31,41] [16] 1 0 (by decide)),Z828,Z828⟩,⟨(R u87 Z1603 87),(zp true [37,47,61] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3263,(zp false [23,39,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 0 0 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z956,(zp true [38,61] [32] 0 1 (by decide)),Z956,Z956⟩,⟨(R u64 Z1629 64),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u84 Z186 84),(zb 23 4 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1124 70),(zp true [11,26,28] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1874,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1874,Z1874⟩,⟨bk49.2.1.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z388,(zb 47 1 (by decide)),Z388,Z388⟩,⟨(R u90 Z1286 90),(zp true [21,28,31] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2057,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1474,(zp true [28,38,61] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 (R u60 Z3065 60) 64),(zp false [20,23,53] [] 0 0 (by decide)),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 3 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z35⟩,⟨(R u84 Z1018 84),(zp true [7,11,47] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [3,39] [46] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(zp false [3,33,51] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 29 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1181 87),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u60 Z2636 60),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z455,(zb 53 3 (by decide)),Z455,Z455⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [21,38,55] [] 0 0 (by decide)) u120 120),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2076,(zp false [23,24] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2846,(zp false [17,23,27] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [21,47] [32] 0 1 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1518,(zp true [31,37,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u60 bk43.2.1.2.2.2.2 60),(zp false [39,54] [46] 0 1 (by decide)),(R u60 bk43.2.1.2.2.2.2 60),(R u60 bk43.2.1.2.2.2.2 60)⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 11 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [7,28,62] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1779,(zp false [6,27] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z309,(zb 35 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1197 87),(zp true [14,26,28] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1984 70),(zp false [17,30] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 8 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1385,(zp true [26,28,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [23,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2916,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z805 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1582,(zp true [35,37,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3211,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z148,(zb 18 0 (by decide)),Z148,Z148⟩,⟨(R u87 Z1082 87),(zp true [7,38,47] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1840,(zp false [9,23] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z346 87),(zb 39 4 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2032,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨Z2770,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,31] [32] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [28,31,35] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2202,(zp false [27,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R Z2993 u124 124),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,55] [16] 1 0 (by decide)) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1607 87),(zp true [38,47,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3268 64),(zp false [23,51,57] [] 0 0 (by decide)),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 2 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R Z960 u20 20),(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1636,(zp false [3,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,27,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 24 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u70 Z1131 70),(zp true [11,28,31] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1880,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1880,Z1880⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 Z393 70),(zb 48 0 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1306,(zp true [21,31,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2061,(zp false [20,33] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,31] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1484,(R (zp true [28,55,61] [] 0 0 (by decide)) u120 120),Z1484,Z1484⟩,⟨bk107.2.1.1.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u60 Z3076 60),(zp false [20,27,39] [] 0 0 (by decide)),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 7 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1022 84),(zp true [7,14,31] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 30 2 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1185 87),(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1939,(zp false [17,18] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨(R u84 Z2670 84),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 54 2 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1360,(R (zp true [21,47,55] [] 0 0 (by decide)) u120 120),Z1360,Z1360⟩,⟨Z2084,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2084,Z2084⟩,⟨Z2850,(zp false [17,23,39] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z748 u16 16),(zp true [21,61] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1534,(zp true [31,38,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [51,54] [46] 0 1 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨(R u64 Z3160 64),(zp false [20,39,57] [] 0 0 (by decide)),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 14 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1038 84),(zp true [7,31,41] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1784,(zp false [6,30] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 35 5 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),Z1201,Z1201⟩,⟨(R u70 Z1989 70),(zp false [17,39] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2734,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(m.conC 7 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1399,(R (zp true [26,31,55] [] 0 0 (by decide)) u120 120),Z1399,Z1399⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z814 78),(zp true [28,62] [32] 0 1 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1591,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),Z1591,Z1591⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3248,(zp false [23,30,39] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 18 4 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1096,(zp true [7,41,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1849,(zp false [9,30] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z360,(zb 41 3 (by decide)),Z360,Z360⟩,⟨(R u84 Z1238 84),(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2044,(zp false [18,33] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2780,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,47] [32] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1444 84),(zp true [28,31,47] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1611,(zp true [41,47,61] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3272 64),(zp false [24,27,53] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨(R (R Z907 u20 20) u26 26),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u87 Z1616 87),(zp true [47,61,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk109.2.2.1.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨(R u84 Z173 84),(zb 20 3 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1104,(R (zp true [7,55,62] [] 0 0 (by decide)) u120 120),Z1104,Z1104⟩,⟨Z1858,(zp false [9,53] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 42 3 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1276 u26 26),(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,(zp false [18,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2785,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z612,(zp true [7,61] [32] 0 0 (by decide)),Z612,Z612⟩,⟨(R u84 Z1456 84),(zp true [28,35,47] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(m.conC 4 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨(R u84 Z970 84),(R (zp true [55,62] [16] 1 0 (by decide)) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1657,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1657,Z1657⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 26 4 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1143 u94 94),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1886,Z1886⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z406,(zb 51 1 (by decide)),Z406,Z406⟩,⟨(R u90 Z1342 90),(zp true [21,31,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2066,(zp false [20,51] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨(R u87 Z2833 87),(zp false [17,20,23] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,55] [32] 0 1 (by decide)) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1509,(zp true [31,35,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.1.2.1.2,(zp false [33,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 9 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [7,26,28] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1755,(zp false [6,17] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(m.conC 11 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1190 87),(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1967 u6 6),(zp false [17,24] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 56 2 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1371,(zp true [21,61,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2097,(zp false [23,33] [46] 0 1 (by decide)),Z2097,Z2097⟩,⟨(R u64 Z2855 64),(zp false [17,27,53] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z767,(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),Z767,Z767⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [31,41,62] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [53,57] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3189,(zp false [23,24,53] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 14 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1063 u23 23),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 37 5 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1222 u20 20) u23 23),(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2017,(zp false [17,54] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2755,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2755,Z2755⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11] [32] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1411,(zp true [26,38,61] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2176,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨(R Z2971 u26 26),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),(zp true [31,38] [16] 1 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1600 87),(zp true [37,38,47] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3260 u128 128),(zp false [23,33,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (R u60 (zu 63 0 [59,55,31] (by decide)) 60) 64),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u90 (R u84 Z924 84) 90),(zp true [38,41] [32] 0 1 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1625,(zp false [3,6] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u84 Z181 84),(zb 23 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1113,(zp true [11,21,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1864,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1864,Z1864⟩,⟨Z2574,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u70 Z383 70),(zb 44 5 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1281 90),(zp true [14,61,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,(zp false [20,24] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2801,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨Z616,(zp true [11,31] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1469,(zp true [28,37,61] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u60 Z3057 60) 64),(zp false [20,23,30] [] 0 0 (by decide)),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 3 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z982,(zp true [7,11,35] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [3,33] [40] 1 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2479,(zp false [3,30,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 27 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1178 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1890,Z1890⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1349 90),(zp true [21,37,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2072,(zp false [20,54] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨Z2843,(zp false [17,20,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [21,31] [32] 0 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1515 u94 94),(zp true [31,37,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,30,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 9 5 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1031 84),(zp true [7,28,31] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1770,(zp false [6,20] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z302,(zb 33 3 (by decide)),Z302,Z302⟩,⟨(R u87 Z1194 87),(zp true [14,21,31] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1979 70),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 59 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1382,(zp true [26,28,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R Z2101 u120 120),(zp false [23,51] [46] 0 1 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2859,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z775,(zp true [28,37] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1576,(R (zp true [31,55,61] [] 0 0 (by decide)) u120 120),Z1576,Z1576⟩,⟨bk45.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1070 87),(zp true [7,37,38] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 38 3 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1227 u20 20),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2022,(zp false [18,23] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2760,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2760,Z2760⟩⟩,⟨⟨Z565,(zp true [7,28] [32] 0 0 (by decide)),Z565,Z565⟩,⟨(R u60 Z1420 60),(R (zp true [26,55,61] [] 0 0 (by decide)) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2195,(zp false [27,39] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨(R u90 Z2990 90),(zp false [18,20,53] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1604,(R (zp true [37,55,61] [] 0 0 (by decide)) u120 120),Z1604,Z1604⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 (R u60 Z3265 60) 64),(zp false [23,39,54] [] 0 0 (by decide)),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R (R Z957 u20 20) u23 23),(zp true [38,62] [32] 0 1 (by decide)),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1630,(zp false [3,17] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨Z2382,(zp false [3,27,33] [] 0 0 (by decide)),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z187 84),(zb 23 5 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(zp true [11,26,35] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1875,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨bk49.2.1.2.1.1,(zp false [9,20,54] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u70 Z390 70),(zb 47 2 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1287 90),(zp true [21,28,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2058,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R Z2810 u23 23),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1475,(zp true [28,38,62] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u60 Z3067 60),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 4 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(R (zp true [7,11,55] [] 0 0 (by decide)) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2485 u128 128),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 29 2 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1182 87),(zp true [11,37,47] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u60 Z2645 60),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,(zb 53 5 (by decide)),Z459,Z459⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [21,38,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2077,(zp false [23,24] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2847,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z724,(R (zp true [21,55] [16] 1 0 (by decide)) u120 120),Z724,Z724⟩,⟨Z1521,(zp true [31,38,41] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.2.1.2.2.1.2,(zp false [51,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 11 3 (by decide)),Z88,Z88⟩,⟨(R u84 Z1035 84),(zp true [7,31,35] [] 0 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1780,(zp false [6,27] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 35 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1198 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1985 70),(zp false [17,33] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 59 5 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1393,(zp true [26,31,37] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [23,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,30,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [28,55] [16] 1 0 (by decide)) u120 120),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1584,(zp true [35,37,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3220 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z152,(zb 18 1 (by decide)),Z152,Z152⟩,⟨(R u87 Z1083 87),(R (zp true [7,38,55] [] 0 0 (by decide)) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,(zp false [9,27] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z348,(zb 41 0 (by decide)),Z348,Z348⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (zp true [14,31,55] [] 0 0 (by decide)) u120 120),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2038,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2038,Z2038⟩,⟨Z2777,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z2777,Z2777⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,31] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1440 90),(zp true [28,31,37] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2203,Z2203⟩,⟨Z2999,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,55] [32] 0 1 (by decide)) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1608,(R (zp true [38,55,61] [] 0 0 (by decide)) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2328 109),(zp false [3,18,53] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(zp false [23,53,54] [] 0 0 (by decide)),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 2 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R Z962 u23 23),(zp true [47,61] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1638 64),(zp false [3,20] [46] 0 1 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 24 3 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u70 Z1133 70),(zp true [11,28,35] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1882,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1882,Z1882⟩,⟨bk49.2.1.1.1.1,(zp false [9,23,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u70 Z394 70),(zb 48 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1335 90),(zp true [21,31,38] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2062,(zp false [20,33] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,31] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1489,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3105,(zp false [20,27,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 7 2 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1023 84),(R (zp true [7,14,55] [] 0 0 (by decide)) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 30 3 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1186 87),(zp true [11,41,47] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1943,(zp false [17,20] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z483 u26 26),(m.conC 3 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1361,(zp true [21,47,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2086,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2086,Z2086⟩,⟨(R u64 Z2851 64),(zp false [17,23,51] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [31,38,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk107.2.1.2.1.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3169 64),(zp false [20,51,53] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 14 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u84 Z1039 84),(zp true [7,31,47] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,33] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z330,(zb 37 0 (by decide)),Z330,Z330⟩,⟨Z1215,(zp true [14,26,61] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1990,(zp false [17,51] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2748,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2748,Z2748⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 6 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1407,(zp true [26,31,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [24,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z815 78),(zp true [31,35] [16] 1 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1593 u23 23),(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3250,(zp false [23,30,51] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 18 5 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1097,(R (zp true [7,47,55] [] 0 0 (by decide)) u120 120),Z1097,Z1097⟩,⟨Z1850,(zp false [9,33] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z363,(zb 41 5 (by decide)),Z363,Z363⟩,⟨(R u84 Z1244 84),(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2046,(zp false [18,39] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R Z2781 u120 120),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,47] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1447 84),(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(zp true [35,37] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u87 Z1612 87),(R (zp true [41,55,61] [] 0 0 (by decide)) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3273 64),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨(R Z908 u26 26),(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1617,(R (zp true [55,61,62] [] 0 0 (by decide)) u120 120),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,23,33] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z174,(zb 20 4 (by decide)),Z174,Z174⟩,⟨Z1106,(zp true [7,61,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1859,(zp false [9,53] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u70 Z380 70),(zb 44 0 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1278 u26 26),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,(zp false [18,57] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2786 u120 120),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z613,(zp true [7,62] [32] 0 0 (by decide)),Z613,Z613⟩,⟨Z1466,(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),Z1466,Z1466⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,33,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z971 84),(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1659,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1659,Z1659⟩,⟨Z2435,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 27 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u87 Z1175 87),(zp true [11,31,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 51 2 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u90 Z1343 90),(zp true [21,31,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2067,(zp false [20,53] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R Z2834 u120 120),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1510,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),Z1510,Z1510⟩,⟨(R u107 Z2241 107),(zp false [33,53] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 9 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1028 84),(zp true [7,26,31] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1756,(zp false [6,17] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 33 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1191 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1969 u6 6),(zp false [17,27] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zb 57 3 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1377,(zp true [26,28,31] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨(R Z2098 u120 120),(zp false [23,39] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2856,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z772,(zp true [28,31] [16] 1 0 (by decide)),Z772,Z772⟩,⟨Z1572,(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),Z1572,Z1572⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3205 u128 128),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1064 u23 23),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.1,(zp false [6,23,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 38 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1223 u20 20) u23 23),(zp true [14,28,61] [] 0 0 (by decide)),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2018,(zp false [18,20] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2756,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2756,Z2756⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14] [32] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1412,(zp true [26,38,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2177,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2177,Z2177⟩,⟨Z2978,(zp false [17,53,54] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z822,(zp true [31,38] [32] 0 1 (by decide)),Z822,Z822⟩,⟨Z1601,(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),Z1601,Z1601⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3261 u128 128),(zp false [23,33,54] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u64 (R u60 (zu 63 0 [59,47,31] (by decide)) 60) 64),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u90 Z927 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1626,(zp false [3,9] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk109.2.1.2.1.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 23 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1116 u6 6),(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1870,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1870,Z1870⟩,⟨Z2575,(zp false [9,20,23] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z384,(m.conC 4 (by decide)),Z384,Z384⟩,⟨(R u90 Z1283 90),(zp true [21,26,31] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2055,(zp false [20,27] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2804,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2804,Z2804⟩⟩,⟨⟨Z617,(zp true [11,38] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1470,(zp true [28,38,47] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u60 Z3061 60),(zp false [20,23,39] [] 0 0 (by decide)),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 3 2 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R u84 Z1016 84),(zp true [7,11,37] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 28 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u87 Z1179 87),(zp true [11,35,38] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2626,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 53 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [21,37,55] [] 0 0 (by decide)) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2074,(zp false [20,57] [40] 1 0 (by decide)),Z2074,Z2074⟩,⟨Z2844,(zp false [17,20,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [21,37] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1516 u94 94),(R (zp true [31,37,55] [] 0 0 (by decide)) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [39,53] [46] 0 1 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,30,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 11 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1032 84),(R (zp true [7,28,55] [] 0 0 (by decide)) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1774,(zp false [6,23] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z304,(zb 33 4 (by decide)),Z304,Z304⟩,⟨(R u87 Z1195 87),(R (zp true [14,21,55] [] 0 0 (by decide)) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1981,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 59 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),Z1383,Z1383⟩,⟨Z2102,(zp false [23,53] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R u64 Z2860 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z776,(zp true [28,41] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1578,(R (zp true [31,55,62] [] 0 0 (by decide)) u120 120),Z1578,Z1578⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3209 u94 94),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z139,(zb 17 4 (by decide)),Z139,Z139⟩,⟨(R u87 Z1071 87),(zp true [7,37,47] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,(zp false [9,20] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z344,(zb 38 5 (by decide)),Z344,Z344⟩,⟨(R u87 (R u84 Z1228 84) 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2025,(zp false [18,27] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2768,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z567,(zp true [7,28] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R u60 Z1423 60),(R (zp true [26,55,62] [] 0 0 (by decide)) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,(zp false [27,39] [46] 0 1 (by decide)),Z2198,Z2198⟩,⟨(R u90 Z2991 90),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1605,(R (zp true [37,55,62] [] 0 0 (by decide)) u120 120),Z1605,Z1605⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3266 64),(zp false [23,51,53] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R (R Z958 u20 20) u23 23),(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u64 Z1632 64),(zp false [3,17] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,27,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z189,(zb 24 0 (by decide)),Z189,Z189⟩,⟨(R u70 Z1127 70),(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1876,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1876,Z1876⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 Z391 70),(zb 47 3 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1292,(R (zp true [21,28,55] [] 0 0 (by decide)) u120 120),Z1292,Z1292⟩,⟨Z2059,(zp false [20,30] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨(R Z2811 u23 23),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,26] [32] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1477,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R u60 Z3069 60) 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 6 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1020 84),(zp true [7,11,61] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,51] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2486 u128 128),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 29 3 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1183 87),(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2651 u20 20),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z463,(zb 54 0 (by decide)),Z463,Z463⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [21,41,55] [] 0 0 (by decide)) u120 120),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2080,(zp false [23,27] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R u64 Z2848 64),(zp false [17,23,30] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [21,55] [32] 0 0 (by decide)) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1523,(zp true [31,38,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [51,53] [46] 0 1 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,⟨Z3153,(zp false [20,39,51] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 11 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1036 84),(zp true [7,31,37] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1781,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z324 u23 23),(zb 35 2 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1199 87),(zp true [14,26,38] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u70 Z1987 70),(zp false [17,33] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1397,(zp true [26,31,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [23,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1585,(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3229,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z154,(zb 18 2 (by decide)),Z154,Z154⟩,⟨Z1093,(R (zp true [7,41,55] [] 0 0 (by decide)) u120 120),Z1093,Z1093⟩,⟨Z1843,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1843,Z1843⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z353,(zb 41 1 (by decide)),Z353,Z353⟩,⟨(R u87 (R u84 Z1233 84) 87),(zp true [14,31,61] [] 0 0 (by decide)),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2041,(zp false [18,30] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2778,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,35] [32] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [28,31,38] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2204,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨(R u60 bk43.2.2.2.2.1.1 60),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.2.1.1 60),(R u60 bk43.2.2.2.2.1.1 60)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u87 Z1609 87),(R (zp true [38,55,62] [] 0 0 (by decide)) u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 (R u60 Z3270 60) 64),(zp false [23,53,57] [] 0 0 (by decide)),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 0 3 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R u87 (R u84 Z967 84) 87),(zp true [47,62] [32] 0 1 (by decide)),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u64 Z1640 64),(zp false [3,23] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 26 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1134,(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),Z1134,Z1134⟩,⟨Z1883,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1883,Z1883⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u70 Z395 70),(zb 48 2 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1336 90),(zp true [21,31,41] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2063,(zp false [20,39] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2830,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1503,(zp true [31,35,37] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.1.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 7 3 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1024 84),(zp true [7,21,31] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1731,(zp false [3,57] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(m.conC 5 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1187 87),(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1955,(zp false [17,20] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2681,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 54 5 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1362,(zp true [21,47,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2090,(zp false [23,30] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨Z2852,(zp false [17,23,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z750,(zp true [26,31] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1541 u26 26),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3171 64),(zp false [20,53,54] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 14 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u84 Z1040 84),(R (zp true [7,31,55] [] 0 0 (by decide)) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨bk43.1.1.2.2.2.2,(zp false [6,39] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 37 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1216,(zp true [14,26,62] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z1996,(zp false [17,51] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2749,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2749,Z2749⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 4 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1408,(zp true [26,31,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2155,(zp false [24,33] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2942,(zp false [17,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z816 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1594 u23 23),(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3252,(zp false [23,30,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 20 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,(zp true [7,47,61] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1852,(zp false [9,39] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z372,(zb 42 0 (by decide)),Z372,Z372⟩,⟨Z1254,(zp true [14,37,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2047,(zp false [18,51] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R Z2782 u120 120),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z602,(R (zp true [7,55] [16] 1 0 (by decide)) u120 120),Z602,Z602⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp true [28,31,61] [] 0 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u87 Z1613 87),(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.1⟩,⟨(R u90 (R u84 Z920 84) 90),(zp true [37,61] [32] 0 1 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u87 Z1618 87),(zp false [20] [40,46] 1 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk109.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 21 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1108,(zp true [11,14,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1862,(zp false [9,57] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z381 70),(zb 44 1 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1279 u26 26),(R (zp true [14,55,61] [] 0 0 (by decide)) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2052,(zp false [20,23] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2787,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z614,(zp true [11,28] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1467,(zp true [28,35,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u43 Z2225 43),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 11 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z979 87),(zp true [61,62] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1668,(zp false [3,30] [40] 1 0 (by decide)),Z1668,Z1668⟩,⟨(R Z2457 u16 16),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 27 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u87 Z1176 87),(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1888,Z1888⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 51 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1347 90),(R (zp true [21,35,55] [] 0 0 (by decide)) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2068,(zp false [20,53] [46] 0 1 (by decide)),Z2068,Z2068⟩,⟨Z2841,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [14,62] [32] 0 1 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1513 u94 94),(zp true [31,35,61] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2242,(zp false [33,57] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 9 3 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1029 84),(R (zp true [7,26,55] [] 0 0 (by decide)) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1768,(zp false [6,18] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 33 1 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1192 87),(R (zp true [11,55,61] [] 0 0 (by decide)) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1973 70),(zp false [17,27] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 57 4 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1378,(zp true [26,28,38] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨(R Z2099 u120 120),(zp false [23,39] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u64 Z2857 64),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z773,(zp true [28,31] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1573,(zp true [31,47,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R Z2294 u124 124),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3206 u94 94) u128 128),(zp false [23,27,39] [] 0 0 (by decide)),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1065 u23 23),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z341,(zb 38 1 (by decide)),Z341,Z341⟩,⟨(R (R Z1224 u20 20) u23 23),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2020,(zp false [18,20] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2757,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z2757,Z2757⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,26] [32] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1413,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z1413,Z1413⟩,⟨Z2178,(zp false [27,30] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2979 90),(zp false [17,53,57] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z823,(zp true [31,41] [16] 0 0 (by decide)),Z823,Z823⟩,⟨Z1602,(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),Z1602,Z1602⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3262 u128 128),(zp false [23,39,51] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [27,30,39] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z936,(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),Z936,Z936⟩,⟨Z1627,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u84 Z184 84),(zb 23 2 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1119 u6 6),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1873,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z386,(zb 47 0 (by decide)),Z386,Z386⟩,⟨(R u90 Z1284 90),(R (zp true [21,26,55] [] 0 0 (by decide)) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2056,(zp false [20,27] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2808,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2808,Z2808⟩⟩,⟨⟨Z618,(zp true [11,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1471,(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),Z1471,Z1471⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u60 Z3063 60) 64),(zp false [20,23,51] [] 0 0 (by decide)),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 3 4 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(zp true [7,11,38] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2483,(zp false [3,33,39] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 29 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1180 87),(zp true [11,35,41] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2628,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 53 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [21,37,62] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2075,(zp false [20,57] [46] 0 1 (by decide)),Z2075,Z2075⟩,⟨(R u64 Z2845 64),(zp false [17,20,53] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1517 u94 94),(zp true [31,37,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.1.2.1.1,(zp false [39,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1033 84),(zp true [7,28,61] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1778,(zp false [6,23] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z305,(zb 33 5 (by decide)),Z305,Z305⟩,⟨(R u87 Z1196 87),(zp true [14,21,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u70 Z1982 70),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z512,(zb 59 2 (by decide)),Z512,Z512⟩,⟨Z1384,(zp true [26,28,61] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [23,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z804 78),(zp true [28,47] [16] 1 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1579,(zp true [31,61,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z141,(zb 17 5 (by decide)),Z141,Z141⟩,⟨(R u87 Z1072 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,(zp false [9,23] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 39 2 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2026,(zp false [18,27] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2769,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2769,Z2769⟩⟩,⟨⟨Z579,(zp true [7,31] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R u60 Z1432 60),(zp true [26,61,62] [] 0 0 (by decide)),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2201,(zp false [27,51] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u90 Z2992 90),(zp false [18,23,39] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1606 87),(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3267 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R (R Z959 u20 20) u23 23),(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u64 Z1634 64),(zp false [3,18] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,27,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z194,(zb 24 1 (by decide)),Z194,Z194⟩,⟨Z1128,(zp true [11,26,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1879,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1879,Z1879⟩,⟨bk49.2.1.1.1.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u70 Z392 70),(m.conC 10 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1293,(zp true [21,31,35] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2060,(zp false [20,30] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,28] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1481,(zp true [28,47,62] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk107.1.2.2.1.1,(zp false [30,51] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 6 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1021 84),(zp true [7,11,62] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 30 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1184 87),(zp true [11,37,61] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u84 Z2664 84),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z474,(zb 54 1 (by decide)),Z474,Z474⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [21,41,62] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2082,(zp false [23,27] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u64 Z2849 64),(zp false [17,23,33] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [21,55] [32] 0 1 (by decide)) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1528,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),Z1528,Z1528⟩,⟨bk43.2.1.1.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3158,(zp false [20,39,53] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 11 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1037 84),(zp true [7,31,38] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1782,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z325 u23 23),(zb 35 3 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1200 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u70 Z1988 70),(zp false [17,39] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1398,(zp true [26,31,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z813,(zp true [28,61] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1588,(zp true [35,38,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3237,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z159,(zb 18 3 (by decide)),Z159,Z159⟩,⟨Z1095,(zp true [7,41,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1847,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1847,Z1847⟩,⟨bk113.1.2.2.1.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z359,(zb 41 2 (by decide)),Z359,Z359⟩,⟨(R u87 Z1235 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2043,(zp false [18,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2779,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2779,Z2779⟩⟩,⟨⟨Z589,(zp true [7,35] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u90 Z1442 90),(zp true [28,31,41] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2206,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1610,(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),Z1610,Z1610⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 (R u60 Z3271 60) 64),(zp false [23,54,57] [] 0 0 (by decide)),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 3 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R u87 (R u84 Z968 84) 87),(R (zp true [55,61] [16] 1 0 (by decide)) u120 120),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u64 Z1643 64),(zp false [3,23] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R Z218 u6 6),(zb 26 1 (by decide)),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u70 Z1137 70),(zp true [11,28,61] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1884,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1884,Z1884⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z399,(zb 48 5 (by decide)),Z399,Z399⟩,⟨(R u90 Z1337 90),(zp true [21,31,47] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2064,(zp false [20,39] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R u87 Z2831 87),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1506,(zp true [31,35,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.1.2.1.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 7 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1025 84),(R (zp true [7,21,55] [] 0 0 (by decide)) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1742,(zp false [6,9] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,9,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u70 Z289 70),(zb 31 0 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1188 87),(zp true [11,41,61] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1964,(zp false [17,23] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 9 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1365,(R (zp true [21,55,61] [] 0 0 (by decide)) u120 120),Z1365,Z1365⟩,⟨Z2093,(zp false [23,30] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨Z2853,(zp false [17,23,57] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z758,(zp true [26,38] [32] 0 1 (by decide)),Z758,Z758⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp true [31,41,55] [] 0 0 (by decide)) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk107.2.1.2.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3173 64),(zp false [20,53,57] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1041 84),(zp true [7,31,61] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨bk43.1.1.2.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u113 Z2521 113),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,(zb 37 2 (by decide)),Z333,Z333⟩,⟨Z1217,(zp true [14,28,31] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2006,(zp false [17,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2750,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2750,Z2750⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 5 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1409,(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),Z1409,Z1409⟩,⟨Z2174,(zp false [24,53] [40] 1 0 (by decide)),Z2174,Z2174⟩,⟨Z2946,(zp false [17,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z817 78),(zp true [31,37] [16] 1 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1596 u23 23),(R (zp true [35,55,61] [] 0 0 (by decide)) u120 120),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3255,(zp false [23,33,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 20 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1100,(zp true [7,47,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1853,(zp false [9,39] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 42 1 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1273,(zp true [14,38,61] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨Z2048,(zp false [18,53] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2783 u120 120),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,(R (zp true [7,55] [32] 0 0 (by decide)) u120 120),Z605,Z605⟩,⟨(R u90 Z1451 90),(zp true [28,31,62] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1614,(R (zp true [47,55,61] [] 0 0 (by decide)) u120 120),Z1614,Z1614⟩,⟨bk109.2.2.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 (R u60 Z3276 60) 64),(zp false [24,30,53] [] 0 0 (by decide)),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
