import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s27653 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218399) (lf 3589) (lf 3589)) (node (lf 30241275537) (lf 13216704909340) (lf 30241275537) (lf 30241275537)) (node (lf 13916701) (lf 14523737596942) (lf 13916701) (lf 13916701)) (node (lf 48671) (lf 8316999649232908) (lf 48671) (lf 48671))) (node (node (lf 4757210232804084740) (lf 214357) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14107824677) (lf 23129511976) (lf 14107824677) (lf 14107824677)) (node (lf 14114132489) (lf 16383598451748) (lf 14114132489) (lf 14114132489)) (node (lf 61197991) (lf 12254093272100) (lf 61197991) (lf 61197991))) (node (node (lf 27824824975) (lf 13426114986036) (lf 27824824975) (lf 27824824975)) (node (lf 16241464264844) (lf 27696077876) (lf 16241464264844) (lf 16241464264844)) (node (lf 7825252091006094) (lf 28374507576) (lf 7825252091006094) (lf 7825252091006094)) (lf 56913)) (node (node (lf 28628560517) (lf 27686640656) (lf 28628560517) (lf 28628560517)) (node (lf 14969381) (lf 14518635730952) (lf 14969381) (lf 14969381)) (node (lf 126681) (lf 7330049980126216) (lf 126681) (lf 126681)) (lf 65918651))) (node (node (node (lf 75403) (lf 199979) (lf 75403) (lf 75403)) (node (lf 85667) (lf 13218315528220) (lf 85667) (lf 85667)) (node (lf 95927) (lf 15346762271764) (lf 95927) (lf 95927)) (node (lf 51747) (lf 11289873106964) (lf 51747) (lf 51747))) (node (node (lf 5921439234722948) (lf 209251) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8174891678910600) (lf 25813876776) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8177645701662856) (lf 16246160021542) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411241) (lf 8385998030921770) (lf 33481411241) (lf 33481411241))) (node (node (lf 6581131785) (lf 17481641819208) (lf 6581131785) (lf 6581131785)) (node (lf 85647) (lf 27428165686) (lf 85647) (lf 85647)) (node (lf 21273105) (lf 15970863195728) (lf 21273105) (lf 21273105)) (lf 65923827)) (node (node (lf 40185479) (lf 6766277536267288) (lf 40185479) (lf 40185479)) (node (lf 93751) (lf 28355620872) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 8319473013542920) (lf 25473609) (lf 25473609)) (lf 197891))) (node (node (node (lf 18106885) (lf 201017) (lf 18106885) (lf 18106885)) (node (lf 8034429471640226) (lf 14594320924700) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50684064) (lf 29973626916) (lf 50684064) (lf 50684064)) (node (lf 120483) (lf 16240118650918) (lf 120483) (lf 120483))) (node (node (lf 44906123) (lf 205173) (lf 44906123) (lf 44906123)) (node (lf 88621) (lf 7190004517333036) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 16246161070122) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 8390122004863024) (lf 65920747) (lf 65920747))) (node (node (lf 28089588361) (lf 11564209944592) (lf 28089588361) (lf 28089588361)) (node (lf 46486161) (lf 34140126266) (lf 46486161) (lf 46486161)) (node (lf 15421268400272) (lf 5005819820644360) (lf 15421268400272) (lf 15421268400272)) (lf 17075377129652)) (node (node (lf 21649238665) (lf 8738114216421400) (lf 21649238665) (lf 21649238665)) (node (lf 16255315481) (lf 28361955340) (lf 16255315481) (lf 16255315481)) (node (lf 42571) (lf 11703822603276) (lf 42571) (lf 42571)) (lf 198925))) (node (node (node (lf 10231303) (lf 204101) (lf 10231303) (lf 10231303)) (node (lf 8104935117636742) (lf 23126890526) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 7473132551373956) (lf 32002359406) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 16244145182788) (lf 64344805) (lf 64344805))) (node (node (lf 23257750149) (lf 51191824) (lf 23257750149) (lf 23257750149)) (node (lf 14641547789) (lf 28499290156) (lf 14641547789) (lf 14641547789)) (node (lf 31863442061) (lf 16247773255728) (lf 31863442061) (lf 31863442061)) (lf 31869474988)) (node (node (lf 7400970914441363) (lf 6415944567515152) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25146254995) (lf 28507678796) (lf 25146254995) (lf 25146254995)) (node (lf 6128983214411523092) (lf 8313700577454088) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 31779433)) (node (node (lf 12803069781130) (lf 8950045084254232) (lf 12803069781130) (lf 12803069781130)) (node (lf 15492651) (lf 15971275296780) (lf 15492651) (lf 15492651)) (node (lf 104091) (lf 11701116228620) (lf 104091) (lf 104091)) (lf 206101)))) (node (node (node (node (lf 9735) (lf 202021) (lf 9735) (lf 9735)) (node (lf 30249665177) (lf 15415736553500) (lf 30249665177) (lf 30249665177)) (node (lf 21723152930844) (lf 15352397864974) (lf 21723152930844) (lf 21723152930844)) (node (lf 114335) (lf 8390117173024780) (lf 114335) (lf 114335))) (node (node (lf 20573393543) (lf 214359) (lf 20573393543) (lf 20573393543)) (node (lf 14105727497) (lf 8738116363905064) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877871624) (lf 14523475451942) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64868007) (lf 16789594468388) (lf 64868007) (lf 64868007))) (node (node (lf 54337163) (lf 47793718) (lf 54337163) (lf 54337163)) (node (lf 62743211) (lf 34138553396) (lf 62743211) (lf 62743211)) (node (lf 107089) (lf 31730751544) (lf 107089) (lf 107089)) (lf 28627537)) (node (node (lf 14588969297028) (lf 34129116176) (lf 14588969297028) (lf 14588969297028)) (node (lf 15718443557) (lf 14519709476872) (lf 15718443557) (lf 15718443557)) (node (lf 108183) (lf 7330462296989704) (lf 108183) (lf 108183)) (lf 66975471))) (node (node (node (lf 99987) (lf 208171) (lf 99987) (lf 99987)) (node (lf 5262036981152760836) (lf 12806265531420) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 130747) (lf 14523739169812) (lf 130747) (lf 130747)) (node (lf 6381115388755739682) (lf 12114506833940) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771716) (lf 207209) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14376785419) (lf 26887622696) (lf 14376785419) (lf 14376785419)) (node (lf 54368971) (lf 16795915839526) (lf 54368971) (lf 54368971)) (node (lf 17073763371176) (lf 8319477576945706) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 4902734445166467080) (lf 54101582) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 16378902432910) (lf 33333768246) (lf 16378902432910) (lf 16378902432910)) (node (lf 25469457) (lf 16383609986128) (lf 25469457) (lf 25469457)) (lf 16271059509)) (node (node (lf 48049799) (lf 6415121007530008) (lf 48049799) (lf 48049799)) (node (lf 10915271776422934) (lf 14527762571272) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 31765017) (lf 6202226456402956) (lf 31765017) (lf 31765017)) (lf 203659))) (node (node (node (lf 51712645) (lf 208185) (lf 51712645) (lf 51712645)) (node (lf 85543) (lf 17069842143260) (lf 85543) (lf 85543)) (node (lf 104131) (lf 29975199786) (lf 104131) (lf 104131)) (node (lf 117349) (lf 13491876431914) (lf 117349) (lf 117349))) (node (node (lf 3896777221) (lf 215971) (lf 3896777221) (lf 3896777221)) (node (lf 14642600491) (lf 7190141956287532) (lf 14642600491) (lf 14642600491)) (node (lf 5984585725245949964) (lf 16795916888106) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 61707947) (lf 16245742149688) (lf 61707947) (lf 61707947))) (node (node (lf 23798817417) (lf 13763241588752) (lf 23798817417) (lf 23798817417)) (node (lf 25950509713) (lf 7895893671979072) (lf 25950509713) (lf 25950509713)) (node (lf 43603) (lf 6202088480577544) (lf 43603) (lf 43603)) (lf 17075373451444)) (node (node (lf 14863981684872) (lf 8738251655375896) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664325145) (lf 14522126453772) (lf 7664325145) (lf 7664325145)) (node (lf 114397) (lf 15964430192652) (lf 114397) (lf 114397)) (lf 206093))) (node (node (node (lf 43848327) (lf 214345) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 25005945886) (lf 5513169417) (lf 5513169417)) (node (lf 101959) (lf 14522669618212) (lf 101959) (lf 101959)) (node (lf 62245573) (lf 11429459545124) (lf 62245573) (lf 62245573))) (node (node (lf 11839114384516) (lf 24445217820) (lf 11839114384516) (lf 11839114384516)) (node (lf 31856089771) (lf 6767930561817652) (lf 31856089771) (lf 31856089771)) (node (lf 8317833031813260) (lf 16797529073712) (lf 8317833031813260) (lf 8317833031813260)) (lf 34288293583)) (node (node (lf 11416121877) (lf 8738250581634064) (lf 11416121877) (lf 11416121877)) (node (lf 6556824359486610) (lf 28508203086) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8600134121530516) (lf 14315161690120) (lf 8600134121530516) (lf 8600134121530516)) (lf 33485089513)) (node (node (lf 81439) (lf 27420301336) (lf 81439) (lf 81439)) (node (lf 49112747) (lf 16385202773004) (lf 49112747) (lf 49112747)) (node (lf 25475661) (lf 8315212942824460) (lf 25475661) (lf 25475661)) (lf 214297)))) (node (node (node (node (lf 69253) (lf 197927) (lf 69253) (lf 69253)) (node (lf 15418974878872) (lf 12392604915740) (lf 15418974878872) (lf 15418974878872)) (node (lf 50689695) (lf 16247764342798) (lf 50689695) (lf 50689695)) (node (lf 30255981217) (lf 7330463102296078) (lf 30255981217) (lf 30255981217))) (node (node (lf 27022135943) (lf 207763) (lf 27022135943) (lf 27022135943)) (node (lf 22726658697) (lf 8738253802859560) (lf 22726658697) (lf 22726658697)) (node (lf 31325522569) (lf 28363485222) (lf 31325522569) (lf 31325522569)) (node (lf 31773257) (lf 8390120394250276) (lf 31773257) (lf 31773257))) (node (node (lf 7258857692533894) (lf 13770118172736) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 90767) (lf 7471893155181622) (lf 90767) (lf 90767)) (node (lf 21274185) (lf 32804497464) (lf 21274185) (lf 21274185)) (lf 28615217)) (node (node (lf 14592728181380) (lf 12802238986264) (lf 14592728181380) (lf 14592728181380)) (node (lf 24340417173) (lf 14522125405192) (lf 24340417173) (lf 24340417173)) (node (lf 126663) (lf 16236078460936) (lf 126663) (lf 126663)) (lf 33354305))) (node (node (node (lf 5509637) (lf 197939) (lf 5509637) (lf 5509637)) (node (lf 5263726381305709572) (lf 17066889341980) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 130719) (lf 14527765717012) (lf 130719) (lf 130719)) (node (lf 117443) (lf 8597238751192084) (lf 117443) (lf 117443))) (node (node (lf 19667467) (lf 203117) (lf 19667467) (lf 19667467)) (node (lf 5372024290913567754) (lf 27692932136) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8247326714725514) (lf 14523744937002) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 15966568214576) (lf 120427) (lf 120427))) (node (node (lf 19499129481) (lf 58803808) (lf 19499129481) (lf 19499129481)) (node (lf 17064489) (lf 7472306008916026) (lf 17064489) (lf 17064489)) (node (lf 30253883081) (lf 16248993536104) (lf 30253883081) (lf 30253883081)) (lf 13096848483985460)) (node (node (lf 11960332821) (lf 8737289582694424) (lf 11960332821) (lf 11960332821)) (node (lf 8739122741) (lf 16246152157192) (lf 8739122741) (lf 8739122741)) (node (lf 56994457) (lf 5850795049756684) (lf 56994457) (lf 56994457)) (lf 209815))) (node (node (node (lf 43330181) (lf 203069) (lf 43330181) (lf 43330181)) (node (lf 5299825683971458054) (lf 17070915889180) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5840189336398889988) (lf 55394360) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576869) (lf 16790411339818) (lf 27576869) (lf 27576869))) (node (node (lf 10346576397) (lf 211867) (lf 10346576397) (lf 10346576397)) (node (lf 14641550861) (lf 25009615916) (lf 14641550861) (lf 14641550861)) (node (lf 28105348749) (lf 29976719408) (lf 28105348749) (lf 28105348749)) (node (lf 12814616116631596) (lf 8601235755161704) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7330463521249416) (lf 7259544870211600) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 7933291059) (lf 34141699136) (lf 7933291059) (lf 7933291059)) (node (lf 124627) (lf 8383519566338056) (lf 124627) (lf 124627)) (lf 65400563)) (node (node (lf 8141339) (lf 8738526533284888) (lf 8141339) (lf 8141339)) (node (lf 16257413673) (lf 14523468636172) (lf 16257413673) (lf 16257413673)) (node (lf 113307) (lf 5992632050796556) (lf 113307) (lf 113307)) (lf 216337))) (node (node (node (lf 43855495) (lf 212301) (lf 43855495) (lf 43855495)) (node (lf 14105727527) (lf 27421874206) (lf 14105727527) (lf 14105727527)) (node (lf 60658375) (lf 14523743364132) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 11704337454116) (lf 60132005) (lf 60132005))) (node (node (lf 14041895736452) (lf 83484) (lf 14041895736452) (lf 14041895736452)) (node (lf 23801973389) (lf 25011713076) (lf 23801973389) (lf 23801973389)) (node (lf 10892383815) (lf 14527773581362) (lf 10892383815) (lf 10892383815)) (lf 66969295)) (node (node (lf 4973805503337735172) (lf 25002275856) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8527424342803602) (lf 30120394836) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45591) (lf 11288262494216) (lf 45591) (lf 45591)) (lf 17144231350488)) (node (node (lf 19666394950670) (lf 33325903896) (lf 19666394950670) (lf 19666394950670)) (node (lf 17069621) (lf 28361956366) (lf 17069621) (lf 17069621)) (node (lf 24418845) (lf 7330462833860620) (lf 24418845) (lf 24418845)) (lf 212253)))) (node (node (node (node (lf 99973) (lf 207143) (lf 99973) (lf 99973)) (node (lf 20003) (lf 17065547159580) (lf 20003) (lf 20003)) (node (lf 66945719) (lf 28361959444) (lf 66945719) (lf 66945719)) (node (lf 15491736379552) (lf 16239310198804) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 22722978441) (lf 217441) (lf 22722978441) (lf 22722978441)) (node (lf 31319216805) (lf 25008567336) (lf 31319216805) (lf 31319216805)) (node (lf 7614145052117128) (lf 14527770435622) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481412297) (lf 6908254392180778) (lf 33481412297) (lf 33481412297))) (node (node (lf 10876100109) (lf 51216448) (lf 10876100109) (lf 10876100109)) (node (lf 62740135) (lf 8949636793922614) (lf 62740135) (lf 62740135)) (node (lf 21274129) (lf 16246167885892) (lf 21274129) (lf 21274129)) (lf 41521)) (node (node (lf 14429715) (lf 17062862796824) (lf 14429715) (lf 14429715)) (node (lf 24340154516) (lf 14523467587592) (lf 24340154516) (lf 24340154516)) (node (lf 25473621) (lf 8177086256685064) (lf 25473621) (lf 25473621)) (lf 62049))) (node (node (node (lf 9705989) (lf 210231) (lf 9705989) (lf 9705989)) (node (lf 30783394469) (lf 48788508) (lf 30783394469) (lf 30783394469)) (node (lf 33337) (lf 16247765915668) (lf 33337) (lf 33337)) (node (lf 118467) (lf 12254120535076) (lf 118467) (lf 118467))) (node (node (lf 40704651) (lf 218023) (lf 40704651) (lf 40704651)) (node (lf 61692587) (lf 33330098216) (lf 61692587) (lf 61692587)) (node (lf 14649955853) (lf 14527771484202) (lf 14649955853) (lf 14649955853)) (node (lf 62773995) (lf 8317004481071152) (lf 62773995) (lf 62773995))) (node (node (lf 28089589385) (lf 66668158) (lf 28089589385) (lf 28089589385)) (node (lf 46488233) (lf 27697650746) (lf 46488233) (lf 46488233)) (node (lf 28105347729) (lf 16386966215788) (lf 28105347729) (lf 28105347729)) (lf 33484556981)) (node (node (lf 9857679021583368) (lf 7893139524179992) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8739122713) (lf 16795907975176) (lf 8739122713) (lf 8739122713)) (node (lf 65385161) (lf 8172963624921100) (lf 65385161) (lf 65385161)) (lf 200969))) (node (node (node (lf 69127) (lf 222127) (lf 69127) (lf 69127)) (node (lf 24606232199) (lf 66649116) (lf 24606232199) (lf 24606232199)) (node (lf 28641168005) (lf 29985161296) (lf 28641168005) (lf 28641168005)) (node (lf 30722629) (lf 26348652600) (lf 30722629) (lf 30722629))) (node (node (lf 4830535840239196676) (lf 221567) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 28598829) (lf 8739766168229932) (lf 28598829) (lf 28598829)) (node (lf 31867642573) (lf 15352406777904) (lf 31867642573) (lf 31867642573)) (lf 31871060140)) (node (node (lf 40708755) (lf 8948394743058448) (lf 40708755) (lf 40708755)) (node (lf 5516420680164066322) (lf 30117249096) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 12504566293) (lf 6202638236395528) (lf 12504566293) (lf 12504566293)) (lf 66973415)) (node (node (lf 41760395) (lf 7261195211407384) (lf 41760395) (lf 41760395)) (node (lf 5624718865320142888) (lf 29967282188) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 108235) (lf 8174063136557068) (lf 108235) (lf 108235)) (lf 198933))) (node (node (node (lf 5509489161) (lf 216399) (lf 5509489161) (lf 5509489161)) (node (lf 7663276581) (lf 34132786206) (lf 7663276581) (lf 7663276581)) (node (lf 102985) (lf 15971281588260) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 8385584908751908) (lf 29150759) (lf 29150759))) (node (node (lf 4165213703) (lf 51199006) (lf 4165213703) (lf 4165213703)) (node (lf 12117892221068) (lf 25817022516) (lf 12117892221068) (lf 12117892221068)) (node (lf 6020685853485730830) (lf 16383602121778) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 29153873)) (node (node (lf 24333593235) (lf 8739487532224528) (lf 24333593235) (lf 24333593235)) (node (lf 7664330261) (lf 34150087776) (lf 7664330261) (lf 7664330261)) (node (lf 6165082517612825622) (lf 11425701448712) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66975475)) (node (node (lf 7821947101064334) (lf 41434140) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 15489565) (lf 15346760698894) (lf 15489565) (lf 15489565)) (node (lf 114271) (lf 8597100238495756) (lf 114271) (lf 114271)) (lf 210207))))) (node (node (node (node (node (lf 5637) (lf 220447) (lf 5637) (lf 5637)) (node (lf 30249665183) (lf 13766462820380) (lf 30249665183) (lf 30249665183)) (node (lf 11122667424864284) (lf 28357193742) (lf 11122667424864284) (lf 11122667424864284)) (node (lf 115423) (lf 8388193027661836) (lf 115423) (lf 115423))) (node (node (lf 4758336132710927364) (lf 217429) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14103628297) (lf 6556685278144552) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872708) (lf 16385209064484) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64872167) (lf 8597240898675748) (lf 64872167) (lf 64872167))) (node (node (lf 54338191) (lf 47269428) (lf 54338191) (lf 54338191)) (node (lf 46487207) (lf 28501387316) (lf 46487207) (lf 46487207)) (node (lf 8389164252632206) (lf 29985120312) (lf 8389164252632206) (lf 8389164252632206)) (lf 56881)) (node (node (lf 28635902613) (lf 28491950096) (lf 28635902613) (lf 28635902613)) (node (lf 14969365) (lf 15343269451784) (lf 14969365) (lf 14969365)) (node (lf 111255) (lf 8174474916549640) (lf 111255) (lf 111255)) (lf 17488499299514))) (node (node (node (lf 83595) (lf 203051) (lf 83595) (lf 83595)) (node (lf 87715) (lf 14592710305820) (lf 87715) (lf 87715)) (node (lf 49114783) (lf 14522665423892) (lf 49114783) (lf 49114783)) (node (lf 54887) (lf 8596276678510612) (lf 54887) (lf 54887))) (node (node (lf 7047339141565572) (lf 199017) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15966585310344) (lf 8950047231737896) (lf 15966585310344) (lf 15966585310344)) (node (lf 104011) (lf 16247770634278) (lf 104011) (lf 104011)) (node (lf 31332864681) (lf 8597104265027626) (lf 31332864681) (lf 31332864681))) (node (node (lf 10876099081) (lf 53560908) (lf 10876099081) (lf 10876099081)) (node (lf 122535) (lf 27696602166) (lf 122535) (lf 122535)) (node (lf 25469513) (lf 15971293122640) (lf 25469513) (lf 25469513)) (lf 64349875)) (node (node (lf 48050839) (lf 7047752515075096) (lf 48050839) (lf 48050839)) (node (lf 7664854567) (lf 29966233608) (lf 7664854567) (lf 7664854567)) (node (lf 25473561) (lf 8390116636153864) (lf 25473561) (lf 25473561)) (lf 199555))) (node (node (node (lf 37032581) (lf 202041) (lf 37032581) (lf 37032581)) (node (lf 8033879178167428) (lf 50364444) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 35395) (lf 28363538470) (lf 35395) (lf 35395)) (node (lf 124611) (lf 12117486886954) (lf 124611) (lf 124611))) (node (node (lf 53302923) (lf 207221) (lf 53302923) (lf 53302923)) (node (lf 6588487205) (lf 24204306476) (lf 6588487205) (lf 6588487205)) (node (lf 14654151181) (lf 16247771682858) (lf 14654151181) (lf 14654151181)) (node (lf 62772939) (lf 8601228238968880) (lf 62772939) (lf 62772939))) (node (node (lf 23798817421) (lf 11839088900112) (lf 23798817421) (lf 23798817421)) (node (lf 50684561) (lf 26893914176) (lf 50684561) (lf 50684561)) (node (lf 15421268398224) (lf 5216926054750216) (lf 15421268398224) (lf 15421268398224)) (lf 17075377121460)) (node (node (lf 11015690987656) (lf 24199063576) (lf 11015690987656) (lf 11015690987656)) (node (lf 8739121705) (lf 29972568076) (lf 8739121705) (lf 8739121705)) (node (lf 42523) (lf 12116139466764) (lf 42523) (lf 42523)) (lf 199949))) (node (node (node (lf 18619911) (lf 206149) (lf 18619911) (lf 18619911)) (node (lf 86569) (lf 24200636446) (lf 86569) (lf 86569)) (node (lf 8036082504795268) (lf 32804520052) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 16248977021032) (lf 61196997) (lf 61196997))) (node (node (lf 27552717445) (lf 13426107645976) (lf 27552717445) (lf 27552717445)) (node (lf 28596749) (lf 30109909036) (lf 28596749) (lf 28596749)) (node (lf 31867640461) (lf 16383601597488) (lf 31867640461) (lf 31867640461)) (lf 122479)) (node (node (lf 76309) (lf 6767788291024912) (lf 76309) (lf 76309)) (node (lf 32664021683) (lf 30118297676) (lf 32664021683) (lf 32664021683)) (node (lf 32939281045) (lf 8384069322156040) (lf 32939281045) (lf 32939281045)) (lf 31779385)) (node (node (lf 7616021) (lf 8739488605966360) (lf 7616021) (lf 7616021)) (node (lf 15488539) (lf 15972885909516) (lf 15488539) (lf 15488539)) (node (lf 8811378329097370) (lf 6907838048785420) (lf 8811378329097370) (lf 8811378329097370)) (lf 208149)))) (node (node (node (node (lf 34311) (lf 204069) (lf 34311) (lf 34311)) (node (lf 30249665169) (lf 17065010286620) (lf 30249665169) (lf 30249665169)) (node (lf 21723958237212) (lf 15971275821070) (lf 21723958237212) (lf 21723958237212)) (node (lf 115297) (lf 8601223407130636) (lf 115297) (lf 115297))) (node (node (lf 27015844487) (lf 210267) (lf 27015844487) (lf 27015844487)) (node (lf 14107824649) (lf 24203257896) (lf 14107824649) (lf 14107824649)) (node (lf 31327621831) (lf 15348109172774) (lf 31327621831) (lf 31327621831)) (node (lf 60657319) (lf 8317827504185380) (lf 60657319) (lf 60657319))) (node (node (lf 41754247) (lf 51211318) (lf 41754247) (lf 41754247)) (node (lf 90791) (lf 6768205708162102) (lf 90791) (lf 90791)) (node (lf 10892384841) (lf 31733897272) (lf 10892384841) (lf 10892384841)) (lf 28627505)) (node (node (lf 14592728181394) (lf 11565283686424) (lf 14592728181394) (lf 14592728181394)) (node (lf 13912597) (lf 28361953288) (lf 13912597) (lf 13912597)) (node (lf 114375) (lf 7330599735944200) (lf 114375) (lf 114375)) (lf 17557085609182))) (node (node (node (lf 6836920372497540) (lf 198961) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263726381306497570) (lf 14043220831260) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 66942623) (lf 28358766612) (lf 66942623) (lf 66942623)) (node (lf 118501) (lf 8174888844025876) (lf 118501) (lf 118501))) (node (node (lf 71179) (lf 209257) (lf 71179) (lf 71179)) (node (lf 10488934528992266) (lf 8950596987555880) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 61709003) (lf 16797526452262) (lf 61709003) (lf 61709003)) (node (lf 16042568028328) (lf 8601227433662506) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9575653213215756) (lf 55674452) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 90673) (lf 34139077686) (lf 90673) (lf 90673)) (node (lf 28105874121) (lf 16385220598864) (lf 28105874121) (lf 28105874121)) (lf 13096848487663668)) (node (node (lf 6414433838244998) (lf 6555858496933912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10915271640894486) (lf 14311929716744) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 59093717) (lf 7328126371634188) (lf 59093717) (lf 59093717)) (lf 205711))) (node (node (node (lf 39131781) (lf 212283) (lf 39131781) (lf 39131781)) (node (lf 10347921624810502) (lf 53516316) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 100933) (lf 28366159920) (lf 100933) (lf 100933)) (node (lf 28627557) (lf 14316510158890) (lf 28627557) (lf 28627557))) (node (node (lf 6047408653) (lf 199555) (lf 6047408653) (lf 6047408653)) (node (lf 11818533) (lf 8738254339730476) (lf 11818533) (lf 11818533)) (node (lf 5984586550283113484) (lf 14523746509872) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8812479994762410) (lf 16248963387448) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28093784713) (lf 37763088) (lf 28093784713) (lf 28093784713)) (node (lf 25950507665) (lf 28504533056) (lf 25950507665) (lf 25950507665)) (node (lf 42515) (lf 7327988395808776) (lf 42515) (lf 42515)) (lf 126583)) (node (node (lf 14864921996424) (lf 24467500056) (lf 14864921996424) (lf 14864921996424)) (node (lf 16255314473) (lf 15346760174604) (lf 16255314473) (lf 16255314473)) (node (lf 113363) (lf 16239308101644) (lf 113363) (lf 113363)) (lf 208141))) (node (node (node (lf 52236935) (lf 221513) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 7050089782607902) (lf 14103629349) (lf 14103629349)) (node (lf 20746823) (lf 15347303339044) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 8174203796737060) (lf 62245541) (lf 62245541))) (node (node (lf 14038137640068) (lf 26220194844) (lf 14038137640068) (lf 14038137640068)) (node (lf 23264578189) (lf 8738255413472308) (lf 23264578189) (lf 23264578189)) (node (lf 8318658068976780) (lf 28366630962) (lf 8318658068976780) (lf 8318658068976780)) (lf 66969323)) (node (node (lf 11422413333) (lf 24465402896) (lf 11422413333) (lf 11422413333)) (node (lf 8527424343074466) (lf 30118821966) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8599858840176788) (lf 16239307053064) (lf 8599858840176788) (lf 8599858840176788)) (lf 17144231350488)) (node (node (lf 10069194215795726) (lf 27688737816) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 49108635) (lf 16795909023756) (lf 49108635) (lf 49108635)) (node (lf 25475613) (lf 8385581687526412) (lf 25475613) (lf 25475613)) (lf 217369)))) (node (node (node (node (lf 71301) (lf 200999) (lf 71301) (lf 71301)) (node (lf 15418974878864) (lf 12530044393500) (lf 15418974878864) (lf 15418974878864)) (node (lf 66945723) (lf 16383592684558) (lf 66945723) (lf 66945723)) (node (lf 15491736383696) (lf 11703824700436) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 20573393541) (lf 211297) (lf 20573393541) (lf 20573393541)) (node (lf 31317118629) (lf 24471694376) (lf 31317118629) (lf 31317118629)) (node (lf 31329723081) (lf 29974097958) (lf 31329723081) (lf 31329723081)) (node (lf 31773225) (lf 15965226037286) (lf 31773225) (lf 31773225))) (node (node (lf 74257) (lf 14044996081728) (lf 74257) (lf 74257)) (node (lf 122545) (lf 7894105623393334) (lf 122545) (lf 122545)) (node (lf 10892382737) (lf 32807643192) (lf 10892382737) (lf 10892382737)) (lf 53841)) (node (node (lf 77335) (lf 13214557419544) (lf 77335) (lf 77335)) (node (lf 32930883237) (lf 15346759126024) (lf 32930883237) (lf 32930883237)) (node (lf 102039) (lf 16373517938696) (lf 102039) (lf 102039)) (lf 65121))) (node (node (node (lf 9703941) (lf 199987) (lf 9703941) (lf 9703941)) (node (lf 24338846373) (lf 47737884) (lf 24338846373) (lf 24338846373)) (node (lf 17480565746846) (lf 15971277393940) (lf 17480565746846) (lf 17480565746846)) (node (lf 117411) (lf 16787446984724) (lf 117411) (lf 117411))) (node (node (lf 11279883) (lf 207213) (lf 11279883) (lf 11279883)) (node (lf 10492234942923786) (lf 8740315387177000) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 105037) (lf 28364533802) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 16241447170096) (lf 29153899) (lf 29153899))) (node (node (lf 21647138445) (lf 58769475) (lf 21647138445) (lf 21647138445)) (node (lf 12866065) (lf 25818595386) (lf 12866065) (lf 12866065)) (node (lf 28105872017) (lf 16386429344872) (lf 28105872017) (lf 28105872017)) (lf 33484564181)) (node (node (lf 9855475836790792) (lf 22588444696) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7664855577) (lf 16247762769928) (lf 7664855577) (lf 7664855577)) (node (lf 59093705) (lf 5991532539160588) (lf 59093705) (lf 59093705)) (lf 222127))) (node (node (node (lf 51718789) (lf 205117) (lf 51718789) (lf 51718789)) (node (lf 10351222038742022) (lf 55617564) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5840189336935760900) (lf 58540088) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30726757) (lf 16241460828208) (lf 30726757) (lf 30726757))) (node (node (lf 4829408839209325572) (lf 213375) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12868133) (lf 25814925356) (lf 12868133) (lf 12868133)) (node (lf 31863445189) (lf 14526162438192) (lf 31863445189) (lf 31863445189)) (node (lf 31871310509) (lf 8601373194116200) (lf 31871310509) (lf 31871310509))) (node (node (lf 13380115) (lf 7892863572529168) (lf 13380115) (lf 13380115)) (node (lf 7933290003) (lf 7262026287585352) (lf 7933290003) (lf 7933290003)) (node (lf 108179) (lf 11014210853896) (lf 108179) (lf 108179)) (lf 66974455)) (node (node (lf 15481371) (lf 25004373016) (lf 15481371) (lf 15481371)) (node (lf 16257413657) (lf 15348102357004) (lf 16257413657) (lf 16257413657)) (node (lf 114379) (lf 6203738284902412) (lf 114379) (lf 114379)) (lf 220433))) (node (node (node (lf 52252295) (lf 216397) (lf 52252295) (lf 52252295)) (node (lf 7661178377) (lf 28495620126) (lf 7661178377) (lf 7661178377)) (node (lf 52792967) (lf 28362960932) (lf 52792967) (lf 52792967)) (node (lf 8601235784829092) (lf 7330053738222628) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14041896524420) (lf 99868) (lf 14041896524420) (lf 14041896524420)) (node (lf 31856089765) (lf 7190830224801844) (lf 31856089765) (lf 31856089765)) (node (lf 6020685853485732934) (lf 15971285258290) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 17486886587598)) (node (node (lf 4974933052512019460) (lf 7050087903559696) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 92725) (lf 33341632596) (lf 92725) (lf 92725)) (node (lf 42567) (lf 7329637663262728) (lf 42567) (lf 42567)) (lf 33484820696)) (node (node (lf 42286747) (lf 34131213336) (lf 42286747) (lf 42286747)) (node (lf 17069613) (lf 29972569102) (lf 17069613) (lf 17069613)) (node (lf 59095765) (lf 8174887770284044) (lf 59095765) (lf 59095765)) (lf 215325)))) (node (node (node (node (lf 71303) (lf 208167) (lf 71303) (lf 71303)) (node (lf 22051) (lf 45111324) (lf 22051) (lf 22051)) (node (lf 98975) (lf 29972572180) (lf 98975) (lf 98975)) (node (lf 15491735330976) (lf 16376749153300) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 27017945737) (lf 220075) (lf 27017945737) (lf 27017945737)) (node (lf 31317117577) (lf 8949634914874408) (lf 31317117577) (lf 31317117577)) (node (lf 8177095005538440) (lf 15352404156454) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481412265) (lf 7330466860392490) (lf 33481412265) (lf 33481412265))) (node (node (lf 6581132809) (lf 14595423774792) (lf 6581132809) (lf 6581132809)) (node (lf 87695) (lf 8738942876680246) (lf 87695) (lf 87695)) (node (lf 21273161) (lf 16247778498628) (lf 21273161) (lf 21273161)) (lf 124531)) (node (node (lf 14433815) (lf 39860248) (lf 14433815) (lf 14433815)) (node (lf 32796664996) (lf 15348101308424) (lf 32796664996) (lf 32796664996)) (node (lf 23374409) (lf 8317823746088968) (lf 23374409) (lf 23374409)) (lf 62017))) (node (node (node (lf 18094597) (lf 214327) (lf 18094597) (lf 18094597)) (node (lf 24338844293) (lf 13769684058140) (lf 24338844293) (lf 24338844293)) (node (lf 33329) (lf 16383594257428) (lf 33329) (lf 33329)) (node (lf 118435) (lf 16239850215460) (lf 118435) (lf 118435))) (node (node (lf 44898955) (lf 199029) (lf 44898955) (lf 44898955)) (node (lf 31590275755) (lf 8953895522463784) (lf 31590275755) (lf 31590275755)) (node (lf 14651005509) (lf 15352405205034) (lf 14651005509) (lf 14651005509)) (node (lf 65919723) (lf 8319478382252080) (lf 65919723) (lf 65919723))) (node (node (lf 28093784719) (lf 66684542) (lf 28093784719) (lf 28093784719)) (node (lf 50684589) (lf 28502960186) (lf 50684589) (lf 50684589)) (node (lf 30253882001) (lf 16386969361516) (lf 30253882001) (lf 30253882001)) (lf 33484548789)) (node (node (lf 9857679021582344) (lf 23125317656) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16257413687) (lf 15343538936844) (lf 16257413687) (lf 16257413687)) (node (lf 56988313) (lf 8313701114325004) (lf 56988313) (lf 56988313)) (lf 201993))) (node (node (node (lf 3936775) (lf 198981) (lf 3936775) (lf 3936775)) (node (lf 48057991) (lf 7048440515153950) (lf 48057991) (lf 48057991)) (node (lf 30791801541) (lf 31193907304) (lf 30791801541) (lf 30791801541)) (node (lf 30722597) (lf 31180509240) (lf 30722597) (lf 30722597))) (node (node (lf 23257750155) (lf 21915252752) (lf 23257750155) (lf 23257750155)) (node (lf 14642600461) (lf 27425544236) (lf 14642600461) (lf 14642600461)) (node (lf 31864494733) (lf 15971284734000) (lf 31864494733) (lf 31864494733)) (lf 16317982808236)) (node (node (lf 47000211) (lf 6345026066995216) (lf 47000211) (lf 47000211)) (node (lf 5516420955041973266) (lf 33338486856) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15725791765) (lf 6906325683415048) (lf 15725791765) (lf 15725791765)) (lf 66973367)) (node (node (lf 49102491) (lf 7472301445513240) (lf 49102491) (lf 49102491)) (node (lf 5624718865320136728) (lf 14526153000972) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 128723) (lf 8314800625960972) (lf 128723) (lf 128723)) (lf 199957))) (node (node (node (lf 9804456457) (lf 221519) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 6556135522326568) (lf 6587435529) (lf 6587435529)) (node (lf 9816541705) (lf 15972892200996) (lf 9816541705) (lf 9816541705)) (node (lf 62771943) (lf 7330466055086116) (lf 62771943) (lf 62771943))) (node (node (lf 10607664647) (lf 13426111840296) (lf 10607664647) (lf 10607664647)) (node (lf 16241464267940) (lf 8739492364062772) (lf 16241464267940) (lf 16241464267940)) (node (lf 32132931215) (lf 16385212734514) (lf 32132931215) (lf 32132931215)) (lf 29153841)) (node (node (lf 28628560531) (lf 26881331216) (lf 28628560531) (lf 28628560531)) (node (lf 13919781) (lf 34156379256) (lf 13919781) (lf 13919781)) (node (lf 111315) (lf 7329775102217224) (lf 111315) (lf 111315)) (lf 66975467)) (node (node (lf 25946308249) (lf 12392068042780) (lf 25946308249) (lf 25946308249)) (node (lf 17066541) (lf 14522663851022) (lf 17066541) (lf 17066541)) (node (lf 49759) (lf 15961736376332) (lf 49759) (lf 49759)) (lf 213279))))) (node (node (node (node (node (lf 9733) (lf 198949) (lf 9733) (lf 9733)) (node (lf 25946305169) (lf 14041341775900) (lf 25946305169) (lf 25946305169)) (node (lf 21723959814188) (lf 29967806478) (lf 21723959814188) (lf 21723959814188)) (node (lf 114383) (lf 8319473550413836) (lf 114383) (lf 114383))) (node (node (lf 4758337232222555140) (lf 221525) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7663276553) (lf 6767791512250408) (lf 7663276553) (lf 7663276553)) (node (lf 5911824443228325896) (lf 14522670142502) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770887) (lf 15964957601828) (lf 62770887) (lf 62770887))) (node (node (lf 41754251) (lf 51210292) (lf 41754251) (lf 41754251)) (node (lf 90795) (lf 30112006196) (lf 90795) (lf 90795)) (node (lf 8389164252630158) (lf 31193878584) (lf 8389164252630158) (lf 8389164252630158)) (lf 29139505)) (node (node (lf 28635900549) (lf 30102568976) (lf 28635900549) (lf 28635900549)) (node (lf 30700085) (lf 14518904167432) (lf 30700085) (lf 30700085)) (node (lf 108231) (lf 8315212405953544) (lf 108231) (lf 108231)) (lf 130687))) (node (node (node (lf 99979) (lf 204075) (lf 99979) (lf 99979)) (node (lf 91811) (lf 17066620905500) (lf 91811) (lf 91811)) (node (lf 66942647) (lf 14523470733332) (lf 66942647) (lf 66942647)) (node (lf 58983) (lf 6204151675507732) (lf 58983) (lf 58983))) (node (node (lf 7048438653193348) (lf 201065) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15966585309320) (lf 7261747114709032) (lf 15966585309320) (lf 15966585309320)) (node (lf 20748875) (lf 16383598976038) (lf 20748875) (lf 20748875)) (node (lf 33481396905) (lf 16240641863722) (lf 33481396905) (lf 33481396905))) (node (node (lf 10884489741) (lf 53577292) (lf 10884489741) (lf 10884489741)) (node (lf 62738063) (lf 28501911606) (lf 62738063) (lf 62738063)) (node (lf 13040390673) (lf 16246171031632) (lf 13040390673) (lf 13040390673)) (lf 8813030826419378)) (node (node (lf 48049811) (lf 21246262296) (lf 48049811) (lf 48049811)) (node (lf 15986880051) (lf 14526151952392) (lf 15986880051) (lf 15986880051)) (node (lf 31765065) (lf 11014211902476) (lf 31765065) (lf 31765065)) (lf 201607))) (node (node (node (lf 39129733) (lf 205113) (lf 39129733) (lf 39129733)) (node (lf 8034428933981316) (lf 52465692) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 101059) (lf 29974151206) (lf 101059) (lf 101059)) (node (lf 100003) (lf 12254925841450) (lf 100003) (lf 100003))) (node (node (lf 7118946179815563) (lf 209269) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 12868139) (lf 6556823253969964) (lf 12868139) (lf 12868139)) (node (lf 5984586550283113540) (lf 16383600024618) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 16791473516594) (lf 62772907) (lf 62772907))) (node (node (lf 28093784717) (lf 12388846811152) (lf 28093784717) (lf 28093784717)) (node (lf 25950509737) (lf 27430787136) (lf 25950509737) (lf 25950509737)) (node (lf 15421267873936) (lf 11013942417416) (lf 15421267873936) (lf 15421267873936)) (lf 8742593090398388)) (node (node (lf 7610840062175368) (lf 6556820569615384) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8739121689) (lf 14521858017292) (lf 8739121689) (lf 8739121689)) (node (lf 38427) (lf 21511565324) (lf 38427) (lf 38427)) (lf 203021))) (node (node (node (lf 37556871) (lf 209221) (lf 37556871) (lf 37556871)) (node (lf 6587436581) (lf 24469072926) (lf 6587436581) (lf 6587436581)) (node (lf 8036632260609156) (lf 14522132745252) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 16798732839016) (lf 61196965) (lf 61196965))) (node (node (lf 27560059533) (lf 51195928) (lf 27560059533) (lf 27560059533)) (node (lf 23801976485) (lf 33331146796) (lf 23801976485) (lf 23801976485)) (node (lf 8318658068976836) (lf 16385212210224) (lf 8318658068976836) (lf 8318658068976836)) (lf 33349227)) (node (node (lf 11416119827) (lf 24196966416) (lf 11416119827) (lf 11416119827)) (node (lf 32662447763) (lf 33339535436) (lf 32662447763) (lf 32662447763)) (node (lf 8600134121530564) (lf 11703821554696) (lf 8600134121530564) (lf 8600134121530564)) (lf 16271069753)) (node (node (lf 7612941) (lf 26883428376) (lf 7612941) (lf 7612941)) (node (lf 32273963) (lf 16246153205772) (lf 32273963) (lf 32273963)) (node (lf 113245) (lf 7330050516997132) (lf 113245) (lf 113245)) (lf 211225)))) (node (node (node (node (lf 9739) (lf 207141) (lf 9739) (lf 9739)) (node (lf 13215790084240) (lf 44060700) (lf 13215790084240) (lf 13215790084240)) (node (lf 50689719) (lf 15972886433806) (lf 50689719) (lf 50689719)) (node (lf 12391577405141072) (lf 12116139991054) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 22722974343) (lf 212315) (lf 22722974343) (lf 22722974343)) (node (lf 5335924988247820296) (lf 6556822717099048) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 31327621829) (lf 14523743888422) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 8319476771639332) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824823943) (lf 48842298) (lf 27824823943) (lf 27824823943)) (node (lf 46485135) (lf 7049680686969910) (lf 46485135) (lf 46485135)) (node (lf 21274189) (lf 31999188024) (lf 21274189) (lf 21274189)) (lf 55889)) (node (node (lf 7471476828873860) (lf 11840162641944) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 30698021) (lf 29972566024) (lf 30698021) (lf 30698021)) (node (lf 126687) (lf 14311925772296) (lf 126687) (lf 126687)) (lf 65145))) (node (node (node (lf 68101) (lf 201009) (lf 68101) (lf 68101)) (node (lf 5263725831013024772) (lf 14592978742300) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 93855) (lf 29969379348) (lf 93855) (lf 93855)) (node (lf 120549) (lf 8315626333429780) (lf 120549) (lf 120549))) (node (node (lf 3938827) (lf 199021) (lf 3938827) (lf 3938827)) (node (lf 10492234943190562) (lf 27424495656) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 53843595) (lf 14523476500522) (lf 53843595) (lf 53843595)) (node (lf 17073763356840) (lf 12255703884848) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 9575653213215752) (lf 17483252431956) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 12868113) (lf 7190831030108218) (lf 12868113) (lf 12868113)) (node (lf 30253883085) (lf 16795926849616) (lf 30253883085) (lf 30253883085)) (lf 6705586425683814452)) (node (node (lf 78361) (lf 6766964731039768) (lf 78361) (lf 78361)) (node (lf 48064167) (lf 15352396292104) (lf 48064167) (lf 48064167)) (node (lf 56994505) (lf 8313288797461516) (lf 56994505) (lf 56994505)) (lf 207763))) (node (node (node (lf 43326085) (lf 198973) (lf 43326085) (lf 43326085)) (node (lf 10351222039006754) (lf 17482160576540) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 11428729413) (lf 29976772656) (lf 11428729413) (lf 11428729413)) (node (lf 30724709) (lf 15965777612842) (lf 30724709) (lf 30724709))) (node (node (lf 10342375949) (lf 201607) (lf 10342375949) (lf 10342375949)) (node (lf 11818509) (lf 24472742956) (lf 11818509) (lf 11818509)) (node (lf 5984586550283110412) (lf 15348380230704) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121453) (lf 8390124689217604) (lf 121453) (lf 121453))) (node (node (lf 28097979017) (lf 21244165136) (lf 28097979017) (lf 28097979017)) (node (lf 13217941246096) (lf 30115151936) (lf 13217941246096) (lf 13217941246096)) (node (lf 109267) (lf 8172413332232200) (lf 109267) (lf 109267)) (lf 31780407)) (node (node (lf 14864921995400) (lf 6768201681630232) (lf 14864921995400) (lf 14864921995400)) (node (lf 16255314457) (lf 14522663326732) (lf 16255314457) (lf 16255314457)) (node (lf 113355) (lf 16789063919628) (lf 113355) (lf 113355)) (lf 211217))) (node (node (node (lf 43851399) (lf 209227) (lf 43851399) (lf 43851399)) (node (lf 7663276583) (lf 7261196016713758) (lf 7663276583) (lf 7663276583)) (node (lf 19172871) (lf 14523474927652) (lf 19172871) (lf 19172871)) (node (lf 64342725) (lf 8314941286140964) (lf 64342725) (lf 64342725))) (node (node (lf 7189451020506244) (lf 26222821404) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31855040165) (lf 24474840116) (lf 31855040165) (lf 31855040165)) (node (lf 8318657665534092) (lf 29977243698) (lf 8318657665534092) (lf 8318657665534092)) (lf 66969319)) (node (node (lf 11416119813) (lf 6768200607888400) (lf 11416119813) (lf 11416119813)) (node (lf 8527149196461202) (lf 33340059726) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8600133718083732) (lf 5851894024521736) (lf 8600133718083732) (lf 8600133718083732)) (lf 33484826856)) (node (node (lf 19666394952726) (lf 28494047256) (lf 19666394952726) (lf 19666394952726)) (node (lf 65894059) (lf 16797519636492) (lf 65894059) (lf 65894059)) (node (lf 24422989) (lf 8596687921632268) (lf 24422989) (lf 24422989)) (lf 220441)))) (node (node (node (node (lf 75397) (lf 202023) (lf 75397) (lf 75397)) (node (lf 15418974875792) (lf 12804923349020) (lf 15418974875792) (lf 15418974875792)) (node (lf 98999) (lf 16385203297294) (lf 98999) (lf 98999)) (node (lf 7931769028452512) (lf 21513662484) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 22722974341) (lf 213345) (lf 22722974341) (lf 22722974341)) (node (lf 31317118601) (lf 6768203829113896) (lf 31317118601) (lf 31317118601)) (node (lf 31327621769) (lf 14526159816742) (lf 31327621769) (lf 31327621769)) (node (lf 27562537) (lf 16240104992806) (lf 27562537) (lf 27562537))) (node (node (lf 2285640201) (lf 14594751899712) (lf 2285640201) (lf 2285640201)) (node (lf 62743183) (lf 8738530559816758) (lf 62743183) (lf 62743183)) (node (lf 25469519) (lf 14527778299972) (lf 25469519) (lf 25469519)) (lf 53809)) (node (node (lf 8139287) (lf 14039194286104) (lf 8139287) (lf 8139287)) (node (lf 32930883221) (lf 14522662278152) (lf 32930883221) (lf 32930883221)) (node (lf 126615) (lf 7331836686534664) (lf 126615) (lf 126615)) (lf 65089))) (node (node (node (lf 18092549) (lf 202035) (lf 18092549) (lf 18092549)) (node (lf 30781297317) (lf 17479207775260) (lf 30781297317) (lf 30781297317)) (node (lf 98881) (lf 15972888006676) (lf 98881) (lf 98881)) (node (lf 120551) (lf 8390118246766612) (lf 120551) (lf 120551))) (node (node (lf 19682827) (lf 209261) (lf 19682827) (lf 19682827)) (node (lf 49109675) (lf 28498241576) (lf 49109675) (lf 49109675)) (node (lf 14649955909) (lf 29975146538) (lf 14649955909) (lf 14649955909)) (node (lf 28628523) (lf 16791205081136) (lf 28628523) (lf 28628523))) (node (node (lf 28089589389) (lf 58820192) (lf 28089589389) (lf 28089589389)) (node (lf 17064465) (lf 26892341306) (lf 17064465) (lf 17064465)) (node (lf 30253883025) (lf 16386432490600) (lf 30253883025) (lf 30253883025)) (lf 33484564149)) (node (node (lf 9857674860046344) (lf 8948395816800280) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16255315509) (lf 16383591111688) (lf 16255315509) (lf 16255315509)) (node (lf 65389273) (lf 6202638773266444) (lf 65389273) (lf 65389273)) (lf 211867))) (node (node (node (lf 51726981) (lf 208189) (lf 51726981) (lf 51726981)) (node (lf 48059047) (lf 58769436) (lf 48059047) (lf 48059047)) (node (lf 28642218693) (lf 28371402820) (lf 28642218693) (lf 28642218693)) (node (lf 28625477) (lf 16241729263666) (lf 28625477) (lf 28625477))) (node (node (lf 4830535838627795972) (lf 217471) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6588484109) (lf 26888671276) (lf 6588484109) (lf 6588484109)) (node (lf 31864494789) (lf 15350796159024) (lf 31864494789) (lf 31864494789)) (node (lf 31869737645) (lf 8601373730987116) (lf 31869737645) (lf 31869737645))) (node (node (lf 4938833749578622995) (lf 8737288508952592) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5514450355327091730) (lf 7895344989902920) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109141) (lf 6202225919532040) (lf 109141) (lf 109141)) (lf 65400551)) (node (node (lf 15482395) (lf 7050088977301528) (lf 15482395) (lf 15482395)) (node (lf 16255308313) (lf 14523737072652) (lf 16255308313) (lf 16255308313)) (node (lf 128735) (lf 11288799365132) (lf 128735) (lf 128735)) (lf 212243))) (node (node (node (lf 6977933276680327) (lf 210255) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14107824679) (lf 30106239006) (lf 14107824679) (lf 14107824679)) (node (lf 54365831) (lf 29973573668) (lf 54365831) (lf 54365831)) (node (lf 118375) (lf 8174478674646052) (lf 118375) (lf 118375))) (node (node (lf 73231) (lf 34142485532) (lf 73231) (lf 73231)) (node (lf 31856089741) (lf 7472305203609652) (lf 31856089741) (lf 31856089741)) (node (lf 6020121941324106766) (lf 15972895871026) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 29153897)) (node (node (lf 4974933053048890372) (lf 7190825392963600) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 14969395) (lf 34146942036) (lf 14969395) (lf 14969395)) (node (lf 60999) (lf 8174062599686152) (lf 60999) (lf 60999)) (lf 33484296408)) (node (node (lf 42286743) (lf 13215362726940) (lf 42286743) (lf 42286743)) (node (lf 17069597) (lf 14521858541582) (lf 17069597) (lf 17069597)) (node (lf 59095757) (lf 8315625259687948) (lf 59095757) (lf 59095757)) (lf 217373)))) (node (node (node (node (lf 75399) (lf 214313) (lf 75399) (lf 75399)) (node (lf 26147) (lf 12531118139420) (lf 26147) (lf 26147)) (node (lf 130753) (lf 14521860114452) (lf 130753) (lf 130753)) (node (lf 52837) (lf 16789066016788) (lf 52837) (lf 52837))) (node (node (lf 27022140041) (lf 197987) (lf 27022140041) (lf 27022140041)) (node (lf 12117354301576) (lf 7894516061208616) (lf 12117354301576) (lf 12117354301576)) (node (lf 8177644761352328) (lf 15971282112550) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31333388969) (lf 8174891796815914) (lf 31333388969) (lf 31333388969))) (node (node (lf 10876100105) (lf 52512328) (lf 10876100105) (lf 10876100105)) (node (lf 122539) (lf 25817546806) (lf 122539) (lf 122539)) (node (lf 10891858449) (lf 16383606840388) (lf 10891858449) (lf 10891858449)) (lf 30729779)) (node (node (lf 40185491) (lf 17475181230104) (lf 40185491) (lf 40185491)) (node (lf 32796664980) (lf 14523736024072) (lf 32796664980) (lf 32796664980)) (node (lf 31765077) (lf 8388192490790920) (lf 31765077) (lf 31765077)) (lf 31769153))) (node (node (node (lf 9710085) (lf 219447) (lf 9710085) (lf 9710085)) (node (lf 30783396517) (lf 14044563013660) (lf 30783396517) (lf 30783396517)) (node (lf 17068593) (lf 16795911120916) (lf 17068593) (lf 17068593)) (node (lf 124651) (lf 16789606033444) (lf 124651) (lf 124651))) (node (node (lf 53287563) (lf 200053) (lf 53287563) (lf 53287563)) (node (lf 61691531) (lf 34135407656) (lf 61691531) (lf 61691531)) (node (lf 10891856397) (lf 15971283161130) (lf 10891856397) (lf 10891856397)) (node (lf 62248651) (lf 8389847126954032) (lf 62248651) (lf 62248651))) (node (node (lf 21647137417) (lf 8736188997316624) (lf 21647137417) (lf 21647137417)) (node (lf 46488209) (lf 30113579066) (lf 46488209) (lf 46488209)) (node (lf 30253879953) (lf 16799283079276) (lf 30253879953) (lf 30253879953)) (lf 32943483573)) (node (node (lf 21649239701) (lf 6415945641256984) (lf 21649239701) (lf 21649239701)) (node (lf 7664849433) (lf 14519710525452) (lf 7664849433) (lf 7664849433)) (node (lf 65385113) (lf 11291505739788) (lf 65385113) (lf 65385113)) (lf 206089))) (node (node (node (lf 10228231) (lf 200005) (lf 10228231) (lf 10228231)) (node (lf 60649127) (lf 22590017566) (lf 60649127) (lf 60649127)) (node (lf 28642216581) (lf 31730778220) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 31717382200) (lf 26511909) (lf 26511909))) (node (node (lf 27552717451) (lf 26210220048) (lf 27552717451) (lf 27552717451)) (node (lf 11815437) (lf 27693980716) (lf 11815437) (lf 11815437)) (node (lf 31867640517) (lf 15972895346736) (lf 31867640517) (lf 31867640517)) (lf 31871047852)) (node (node (lf 40709779) (lf 7189451003418640) (lf 40709779) (lf 40709779)) (node (lf 25146780339) (lf 34143796296) (lf 25146780339) (lf 25146780339)) (node (lf 6128983214411523140) (lf 7328538151626760) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 8953906156129462)) (node (node (lf 49100435) (lf 8738938850148376) (lf 49100435) (lf 49100435)) (node (lf 5624718865319612440) (lf 15350786721804) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 108187) (lf 8385169370662924) (lf 108187) (lf 108187)) (lf 202005))) (node (node (node (lf 9808650761) (lf 211285) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 6767241756432424) (lf 14105727525) (lf 14105727525)) (node (lf 10890807817) (lf 16246159497252) (lf 10890807817) (lf 10890807817)) (node (lf 64869095) (lf 8174890991509540) (lf 64869095) (lf 64869095))) (node (node (lf 10611335695) (lf 17480963652648) (lf 10611335695) (lf 10611335695)) (node (lf 16241464267916) (lf 26890768436) (lf 16241464267916) (lf 16241464267916)) (node (lf 32132402831) (lf 28371355704) (lf 32132402831) (lf 32132402831)) (lf 56937)) (node (node (lf 28635900563) (lf 8950593766330384) (lf 28635900563) (lf 28635900563)) (node (lf 13919765) (lf 29976733232) (lf 13919765) (lf 13919765)) (node (lf 114393) (lf 8174200038640648) (lf 114393) (lf 114393)) (lf 66975419)) (node (node (lf 30241275545) (lf 12529507520540) (lf 30241275545) (lf 30241275545)) (node (lf 17066525) (lf 14523469160462) (lf 17066525) (lf 17066525)) (node (lf 48719) (lf 16236615331852) (lf 48719) (lf 48719)) (lf 215327))))) (node (node (node (node (node (lf 5639) (lf 199973) (lf 5639) (lf 5639)) (node (lf 30241272465) (lf 14591099686940) (lf 30241272465) (lf 30241272465)) (node (lf 21723959814172) (lf 14526153525262) (lf 21723959814172) (lf 21723959814172)) (node (lf 130783) (lf 8600948529221644) (lf 130783) (lf 130783))) (node (node (lf 4758337233296296964) (lf 210263) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14107828777) (lf 7049266491058216) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872648) (lf 15347303863334) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770855) (lf 16239836557348) (lf 62770855) (lf 62770855))) (node (node (lf 27824823947) (lf 13426115510326) (lf 27824823947) (lf 27824823947)) (node (lf 46487183) (lf 33333243956) (lf 46487183) (lf 46487183)) (node (lf 8389164117101710) (lf 31197024312) (lf 8389164117101710) (lf 8389164117101710)) (lf 55913)) (node (node (lf 12389946041476) (lf 33323806736) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664323093) (lf 15343537888264) (lf 7664323093) (lf 7664323093)) (node (lf 126675) (lf 12112896221192) (lf 126675) (lf 126675)) (lf 13449173917031518))) (node (node (node (lf 83603) (lf 207147) (lf 83603) (lf 83603)) (node (lf 84517) (lf 47212572) (lf 84517) (lf 84517)) (node (lf 95903) (lf 15348104454164) (lf 95903) (lf 95903)) (node (lf 58987) (lf 6274932737073172) (lf 58987) (lf 58987))) (node (node (lf 7048439728771718) (lf 204137) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 87595) (lf 8739490753450024) (lf 87595) (lf 87595)) (node (lf 5948486421909898250) (lf 16385209588774) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 17073763371208) (lf 8317828309491754) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10884489737) (lf 54085198) (lf 10884489737) (lf 10884489737)) (node (lf 122511) (lf 30112530486) (lf 122511) (lf 122511)) (node (lf 21271057) (lf 16247781644368) (lf 21271057) (lf 21271057)) (lf 125557)) (node (node (lf 48053911) (lf 6344752262828056) (lf 48053911) (lf 48053911)) (node (lf 10915271776429078) (lf 14311926571016) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 23368217) (lf 5780013988191244) (lf 23368217) (lf 23368217)) (lf 201987))) (node (node (node (lf 43324037) (lf 207161) (lf 43324037) (lf 43324037)) (node (lf 8034429470852228) (lf 15420568410140) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 102083) (lf 28364587050) (lf 102083) (lf 102083)) (node (lf 8530729332999330) (lf 22858985514) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 72205) (lf 203659) (lf 72205) (lf 72205)) (node (lf 6588487181) (lf 6767929488075820) (lf 6588487181) (lf 6588487181)) (node (lf 5984022775292528652) (lf 16385210637354) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65918635) (lf 15970863194168) (lf 65918635) (lf 65918635))) (node (node (lf 28097979021) (lf 12801165244432) (lf 28097979021) (lf 28097979021)) (node (lf 23801975441) (lf 27699223616) (lf 23801975441) (lf 23801975441)) (node (lf 108115) (lf 5779876012365832) (lf 108115) (lf 108115)) (lf 16868812368052)) (node (node (lf 14864921996436) (lf 6767926803721240) (lf 14864921996436) (lf 14864921996436)) (node (lf 16257413685) (lf 15346491738124) (lf 16257413685) (lf 16257413685)) (node (lf 6237280849675981850) (lf 13490529011724) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 204045))) (node (node (node (lf 39654023) (lf 213321) (lf 39654023) (lf 39654023)) (node (lf 7661178405) (lf 6768202486936606) (lf 7661178405) (lf 7661178405)) (node (lf 8036632797480068) (lf 15346766466084) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 5992772710976548) (lf 64346853) (lf 64346853))) (node (node (lf 27560057477) (lf 26216517660) (lf 27560057477) (lf 27560057477)) (node (lf 23801976461) (lf 34136456236) (lf 23801976461) (lf 23801976461)) (node (lf 7754883078391948) (lf 16795918460976) (lf 7754883078391948) (lf 7754883078391948)) (lf 33349199)) (node (node (lf 7121154581) (lf 8949219376785424) (lf 7121154581) (lf 7121154581)) (node (lf 32664022707) (lf 34144844876) (lf 32664022707) (lf 32664022707)) (node (lf 7755433910044820) (lf 12116138418184) (lf 7755433910044820) (lf 7755433910044820)) (lf 31773241)) (node (node (lf 9998687764228108) (lf 8950594840072216) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11056284544029722) (lf 16383592160268) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 25475669) (lf 8174475453420556) (lf 25475669) (lf 25475669)) (lf 213273)))) (node (node (node (node (lf 4650039322884967428) (lf 208165) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15414813339792) (lf 17477328719900) (lf 15414813339792) (lf 15414813339792)) (node (lf 99003) (lf 16246153730062) (lf 99003) (lf 99003)) (node (lf 30257029793) (lf 8314800894396430) (lf 30257029793) (lf 30257029793))) (node (node (lf 27017941639) (lf 215387) (lf 27017941639) (lf 27017941639)) (node (lf 23800925861) (lf 6767928951204904) (lf 23800925861) (lf 23800925861)) (node (lf 28104297097) (lf 15348377609254) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 8600951750447140) (lf 119401) (lf 119401))) (node (node (lf 54345359) (lf 51213370) (lf 54345359) (lf 54345359)) (node (lf 62743207) (lf 7190418176373814) (lf 62743207) (lf 62743207)) (node (lf 10892384785) (lf 32002333752) (lf 10892384785) (lf 10892384785)) (lf 55857)) (node (node (lf 14592727393412) (lf 12389920552984) (lf 14592727393412) (lf 14592727393412)) (node (lf 30698005) (lf 15346490689544) (lf 30698005) (lf 30698005)) (node (lf 114327) (lf 15961199505416) (lf 114327) (lf 114327)) (lf 33354337))) (node (node (node (lf 3412485) (lf 207153) (lf 3412485) (lf 3412485)) (node (lf 5263726380768838660) (lf 15417615608860) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 130743) (lf 14526155098132) (lf 130743) (lf 130743)) (node (lf 124645) (lf 12251945788436) (lf 124645) (lf 124645))) (node (node (lf 11278859) (lf 200045) (lf 11278859) (lf 11278859)) (node (lf 10492233063875594) (lf 7895478133890088) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 54367883) (lf 15348110221354) (lf 54367883) (lf 54367883)) (node (lf 17073762832552) (lf 14317294481456) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 9575653213214728) (lf 58769443) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8737018385) (lf 7261199774810170) (lf 8737018385) (lf 8737018385)) (node (lf 28105874065) (lf 16248990390376) (lf 28105874065) (lf 28105874065)) (lf 13096641922902068)) (node (node (lf 7656974857) (lf 7470652178059288) (lf 7656974857) (lf 7656974857)) (node (lf 16929599868054) (lf 15972884860936) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385173) (lf 11015017211916) (lf 65385173) (lf 65385173)) (lf 208131))) (node (node (node (lf 51714693) (lf 199997) (lf 51714693) (lf 51714693)) (node (lf 10351220159693830) (lf 54041628) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 5840188786643076100) (lf 28366684210) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576901) (lf 16240655521834) (lf 27576901) (lf 27576901))) (node (node (lf 10346570253) (lf 213919) (lf 10346570253) (lf 10346570253)) (node (lf 28596779) (lf 6768204365984812) (lf 28596779) (lf 28596779)) (node (lf 31864494795) (lf 28366106672) (lf 31864494795) (lf 31864494795)) (node (lf 28613165) (lf 8390129521055848) (lf 28613165) (lf 28613165))) (node (node (lf 28097987217) (lf 7048438636105744) (lf 28097987217) (lf 28097987217)) (node (lf 91699) (lf 33336389696) (lf 91699) (lf 91699)) (node (lf 108227) (lf 8313150821636104) (lf 108227) (lf 108227)) (lf 33353271)) (node (node (lf 79387) (lf 7049676660438040) (lf 79387) (lf 79387)) (node (lf 8739115545) (lf 15347297047564) (lf 8739115545) (lf 8739115545)) (node (lf 128733) (lf 5851894561392652) (lf 128733) (lf 128733)) (lf 215313))) (node (node (node (lf 52240007) (lf 211277) (lf 52240007) (lf 52240007)) (node (lf 6587436553) (lf 25811255326) (lf 6587436553) (lf 6587436553)) (node (lf 54366919) (lf 15348108648484) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 6204153822991396) (lf 64342693) (lf 64342693))) (node (node (lf 14041896524426) (lf 26894700572) (lf 14041896524426) (lf 14041896524426)) (node (lf 31855040141) (lf 6768205439726644) (lf 31855040141) (lf 31855040141)) (node (lf 8318658068973708) (lf 14526162962482) (lf 8318658068973708) (lf 8318658068973708)) (lf 62770895)) (node (node (lf 11422415381) (lf 7190413076100112) (lf 11422415381) (lf 11422415381)) (node (lf 8527424074368146) (lf 34145369166) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 45639) (lf 5992631513925640) (lf 45639) (lf 45639)) (lf 33484826840)) (node (node (lf 19666394952718) (lf 30104666136) (lf 19666394952718) (lf 19666394952718)) (node (lf 17205014647962) (lf 14519711049742) (lf 17205014647962) (lf 17205014647962)) (node (lf 24422941) (lf 6908250365648908) (lf 24422941) (lf 24422941)) (lf 211229)))) (node (node (node (node (lf 83589) (lf 204071) (lf 83589) (lf 83589)) (node (lf 18979) (lf 14041878648860) (lf 18979) (lf 18979)) (node (lf 50687647) (lf 16795909548046) (lf 50687647) (lf 50687647)) (node (lf 15491736383648) (lf 15964432289812) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 27017941637) (lf 215393) (lf 27017941637) (lf 27017941637)) (node (lf 23800924809) (lf 7894103744345128) (lf 23800924809) (lf 23800924809)) (node (lf 8177645701663940) (lf 15350793537574) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489412817325690920) (lf 8319477040074790) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 6581132813) (lf 50415168) (lf 6581132813) (lf 6581132813)) (node (lf 87719) (lf 25012237366) (lf 87719) (lf 87719)) (node (lf 13040393745) (lf 15971289976900) (lf 13040393745) (lf 13040393745)) (lf 27566641)) (node (node (lf 14430743) (lf 14588952197144) (lf 14430743) (lf 14430743)) (node (lf 32930876053) (lf 15347295998984) (lf 32930876053) (lf 32930876053)) (node (lf 8670640303869078) (lf 8176261622958088) (lf 8670640303869078) (lf 8670640303869078)) (lf 33342017))) (node (node (node (lf 5511685) (lf 205107) (lf 5511685) (lf 5511685)) (node (lf 24337795717) (lf 13219120837660) (lf 24337795717) (lf 24337795717)) (node (lf 17068593) (lf 16246155302932) (lf 17068593) (lf 17068593)) (node (lf 124647) (lf 11704364717092) (lf 124647) (lf 124647))) (node (node (lf 37558923) (lf 205711) (lf 37558923) (lf 37558923)) (node (lf 45438603) (lf 30108860456) (lf 45438603) (lf 45438603)) (node (lf 10354461197) (lf 14526160865322) (lf 10354461197) (lf 10354461197)) (node (lf 29152811) (lf 8176266991667248) (lf 29152811) (lf 29152811))) (node (node (lf 21647138441) (lf 65111672) (lf 21647138441) (lf 21647138441)) (node (lf 10700453749739536) (lf 27429214266) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 30253882057) (lf 16798746208360) (lf 30253882057) (lf 30253882057)) (lf 33484557013)) (node (node (lf 9857679021583380) (lf 7470927055968280) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8739122729) (lf 16385201724424) (lf 8739122729) (lf 8739122729)) (node (lf 59093657) (lf 6906326220285964) (lf 59093657) (lf 59093657)) (lf 198921))) (node (node (node (lf 6907426824589445) (lf 209815) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 44387975) (lf 65073180) (lf 44387975) (lf 44387975)) (node (lf 27567426181) (lf 28374548560) (lf 27567426181) (lf 27567426181)) (node (lf 28625445) (lf 16791485081650) (lf 28625445) (lf 28625445))) (node (node (lf 4830535840238408708) (lf 219519) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 12868109) (lf 7473128763594796) (lf 12868109) (lf 12868109)) (node (lf 28105345677) (lf 14527773057072) (lf 28105345677) (lf 28105345677)) (lf 31871060172)) (node (node (lf 39660179) (lf 22586347536) (lf 39660179) (lf 39660179)) (node (lf 5516420955310679586) (lf 28506630216) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 11967695381) (lf 7328125834763272) (lf 11967695381) (lf 11967695381)) (lf 65400503)) (node (node (lf 15480339) (lf 7190826466705432) (lf 15480339) (lf 15480339)) (node (lf 5622748059043647512) (lf 28356669452) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 114331) (lf 7329638200133644) (lf 114331) (lf 114331)) (lf 214291))) (node (node (node (lf 70153) (lf 215375) (lf 70153) (lf 70153)) (node (lf 14103629321) (lf 33327476766) (lf 14103629321) (lf 14103629321)) (node (lf 8106588688450694) (lf 15350793013284) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 8315216164049956) (lf 27577895) (lf 27577895))) (node (node (lf 4165213707) (lf 42810398) (lf 4165213707) (lf 4165213707)) (node (lf 31855037069) (lf 8738942608244788) (lf 31855037069) (lf 31855037069)) (node (lf 6020685853485732878) (lf 16246163167282) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 56941)) (node (node (lf 4974933053049678340) (lf 25807585296) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 7664330277) (lf 33344778336) (lf 7664330277) (lf 7664330277)) (node (lf 36375) (lf 8314800089090056) (lf 36375) (lf 36375)) (lf 33355323)) (node (node (lf 42286735) (lf 13765120637980) (lf 42286735) (lf 42286735)) (node (lf 15493661) (lf 15346492262414) (lf 15493661) (lf 15493661)) (node (lf 58043085) (lf 8385994004389900) (lf 58043085) (lf 58043085)) (lf 220445)))) (node (node (node (node (lf 99975) (lf 197931) (lf 99975) (lf 99975)) (node (lf 84643) (lf 12805997094940) (lf 84643) (lf 84643)) (node (lf 66945695) (lf 14522128550932) (lf 66945695) (lf 66945695)) (node (lf 54885) (lf 6274108103346196) (lf 54885) (lf 54885))) (node (node (lf 27022144137) (lf 202083) (lf 27022144137) (lf 27022144137)) (node (lf 15966585310372) (lf 8738940997632040) (lf 15966585310372) (lf 15966585310372)) (node (lf 8177645701663880) (lf 15972892725286) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481411273) (lf 8315629286219818) (lf 33481411273) (lf 33481411273))) (node (node (lf 10884489743) (lf 52528712) (lf 10884489743) (lf 10884489743)) (node (lf 62740111) (lf 26891292726) (lf 62740111) (lf 62740111)) (node (lf 25469517) (lf 16795923703876) (lf 25469517) (lf 25469517)) (lf 32302643)) (node (node (lf 41759383) (lf 5921852599843864) (lf 41759383) (lf 41759383)) (node (lf 32796657812) (lf 15348369744904) (lf 32796657812) (lf 32796657812)) (node (lf 23374361) (lf 8599298724896776) (lf 23374361) (lf 23374361)) (lf 49729))) (node (node (node (lf 18098693) (lf 198969) (lf 18098693) (lf 18098693)) (node (lf 6345029317903492) (lf 14182002491420) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50684577) (lf 28363014180) (lf 50684577) (lf 50684577)) (node (lf 120515) (lf 11704633152550) (lf 120515) (lf 120515))) (node (node (lf 40705675) (lf 202101) (lf 40705675) (lf 40705675)) (node (lf 8245948021818506) (lf 6767792049121324) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005453) (lf 15972893773866) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 8600953361059888) (lf 62248619) (lf 62248619))) (node (node (lf 23794621065) (lf 20438855696) (lf 23794621065) (lf 23794621065)) (node (lf 50684585) (lf 33334816826) (lf 50684585) (lf 50684585)) (node (lf 14390073069712) (lf 16799286225004) (lf 14390073069712) (lf 14390073069712)) (lf 17075377129684)) (node (node (lf 20574972553) (lf 6767789364766744) (lf 20574972553) (lf 20574972553)) (node (lf 16255315497) (lf 15344344246284) (lf 16255315497) (lf 16255315497)) (node (lf 47691) (lf 11428944694284) (lf 47691) (lf 47691)) (lf 208137))) (node (node (node (lf 6036999) (lf 202053) (lf 6036999) (lf 6036999)) (node (lf 60640903) (lf 7893140329486366) (lf 60640903) (lf 60640903)) (node (lf 8036632798268098) (lf 31999213678) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 32791128120) (lf 62247653) (lf 62247653))) (node (node (lf 27560057483) (lf 13426105548816) (lf 27560057483) (lf 27560057483)) (node (lf 28596773) (lf 7895890987624492) (lf 28596773) (lf 28596773)) (node (lf 29715958413) (lf 16246162642992) (lf 29715958413) (lf 29715958413)) (lf 16317982808236)) (node (node (lf 47001235) (lf 23123220496) (lf 47001235) (lf 47001235)) (node (lf 24609384083) (lf 27702369356) (lf 24609384083) (lf 24609384083)) (node (lf 6128138514200037396) (lf 8172963088050184) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 127609)) (node (node (lf 49100427) (lf 25809682456) (lf 49100427) (lf 49100427)) (node (lf 95803) (lf 14527763619852) (lf 95803) (lf 95803)) (node (lf 128715) (lf 6204150601765900) (lf 128715) (lf 128715)) (lf 205077))) (node (node (node (lf 9808654857) (lf 212309) (lf 9808654857) (lf 9808654857)) (node (lf 7661177353) (lf 7189454224644136) (lf 7661177353) (lf 7661177353)) (node (lf 14112033289) (lf 16247770109988) (lf 14112033289) (lf 14112033289)) (node (lf 61198023) (lf 8315628480913444) (lf 61198023) (lf 61198023))) (node (node (lf 38084235) (lf 51206188) (lf 38084235) (lf 38084235)) (node (lf 16241060825228) (lf 27427641396) (lf 16241060825228) (lf 16241060825228)) (node (lf 8389164252632262) (lf 29981968440) (lf 8389164252632262) (lf 8389164252632262)) (lf 29151793)) (node (node (lf 24333593221) (lf 27418204176) (lf 24333593221) (lf 24333593221)) (node (lf 30698035) (lf 28366126640) (lf 30698035) (lf 30698035)) (node (lf 111303) (lf 8314937528044552) (lf 111303) (lf 111303)) (lf 65922747)) (node (node (lf 25946308241) (lf 12804386476060) (lf 25946308241) (lf 25946308241)) (node (lf 17062429) (lf 15348102881294) (lf 17062429) (lf 17062429)) (node (lf 65119) (lf 16786373242892) (lf 65119) (lf 65119)) (lf 217375))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2039b3214c8cca79184866ca805a0268ab63e449874458f81203db1a3b28c9a1f19aba13a8cee4278d2e23c915e39891823d590c245f8f5242889866c5880e56455b322280aa33888c5564c2ea7838cd636d8d7237e9b39203c7c66ae89662039b2a221807e229480f0ba87c66ae843e3388e0e6cd880e31e8db1457caaa2ad9b2a453c88a02a8ce2232509f0ba9b1a3b28c9a2619b161f19aba10f914a3d2909e457917a3988e562aa8ab63138e366ca888a02a8ce223389662039b36368859e1829b01203c7422709a960f29da620388161ef859a1b89b020108d7e15f4fc36bd87c66ae9b1a3f084c614c9b323268eca33b95922aa8ab66ca888a02a8ce223288f234b914e3d5908a76987b1564daf63f085326cc8cee6c68eca131843256c8c9a45d8e613f0c7c66ae82ea6c69e466ca8cb22ad95926cc8eca5d38e613d6cf5a3f0574f13a8cee10c917656ccf464088499564c7c66ae82ea7919b2a2ad807e10f8cca121809a3e4da960f28f9153fd176445d19640f4f9332c88866c69da63b18e6245f91823d48f5642890c220588a6171859a2599b366c08e5b35f8db5261c4321f19aba0ba9b1a0a98e3a1d186b24188f4645d89867919b2a32c8ab63b18e59261db1a1d1843238e87c66ae82a61ac90663d2902613185326cc8cee12647c70ba843e02887c66cd8cd6121848e14c86e61c8872e6cc9b166cf8c9a26147c702882ea6c6843e1f186e61c8872e6c59b3e38e8ca626184863329b323b28e5645d8f4640890622508f6b1859af5274c43a00480b21ac8742130494310e84ea1d18941261ce3a10e8f6a6c647c71f19a9602882ea6c6843e123847e3248cca337851e6cc9b3e6bd89866c0870a6cf8eca13189d207482866b449d333b804205b9aae78790223d191760c78aaa39849870ba843e028847e1f19a961a09e011f1c98617187c5261c9866c080a20ba9b1a1b987221cb9b166cf85c610e8e3a32989d27918f6b131851e14c9af66cc87463b28e5645d8f464089062250c942277c0121ac49d36cf9b160638d9a0ba9b1a10f9b2a1f28982274848614785326bd9b321d18eca56495b23ab875e2c18ee1274c2ea6c68cca11c9b3253f84ea1819af5261c15e1689e521f1c0a20ba9b1a10f848e33787c66cf47cb2778b9a27447c71c295850bac43e17985e21729b366a59b027939e266ca8ce20ba867212243634598da10bade266ca8ce21799b361789a961729b02793815e35a85821b99e526ae82ea6c587266cf8ca66cf9b1a6ae806e0f2815e35a843616097565d397527978f4640f85621f287c60d88da206b916625cd1223e443630f2888a259898625c88c62338b8e2d691162b48f6a2f991260d892961a48872521436352a82260d893360e19df621f83ea10943630d88c19797c06e0f2888a3e08fb2426917606b881625988ce2aa82ee1e98e610bac06e0f2888a05784361f082a6158903e3d18f823ec81ae0ba89662aa88cd794c6e635a84361c8872e6c69b166cf87c23298e3a158903e4118f463d4909a45d906a2028e561dd86ad789c5e26a585ca6c0815e1799b3635a84361608caa2609e267969b161f08562794903d796c07622187221c99aba6cf83ca2ad81ae2299e573e290bf46390bd789c5e26a580761799b362608caa22185ca6c09e4e0578d6a10d858210f86721228c5e3379b3e368915a4588f463d4903e42f856222987be1f08ab66c59e266ae5e533d1915a3685e4f0578d6a10d858210f802a01680aa11d80a26ca9aba2218caa26083ca06b8f823e28f463d4903e42f856222987be1f08ab66c59b3e792ce461b75e4710f80aa3388485790c87e6b45e3f1d19b1978ed18e4044d93364818615f5e376ae9e331c19b1978bdb1a78ac70a6cf5e270ad86dd788ce166cd52bb3d4913e31446d71b486d600a8c5e1234dc36a586566ab82a208b92b936ecdba3168dc1787c436030849d786cf9a785d1a23fc5e132bc8ffa46491114d4c7a21dd87a64d45dab1df87aa4e35da721c9b19768dda676a8dee7685da776a9da56cbdb2e6d089826a65e0f3839b35782c0ba33b849d76ace0e37e9da9357ce463308e7d356cd5e3158d59781cc062da8c2d282cc0a2825e0305d85ce0745d9766a99a62cb5d677598e2e3889d95759dd623849d6577fcd823794f033c08efe3235dfb21b86ea1eb494333b84a124dc9422bf8935361c88a2b18cda2334d833618d822f15df72dd839177ccb760e55def46790fd77acbde2af83ce440d102779d1923f9495f2578a0d778cb663018a627758b9a3095ddf30288de2548a562805ddb3018a62282c8de2825dd72378c062988a01774cc0629b8bea3095dcf0dc9dcb3fc91a23f251af2de83950e6d00244d91ad0e1c39a2c18385771ccc23535dc319a8a420668255575cc020e89dbd4e4c6a21d347631d895d658d876657b47634ee93921d89381575c78a1dc95d576fc3360f65dbb6ce9b3637d9b1176dc17205e8bc576cc2b61b65daf02581d5) (ReplayFast.packedGroup 6 0x409906a44f8c4a6c689df1d189de125513f53e80166c589a64108f4a4098eff6bd9b0210d89fa1319e3e12649a753e9b0210d87c21f1401705594fa0ba9af66c084363f689fa1319e6a0059b3617e8d6a05b855e6ab904640a9e1d005de6a27e846611a815601094fa6bd9b0210d8fda131843e5d4975a17b9a9679b849a1279e1e1d080166ab86d21b6817e1ef8efe31e8e3639185561939b3e4119b3a3d48d6e44f8c5232c9b2a2698dad79bc9fa53e9b0210d8fda13182ea6c490224098f463d29056410855e35b9b3a1939b1a6ab886e6cc5e6b05594fa0ba9af66c084363f689fa1319b123118cf21579b3a40f8f466c6905621b959f19b959e6cd85ee6a59e6708b9e631939aad797cd6e6ce5dbb1c89e3e6c54f433d0801d53ec2ea18e94fa76e5b3308b866d53ec9fa6cc847253e8fc16ccd4fa0ba843e6cc8cca123809a4ad863e3f09db94adda963f686ce0ba9b126ab82a208b92b56ccc9fa0ba9b126cc854618c8dfe6ce5e5b1498e2a6cc54fb0ba94f9794c4321d186ad78bc0c278b849d793d022465905619b5e333358db1427c43212780c218d9aad3f6c2ea6c48fda4275e2f33c863a6ce509f16082ea6c485b26cd858a4275db345e919a45250632aa8ab66ca89bb22288cf27088cd229c88632c8ab622949a726e89a62f149fb0ba9b1210f89fa1609062121809a16b9a95418c9fa0ba9b123f6ccd616c9b353d9d1964184f573d98fd927ec9fa6c64dc32ef89d5310d06a463904527ec9fa6cf82ea6c4886e3709a9678b8f5630f8c4232c9b2a7919e0e1769b02057855e40f8f4642697566ae872276c57576a586ce0f288153d5de2e3358dc26a582ea6c4886e27e9b3e1b3843e76c9e325d5848a17687226c09aba10d815e0f2806e205909a42890a63d18f523d5903e45f8f8e15781ae31389663978aaa2ad9b2a78dc88a2335e333709a960ba9b1221b89fa6cf86ce02a80a26ca9aba0f28ab620590a23d4917e3b18e6176cde2e33589fa10f9b1676c975612080a21ce5db310e9e2e0ba9b1221b86ce1769db26c05e2b33d8d55788ccf6354574f430918345b9181370c2ea6c4886e1b3843e026975617585ee6c084365d3848a3709aba1c89b1676cc7c21f19da72038809370c2ea026975617b89fa6cf9b365d38ca61759b0235a84363708aaa2ad9b2a22288ce2598da24568f4640f855e0599aae1939db9370c2ea6c4886e026975617b974e1759b0276984da6bd82ea3705da727e9b3e6cd8ca635a843602686ce0ba9b123859dba6cc8cf63548ebe398917645e917e3d18f4a3d4903e4169162157866e3688156089896607557570ba9b1210f9db21214dc31919db927ec9fa0ba8dc253ec5da5d54f873e194f74669059370c9fa33786ce0ba9b1210f9e4612084861cb8726009805a0269aba6c69b166a583ca21b94f66a59b2a0ba9b1210f87be15f8d7e18d9b361f28dc153dc43a0a9880642690a23d18f524188fba45782e21de94f620794f927eccde1b382ea6c4843e6c0843627e8482121872e1c9809a6ae9b1a6c59a9621b87c23e449fb0ba97566c08cde10f89fa1ef87c26c58726792802a12249fb17b9a966c084361b382ea6c49da61cb89f9769c5ee6a59b0210d8cde1b382ea6c4843e12280a227edaba21d8f911b5c43e1b546cf1b389f945acf6245a46cf1b382b678d46cf78886ce1ef9da5789d1964085e231b9843e10d843a6c09b166c687061c29aba6cf82b61f49e491b3c6e61b3843e78b8cd612280a278d574f6cd82ea6c48cca5d35e0f10f80aa3388489370c98237046cf1b389fb27e9b1540acf5240a51434148d0b3148f6245049fb1ba9b19037c88e03789fa34288ed1b3c6e60ba9b1210f9e326ae80a21b3848e76cccca3359e226cc47b735a85591b3db1a78c9aba1b9843e1b39db23919e291b3de267839b0211a9e326ae82b602884c61b982ea6c487421b387c640f8f4641f870a21b9b3e3a08ebe1ed835a0c35e4336b8d7b35d8d7a2f15e2f6cd959f0ba959d1f1c5820ba87c66c45e2778c9aba0ad9da71b9843e7695e0f78c9aba0ad86e610f87d2769de4a78b5ad310f8cde391848e00a86d91f1c7c61569a9635a85ee6cd57575679b355d3ce166cc559f3879b111f1c15e16385550badb1a1f19aba1c182e9564d026563d19a41042eb18582e9560cd02354515f0a986a941bcf5641b4f930f2815e1668806155880f44590990badaf610c87c66ae82ea6c68f926cd860a6c0859e203805a02680aa6a59b2a1f283ca0578caa260958279681ae6c58f820a987461f08f4641886a9203c80e6cf860a6c08cde6bd84321f19aba0ba9b1a10f915d3e4c80e6cf8cde6bd84321f19aba0ba9b1a10f8f923f09b021669a96026915f121848e14c87266cc9b1633b82a61d187c21aa90663d290261319e1e1889aad3e4c2ea2039b3e7698cde3e4909f6c08fc335f8db13e4de422039b3e6bd82ea6c6957e1c99b161d187c25638842567480f6bd87c66ae82ea10f8fc2)) (q (ReplayFast.packedGroup 6 0x427cb3e2a4909d5d5c22a0f35753237893d53ecc020ea83d944dc91243fd0fe433d19e433509f2b0836e419d0fe4678fcd418d0fe4678ff5410ccf63c5503f0d1838d408c1fa09650132a68e6e3608c8d400d1364004fe34678fe13d2cea6345ce76344cb5e3b7445b0208459277cbee22a8acd233cd163448b2d039c44234580e51f4c17607447c732f8d511b5c58236c45873338db1079c5860059ae627781e6161c7d26c580166b9842e1f19af6185862e19186426c49b026ce9aae1618c3e411918e40486d51f1cf4a6c087d26c580166b986f61658f4a6c080166b988ce30e900a6ab919619387c66ce4f4b0059ae6182863a6c49b3a33c909e408919640285a61f49b160059ae61b5c6d623347d30059ae610b9b1a3d29b1213c9752419900a465902240f9af61f49b0218d9e2e6ab47d340f9af61f494fa5d4906640291966c680166b98f4a6c484f21f18c3a418503f5d49066402919640f80166b9842e18b864619090426c057533d29b1200585a66b954f735f8176177857d428d4f640350676c680166b98f4a6c484f21c088cd1f4c7be1f49b1a0059ae61c08f4a6c49b02161886e13c88ce404918e42888093dac1822f14f4b1128f6a3d28f6a1829b0253e81e60059ae618586226bd8c3a6ab4f6b0799b1a0059ae61ef87d26c0870216588ce402919640f9065079db1a0059ae61338f69077c1de00981e5567cc6a36c557f0c4835a1ee55072de83913d2c0163d29ae553edb1a0059ae61c387126ae9b3e462c44a54147c735b87c5410db3a6ab8c3f35b94f9233c0166b9842e2334c3b030842e30f849e30e8c46115918a53e4c3f10b90224099196466900a410845630f94f9233c4563b6845232b9b3e2339b35429d16e42955070ad872a79254fb059855d1f1ccf21f153f72f98ad14adcb723528ee1462d11640250c744890c544fde2640250670059ae610b862679785593f6d50a54187ea4fd4f87025830d3d8ccee34b4f4b16e859616f9a966c09b3605d8d7e3d24f5335a8da13d2c5ce15f4f4723980553bfc8862ad88a13bac42e16181661559046463901211849fb05989f9233ccce0059ae6016808201e80726ca9aba6a5888a2b188cd3b6c42e32d871a1154d87056822e06949fb10b858615549df6c484f26c649a73308d55205c0a62b1831d1b5c6ee6c640e703984c11b4c0a636146cf3d89189154ceda2c08ee90bacd7236c401700582ea6c49e5a27e43bf0ef83ba015401753e9af66c084363f689fa13186ce6c689a60059b161d1849a4098f4a41090661f09e523138559005c2ea6c69b1221b8552269801653e82ea6bd9b023f689fa13186ce6c486d611b87226ae86d26cd8d6a1f18f46415909a19b89de20546d71b5957d1b4c9fa0ba854633286d235c855236c47c710d902240f849e003855d1b5c82a20786d5154c5521b4db3a0ba8e066c4455327e846626982ea6c694fa6bd9b0210d8fda13186ce6c485521d0849a4098f4a410864e6ab81661578d6a6cd85ee6a582a221b822e20a92c5154d4fa6c084363d487c61b485523bf46d310f89fa11994fa0ba9b0210d8f521f187be1b482b66ae9b1a3f684c66c4855e35a9b3617b9a9601b886e0f2913e19b8f86069513f0ba9e666c44f5327e89a653e9af66c084c64108f4a4099e1e79849a70ba9b1a6bd9b123118cf26ce8efe40f8f46415886e2694eff53e9b0210d8fda3d449a76bd89fa2698cf26ce82ea3f684c65679b11269daf633c9b3a27e89a6026846e19392b5269daf633c9b3a31194fa6c084363f68f520ba9b126c6886e3bf843e27e8546332848e6bd94fa6c0843613186ce40f90423d18f4a41f90261ec849600389a66c587263b19b3d3bfd4fa3119af633c9b3a6c084363f68efe3d1903e3d4c55e0599e613bfc2ea6c49b1a10f89fa1518cca1239af621b9dba6ae80163f684c6415909a19b9752277c2260f281d26a540173d48c4a2779b1600580260ba9af63f689fa1319b1210f9b1a1518cca12387221c99aba6cf886e44f903e3d19056456917619b82265d58f5230e8cf26ce864e6ab822e6a581e62598efe3689b353bfc6ce3bf57530ba9b1221b8fda1b388153d4c2ea6c49b1a2779b16009843e00589fa1518cca123886e53e8fda131913e40f8f4642687226ae8f526bd97526c05757009843e00589fa0ba8546332848e44f903e3d1909a6c49b1a2779b1621b87226ae8f5253e9af66c08fda1318c465d4de1e6ab816e5d5513f3d4815653e9af66c084363f689fa131855e3118d6e78790637989b393d4c9de6c58016055802653e82ea6c084363f686ce6c4843e40890263d18f4a4269176410855e30f8c4e35a9b36335848e1c887266c69aba6cf886e5d58eff4188e5d277c15653e9b0210d8fda27790263d290421f08555277c15626994fa3bf49a753e9af66c084363f689fa13186ce3118c4a15790424118f4a3d49b1a409906a277401753e9af66c0843627e84c61b380166c589a641090463d28f52) (ReplayFast.packedGroup 6 0x7bd42172328cd2275420b08282160155f6f2359f6d7efcff23065fbb04c83857edcea63c5494f04c8395007c94e0075fb33508c8d7ebcce278d5fab04f9df5357c732357873d7e9cb2a0e55fa30cf83957e7caee27a5f9b0ea91a17e5cb8a0f55f9335c8db5463cb564635f8f034853d7e2cfe20f35f872fa9e057e0c32e1e09de544dc89a2f691362af5f7f0ca81fa0da9f7b76e9f4d243c8d607e890e7d350674198ac1243d0b22435f772d98c2d7dccbbe2765f6f07e91557dac14600e830d7d9d0f23ff5f6326d81d97a6ce4e7a65f5f02581d17d6c08a0515f57010830d7d4cc6e39f5f2324490ff43f8ab90d2c34a7c85f4f3fe90ee4555f4b02181da00d81457d1c8de280495b25689cd0dcc32e1e083717d0c0922305f3f3338ee17cec9562f15f3705b81e145bc35245b5f332da8c257cbc32a0e883d5262c89a2af898a7cad0da4415ec32f6889a7b08abd433c90643389897c9ddee2bc88f62af5f231af82c17c7ccda2314e9325489fd3a1ce923178e857c6cb6a30d5f172e289e97c4cada7c3d5b21cf5e4b2f882d2779889a7925f0b2d98c257c1ccc62315f0337a89e5419d0660da5eff2f98b563095efb02a8ce21235ef725289e57bcc722149875d7bbcbd67b95edf2c88ee57b5c0a62315e4b4198abd782cf4241f5deb2dc8d4a24e9dab2c88ee15d6c3a2796519f2678bc5466cbea309519737389e524dcd4a24d519333188bd463cbe630b517b02280922b340d70358b2d45cc8b66c4516f0d28055457c98a27990ea43750133999011455cbfa7b7513b2d89ed5274c4422744f9310d8f91448ca9277a511f2d197592fdcbf6792445b32e8459446c7a276a511310e915d439c4ee78247b710d87b50f7cc020f7449710c84951acc43a1ac46af10e86ad1adc43a1ad46ab10e86a9127c43212744a710c84a5126c432126455f10d855d155c436155456310d8561156c436156456710d8565227c88622748a322188a1115c42e115446310b846127acbfa27a4ac32a48ac12aeca922ae43d730083d50f8cc020f84f0f2ff8f0d27ccbfa27c49e72fe89e527bcbfa27b445f10b845d114c42e1144f4f4638f4d3eed18e3ee4f774638f75421d18e42150e3466917942ed19a42e4fb74668fb5403d19a40350db45c90e53e8d1723e84af34648af10aad1920aa503b46490393ead19e3ea4f5f4678f5d42bd19e438494f42b894d432d0ae455508b42b90c93ded1223de4fbf45b90893ebd16e3ef4c534658c513d0d1963d04c5344e8c512e3d11e2e34fab4468b8d2bcd1122bc494f436894d0aacfae0aa4f5f3ea82a9007cf5e0074f4f3d3801d7baccee128c43212843db30083d97b9cb46306cbf63064acb2d68bee2b24eb33038eb178fcc0678f5eb72de9eb5229c07e2294c3f10d8c3d6b4c7266b4495f302895d123c43e123448b10f848922fc88a22f48cb22288c9392caa239242c32a982c1120c43e120448710f848511fc43e11f44c311084c130ccc0630c4c2f3018c2d30acc0630a4c273018c252b6ca9a2b64acf2a68acd2b5ca9a2b549632248961230c88a23048c722288c5280cc0a2804c373018c3523bc88e23b457f111857d281cc0a28149ff30289fd283cc0a2834f173038f151b7c44a1b746e311286e11b6c44a1b65ee30d191ad0fccc120fc54f711194f5364c4463645dd32d99dd17b7c3d62e289e97b6c95227550430a5814d1d4c32e1d44eb33ac90417b5c38e0e582f60495ed32ad99cd7b3cea63b950cf43390e17b2ccca3555ec70d183917b0d0fe2415ebf2549ebb2fa8a5a2725e5b300832a0f650d310f9e5942cd1924344fef42c8fed41ad18e41a5eb73ab8ee52afca922af4f9f43491923e75eb343a8f997a1cbe27a15eaf2de8edd7aacee633f8b2d7a9cea63b75ea3226890576fc73676f87397a7c0f20dc5e9b2a482c62b05dbf0288485468cc0276f4fa742c8fa543ad1a243a5e9733d8de50ddc08607443670dd8ae20d95e7b30183fa79e4acb2a68ac97a4c19a2878255277ca9a2775e8f2c18b2a3b75e6b31c8055779cb3e79a4ad32a68ad13f4cbe20668fd277983cd7a2c30a0be80557a1c19a0f35e833019e7979fc13677c412704981120155097467909541cd1a241c5e7b2db8c2d79dc8d6443d1a24438af179cc69e1d351ab46a90f345c90f179bc0f60dc5e6b0b4836d4e4ce9a1da93912b4c3062b45e6776d8055798ceae3b75e5f03d8369796ccca1205e4b2d08a4a30653f72a693f5401d0b24015e3f2fa8a7630a5e2f1d39077464907576ed1923f45b3f3aa8ea23235b3b2bc8fca468910d45fd18e45f5a970cb9b395d6cbf60ea8c1a44991a20ca97593fcda963fc5b3b2d18bf60ea94fa0f65b373bd8ef23235b2b2a68bee2b45b1b2a68ad12b2c8aa2b25b1732f8db16c4ca9a2b25b033f88fcd53eddca0db41530ca94f9053c14e0088151376ccbe3554dd73758dda3235af739a8e723235ae72de838d6abc7661d35a9746891255d6cff20f6503f2de903d))) (q (q (ReplayFast.packedGroup 6 0x45a85ea5ee97065df8da25f6516b5d9987269f9a36368cac67cf4d6719e85823028c065e785ea6618cae3598456407916a368896637c8a8265d578f030849d4a9da6217a97c5173e132173978e4a9990663f862663758ff6358e1e63f58d733d8c0a3038d7237952a716098d64a98e0663752a718592a633c98cd63dccf2127578f84c98f65e39e1e38a98dd7a5cd6e5635e1f63d85ea38398fd5fbcda632352a7185862618898ce64197ee787959230f45cf84c978e17785ce63f98de15c92a63028c0e37d9e9664152a717398de17798fe38598f54a8cc0a30192a228a92a584dc35e4d9612f2eb8baa84b6133119a1323c98c0655b5cd739d9cd584ccc0e55e601b2cca01984bc6ba1f7612b1d1952540dd0ca40d61270328221848e12265785e25e7612317285d65e9611f5e986265f4611b69d86466516117059958f563866d817c07211444fb8179a0e66884fa63a61132de8ee5817e05e66e8502637605f13c850e63d437f0dfa05d563d58e1575c5f8449c5e1c59d01844c6fa1bd9c4178fcb6e1039e3d843cb6e104838d842cb2a1918f15841ce461b66103021826282856a728f96a55aaca1a28896a95a9ca2a29196a57fbcd7236b5f3f2488cc602488c9735cb7a0c19b2a7358ad5764cac24409e85763cb367fb5d5f32f9f3d3fccade2bb8c1a3fc83d9749ce3a7945cd73ab83463b88392231c09233189222315b1f7649d5e3859d8d6becd7e33585da36d41e3175809a0785aeb6be9d0a73584e66ba5afb6c784ce13f9af96c7db1e1349d2583fcd2254360fb83e858a1699ce983edcfa1659d396ebc59a1659bad6f2dbca16e9ce583dc73e0ad86e183ce0f216685ba73b60f36f485966ed60ef00980420c460eb008803a0c460e726d8a81838c38205060df023a0db3358485835df9a5d5cb325d560d3066825d833ca5a30960cb3378481831c09a11f60c304a811a01560bf14b847d82ec0420c760b7025831d82cc9ee82bcb7e30660ab0558055829c09e828c16e075609f05d81d52b6c0a22b64b8302880aa2b349e72e089e5826cffe43c8ffa30081fa2358af22e089e97e2df8a3fd60973fd819a2f89f890dbcb520db60932d58be66c49b1a029830d277cb5a277608f290819a6f8608b31a8d4d821c0960278acd811c09a8115ff77fd889d820cf7a45449f727d8a81819c0860755f0325289ed400e0664009f99465ca3625288d6465498b28d894a7c0898981bcbea81b54fb0b48b3e0e894f981fca6a30c533b3c6933981ecf1a4c45e772fe9e7581dd0b23b0890581ccb6629e8c3581bca7630c606b2d480f60dc60670cd939141ecc7a36d49632588bc5400d00241e603380c83d57fbcbda2269fed53ec33653e91a17dfc8d67df606381885a616585ba6ef60638189ba61669cdd818c58a16b9ba1817c2ae0d55d476fc859a751605b0289633337848d589d6263c79631815c32a53e9e59814cbda2529ec238389897dfc0f67df49272f68ac1245c9262458b2d33eccfe33e8b2d813cbce2b0604b28d913571ec32a53e5c7371e86fe71c604733585ee1235caf0cb836d71edc7a72b60432268abd80fce524b26037059855571ec6f671e5c731c69c71809c68a1805b4b39493d9563d58e4165aa76d29aa60909c19803c2ce80957573fca0190c8c0f20d943170c8802a0c5512b44a95c1566c026051512b4dd95a650d912a566840680394c23c6959a10592be5728fee39390672da9e613fbc32a0e88b3e0b48bde4198ac243e910a7858fee5d583d5803d5a620c95cd7c9c3a22cf82d22f78b6a3ab8ede3938ac243e9e16796559b4dd84061059ffe2cf82d22f792be530959a0e8832a3a795d63fd8ffa3f89dba0f3836a0669f2656d9dd256a5fff20e95cd52fddca575537302681d144ae00e570937680d95a644a937220b94bd4dcd5a63c995ce20f94c144ae0364dc943657182d22f795a656694c20cb83fe4af8a52806912a44b9dee76e8ac20da8e4e03d9ffe2dc95a980de0368035e3335f9e31803e00e571603757094364dc9376569a03620ca03980dd5a680d882680ed5ce3c995c580dd59a571832a80d9f9a56860370b48bde3fd8ffa7859dee76e91262b08abe0da9de67bb8e4e22580ee1de95022919dea56a60337d989f180bcb9a309602b3918e89809c7660db5e9f1ea9e9d41cd0723f260233378e7d807c0fa096601b2f38c19805cd42154601333d8cc2323600f3cc95c9802c09a1234d4734e8d463236007333a00335c8c8d7ffd5c63cc8f265729ea65735f9707e9f9627b5ffb3528ee556fc1fa0f553734dc936e2d195bd4dccb3e2cc93717fdd08a4075feb3c58dc67fa89f10ecc0560ec820e0fc5ff30e883d923bc8ee2cb5fef2ae9f2a2665feb43d90060f75f9f7e783d57f9de9237d89957c9ca9230083364688ff67c98ff97f8ccc27718c6e3a048bf33688bd7f7c16e0745fdb23789fd7f5c11a0d095057f4c09e2305fcf2ca838d7f2c09e7f1ccda2325fc307e83dd7bdc8d6) (ReplayFast.packedGroup 6 0x1318b1a2c78afa13e85f65e58cbe34084c203483921ca970d07fcbae2e98c062c78c122be842210981260e482fe015856e07f81b606241272eb8ba609e81252c5cb162c68b1e2be98ee76584f267f57975df99a263784ce645577f5df98ce13c99255dfc4da13298e95ddcd025dbc0d2130576735a855d5d7d85a13698413cbda6a1439a1d368cda21439a1e37a9a15368cda269a49f73038c065d789f65bd8f2e5bb575f3038c065a8969a3c7969d5c6cc0e30196525938f1e595570f3b78d515aacc3e41290a620287c21d699995a9d88a13698a5557da26136995554ed54654e975d551c5121429a0d54ec50e144974554dcc0630484214a8c06e0f292a147ec7c23e4513f5ec84da5e546d302d8109150c22a02d81010e6c39a3c3400f003818e15086761b4a13217c50a355e8f2655b4c4766687c276985551b4c54219d800e16086e61b48c46637979e8174c471b9886a18d863a381990660aa05e4289b311b4c54219d85da18e86d130ec7464fe46d31b499ca37b99c11b4ce1e3819a7517acb922be87221c99b19150c6d216086e6150867a3b69882188860a18597e66248c3a622454315086d2003818e16086e617c856a18b863a18d91fa311886e63785ea44fa05d311d8ea602992681785df44f977d150d54231186d2003818e16086e63018c1219c85f215a856e1508eda108844a2c78afa04c839214e82b60bf84aa12b86e23218055150cc0a3049882626a05e403905a19b8226090854284985dd507cf265a84c475078c4554bce3a395541f1b4800e0638b1a2c7875e185862e17c516b21c88766684edb3018c121094c472eb8baa3038c1245a88651b4ceda311846610f800e0638bae2ea941e1f787221b086d221c98a53c8d89a21b98a51b4cbae2e98c062c78c122be8422109835a0e4822609b818a3c886d1507c56a31141133018b1e3048afa10884260448391504c03e32352a325c81a547ed7666724edb3118bae2ea8eda1c9916b15a87dd3b6c466301953a2be8c0e5518b1a3b64c471198c465504edb3c78ede54f4c471198c461fa8ed9049c26e049856e0624f233018f2e55b4edb3038c065048f2e5074c471198c0e301952e3cb95352a0cb1a3038b1e3048866190875d270ce0664146d33038b1e2be92b24da91fa049839118cc0ba63d45eb3038c12219862e1d089c264545df3018c1208984265c645cf381976d150cc06304822608b84265f941e73cf8f2a5bc400f173a13216086e6003865617a81e60198452402900e7899116416854217786025f498d618c97c5177c58200385ea07986e61738066114900a789900e416a132445854217786d127ec0ba12849f73038c063c88f3a5bc46d31b4887619b46d308d86d218f8e1e69d46d345a9829150c0ee195842e16085f617c86d227e8c46635854227d8d726358c0a3038c063798cea3b690e638b993626d988a0a28a8127dd8d603b8c0a2c58c062be970e27d81ca099826a24f98b25a996aa55749f74a889f55c3c22609389f73048c0a05b822202c8d723038c063798cea127993626d89f5311cc0a3038c06304994e02e84961278742311855a1ef886621a866e089824e5dd49fb1908c0e304864660a823627e866e1ef87c221a99f61d688651b4d98e635997e439864664341e717a800e19585ce84c86e61b485f617c8582079998e5db97ba160826260a8c3a65380863028c065c39a6a38b97778399a555c3c0d214a814a24a9a5608f92a1098cc0a3048261079cc0a30498d6079997e5d7970e09898195c3d8d630e864664f41e75dd972e079970e30e86465c941e73018e2e07989b609a89f55ddcc0a30486465f69776098c16e09857db3028c0626d82822a0577738b99766048c3a64d46d317a85ce16086e61b485de5f498d65f18ca2115900a78986335dd86325e5577733b849e030863e5dd46d317a800e19585ce84c86d2180576721b9a1d1b4c5821b997661b4900a789916a5db97bb09e98c15d9c5821b98c0a30186d24029e2645a976e69d8e163889a6a695892a2a1516b3028c0e3628632379863e33a8cf63b68e16608978e6514edb64f978e6064da337d8da25d946d310b845a11484563b6807a3288cae1b44da33028c0637d8dfe3688a8624a9a61368ce0a37d9a4d359cd6e1574263098a1251b4d16a69845eb381800f1b4860a1b985ce1b48da24029116160800e35985ea30e8626188982917ac5ea5ee4d67189998d17ac582059855e35aa11e17aa119003cda2402911678985823598d6e30f855e00398f65eec62218597f11b4c5ce84c85821b997a65ee85f665786d24029e2644597da6728646193991630e97fd5f6cd6e30f855e5ff800e19098f664557bb5e985ce16086e617799c232b84565e7d00a789863618b863a5ff9916672977f03098f54a9c0d201549c3126849633c80c2672863e5ff46d310b8b162c68b1e2be845a1148eda765807a67489c21b4984d368c42e160845a1148456019807a3288cb632b92a6)) (q (ReplayFast.packedGroup 6 0x5e989ce0f2897a51544b7003834a044882a07f847613184f617698d65f997d2220826e052892a38c84b513dc00e387886512dd9361369a050d2c34a668973613999150bec1be01541ff044800e13181fd049c11200384c604981ff13e979634081fe098c0d220a84c107fc1fe09898de13f9735098c50a13c971d07fd9a263a84f65d1412700384c604982620be81fe12d86c654e9a0e03484c23438dfe3cb44b76358e0668744a724a814907fc2fa09885ee176800e04984c6160850e14284da07f84b61af892207f82fa09885ee003975e44f800e0be834a160812609885ee14381fe13185da14284da12d86e604486be21a8f920f287c212985ea1c9955e7cf96aa2ad945a1df94a1248d8d619097e617346bf1b197c661a864219183ca01b981a3cb8d862618c3d12dd72e643977665f41ff00382fa136850a143826217681261c881fe1df8112207800e1318c0e30184b612987c258941ff1c8800e0be84da142850e09885da049811220784c607f962a12d87c212941ff1c8800e0be84da142850e09885da049800e044881e13184b612987c207f44a75cf99ea129991d12dd72e643997e129c6425f941ff003877a4e8830607f42fb09885ee176811221a85821b9995e5e9815e0be872231142fb09885ee5e985da65799a20038126044881e21a86e66138f920f287c266685ea1c999d20be81fe51842fb3b199a1098c00e049811221a85821b98c0e30182fa1c9872e09899a2670999a61384a6657a1220f284b61df945e3c7946912dd4621d1862e64544a735a87c27698559098c2fa1c98b1e2eb872e0b0812611e847610f826212984b617e888a00384c61af803606d84c23408d0e5518da11afc4c612f805635480d254e44b718b8261129c00e11e81260be872e0988afa2e48ace13184a60349f5213044a7003847a09884c65609539098c00e11e82fa1cb84b60d2975e1b184c612985d60989e2219444a75aa88662e98c0e3018b9244f89da26083ca52394923c794990d2c34a13684de5d1434b649850a5c942fb003812611e843e2ea8b1a2e48afa0d285ea6c49b1a392888a0c182fa12986be12d486768584da65146bf1318baa2e9862e19185fa36597f23238d0254e44b713186c61af992613784b65d146bf131850a136972612dc92235644a72be8b926c4888a2c68baa3929b1a2aa811221a85821b999a267499c26668ca638e8e5e45d86ce78990aa20287c2657857215b862e3239e8a6458cea02c8746129434b0448126207834a5c6800e044881e07f8e1e68541ff3028bf23038c06304877e59f96f653b96ee5b696e67e68eee3a783aa0cd8bce2cc8a9207f434b3028bf23038c0630496fa66899d23b1971a59f96f653b96ee5b696e67e68eee3a783aa0cd8bce2cc81ff3fd8ffa3ea8af22788ff1049c82a044c9f60448c1230381fe21981263c8800e16086e60d2979618b86423b641ff04481fe27d86be0d2c1263c8834a04996a6003434b2c68afa12e84b618b86421918ede11d843e2eb8baa2e9872e0d292326bd805636585ee06246bf044800e1b9979607f862e19086461d685f217d87363338e76270873202589ba2c584f232e808265a980a67687c23ba412754d916a04941ff3038c1221941271b9858200381123108c0e3048a8221981262c68b1e2be875e11084b61af83920bc81fd1afcb1e2c6875e12d84422eb83820d281ff48c81fd049c00e2c78afa112875a1af977e17a87261c8955e0e4975e7cf81265aad9fe136992d2a0c6e6160800e0448c423038b1e3048afa2198a82112875a1af979617a87261c899d20e4984e7cf99aa049cab648a81252a0cc1230388662c68b1e1d78a8218b8edb19197fe65796aa6724c433038c123b699a266e886613a85161d099165cd864218b86461d683825ff995e672999a310984d3b6cc0e304953a0e088661d086c6190862e191875a3cb8eda14399ea65f986a31098193b6d85a602996a6768c430a98c3e1f08c421aa46c71b199261389a0d1b1c4da143993d044cbae2ea8b1a2be856a1f786c61c981125ee41270498ed9044cbaa2eb856a1f786c61c8811284b87be00384c61b9979e17e981262498363e49785608c77a53e58133018b1e3048afa54d84260e4826e5f9579f1b18baa2eb856a1f787223018b1e3048afa5e79536109827a0e4579f2ea8bae15a87de1b1872611e800e1318b1a2be970e0038d025a9d6a662646c72ea8bae15a87de1b1844a84b87be00384c616086e62c68afa13e85f217d97965e78cbe6048d02130802200f8c8e3588d523b78e7626e95362c5988232e8082118900a445855a65784f65cb581309897e512fcc7212f80555fcc086034814213081b679a57e763597d219497db34084c1044cc0630481121088f215f4c0d20328651044cbaa2eb856a1f786c2112a12e00384c62c68c062c78c122be979e1c987220e38392109811209b812609e8c7217e84c219498d65eecee227d579f2ea8bae15a87de84b800e) (ReplayFast.packedGroup 6 0x3684c16c7ccd23339b1169fc0960c45a7743d90060f55a6b119856a17d5a6329c88aa2735a570328055693c32a0cd93950eec19a22691210b0c3ba0b0421708589cd68dc12a0bf8385689c9ae7f4597f65f83dd687cc6201544633288461685c6625035a0f0ea9fc1681d31a119931567fc8d62414abb2268aba67d48b382181d502bc8b245ea0862e080ad67dca167bd4b5b22a8b5a3d1811624c4c2b2968c2922dc8b648959eb1fe94714dec7761e387a64de59571dd87a64e54abb6558ab9676cfa64424abb2ce8bda2ae5807680999e08f9805674c91a15157ff17597fd672ca367a859c33679b9566ecb6665a59b36558ab9433c8d643359ab2c38f154fdcb564fd59a32d988de29889313d1c88e3d155d31e68782574599b3e68255663cb5682198e9661c8d67de597f78682555e1c6725694ae7300894a07e8a1e5e183d62b999773ea8ff565aca6230944ab12a9755299c73e3339455282ca66282595f04e893d655d0f2441594f02697f1651c71674448cf23384c1620cc566204ebb31c8c863ae973d3fccc8631f88923fc593f33e8d4d64dc52e616592f18b853d649c0aa7eb4b8f2bc8b8d647cc5a31a8d51645c0a2122590f24a8d59641c4661cf58ff83d87353c1cc5a3178f0563bc2b61b74db73198c8236d58eb2d593f67c78ba941ecc5e41e4b7f35f857d266c43e11185f1264c9922df8999637c46617c58d71be9d59633c54a14e8d0277158c3119a025629cd2683f589b2469f05624ccd6122588b35f8dad620cc6a36b4e433908f05239c8e6048893961cc0ca050584f6139cb961acc5a31e8e7d616ccde17886c5613dc320d79ad5610c75a1b85837336809e78d582b0ca95bd606cc5e31e8dad604c8e624f580b335848d5ffc17607657f3337848923ac8ea28357e70818a055f1cd9a76357b35ec85495eecd9611997b37e381455d1d7467544a8b2818a0e2378a895e9db1a2d69f115e7c43e1cc5797198866a4ab57532d98a625d4578725281fa0f59f6627a577f73f859674f577757c8e525a5575f6978dfe69c575711985395d1dd4a3b29d555cfc88e2a78b2d070c1b607080551b0c7c632f84b50b0c6c20b057376fc8ab66da42c30ce82c15cbcaf62c4838d5c9cb027f344af23984ad5c7c44a110875d5c6cb0e2a886de1d756fb23980e95aad80a6018b2d5a9ca922f68fa943fd0fe241494f0d1894d58ac73e1cc8e461b84213084895d47bd1ee47c80550e2c3420478389589c2062999f452c1ca6a30a8afe2c18a022f083f1557cbda81055477599b1d54ec32e80355372d49e9d53dcb3681251372cd9135174cd7e1744a97022a0e10dccb520dc42ab2a582a93d7ca963d74ba73368ba5528ccf61f1549b2faa0cd0dfc0ce0df41e305d81e1524c08e82f445b2da9ea510bc42e1164bab2d58ba9523c72e816546b0d1a10d517c412463515f252915d515c73e1cc8e4639f51ff47f8d9e492541322288927ae52272d58be66c451fb224888e29a8206280516b222888e31c8c622d98a7a24b893204e8d5144fc69222050e72fa8c2d42ac88a3218c622d88ace6c483063a04ff33c18bc53cbc52e1214f236eb9bc93c7c44e16fa0f13bac7d62f14eb73038a9e2238e373ad8e353b6c53276f4e3314c8865310cc423cf8c8e38c9231397cb5e2b34e4b2de8a9e2238eae38dc3462cb4e333c9883a49d4e1b0cf9ae5368d7560f645d31748db5365c4661a2854935dcb727fe4c472de9ea5310d26a3234c3f3cc92692fcd22622692292f3c4661cd4baf7fb8dae35d8f15262c8d62f88b4e22682d22af9ec243e90ea2624bab2f98acd2e9cac62324b1b34d9fb12c5c81e53d49bb0278cd226e4afb3c996812a0cd9632349f710c90e512bc4ae03a49e30348141270c44615f8c7e0154923026a0d9219ccca1b1c09a12146bf14e950117accca14d85cf023848513ec52a5dd44bf12f901913dc97e50b44bf3de810112dcc6a36d400f003867612d8c0e30181e512dcc0e301834b5079699049c57215b84be04941ff3c794b1049d412130411334384c1003cb1a2be81263b981fe10f81122c68afa049800e1318baa2e9882a0d28d0218b8646130803e12d85ee3659af63b744b712d834a00384c6044882a34084c2034864618b81fe049886a1b98b1a2be84f63b787261cb84fa14285cd13ed9da65a91fa61644f75ec850a5c144b70d2800e131811220a8d0213080d200f8642191862e07f847a10f81261608b1a2be973665799ca5ff816630f9046413917e25c84b617b97a608a805e06983ca613872e3b744b73af86e62ea8ba66708d966bd8c8e6748e363298e550d2c4b664599a2003834a044882a07f81263028b1a3018afa2208ede39d87261cb9f3e666874613e85ea13d82962a145eb66881fe0498b1a2be8ede1c9999a1d18112207818e84887c258b44fb12d991666881fe0498b1a2be8ede1c9999a1d1800e0d28e767cf872e044882a24a99b213d85ee38699c113dd9b266a984e2e98b92)))) (q (q (q (ReplayFast.packedGroup 6 0x1609b5e0e39b966e39a8a80c851e32a9b926df9b8a23f80ba0d7810e3dc90ba367889d6e0dcbe6e0859e6e5612371b859e71d611b16f85967275ad76b585a26b24f2f0238f2d31ecc7a3a3608334ba082043503740d8d2d843e10e84692fd847dcc623f9cc1846c1a24a5610f065819e5255ccb3b29c8d72fc5c61669c9d72ddcb672f8ece7325cb73b18ec272d5a3768d9df31608db96e1c5820775a3716083b2077838d0ecc3b216d85a272143b3727858e729438f6e19b961649b810bcc33e68d9df20e5838e29f811a0bc83b180bcb66298a02e7f660ff83f955d2b6c0aa2b654fb1dc94f9840ceae2de9eb62698edd644d99e66587466445a6737d8e166994abf0b48abd83fd0fa43a99f583dc41678160f32f78ac1839c30a6985d930b48b3e764596b2f98b5665a60e339d83e17a4cbea29689cd7a2cbde0b483cd777cb727a95a6362685515d3de8a6c65137103974d2f0c3865c9892a8444b5b1549eae3479135295ce762b448af0b79f150acc95a3f741c73998e6e37541bb295864e77740af0718bc22e88a722779a6202b82b25d481ba2d69e89071cbc22e88a7222b81c627343ff0ff8881719cb7224f5917337991553fcc9e71946ff1f08e3a1bfa03653f8e5527ac94a7a489e977cc13e77c60db0ce82f26b960cf81885f256960bf3cc969d44dd7262c082c603b913582cc1720755acf6e1822a6b360af79581ad38dcc0e38d603f0d080d5567cc56567458761a8585773d30e80f93055ddd7765a75bcb0ce9bc972bcb4e72b5d033ab8d15253cb6e103894d710c0f22cf9dce0545947710871e651471b1c69d01829c6fe762603314c90d17bdc5323555ee328e889a7bd5e832358a26771c1fa80c40df2de8ea60cf8c120fe9e822e58b9e2e88b2e7ed80de0fc5da70fe974d51ac06232688fe2ad88a27698d2d0bfc12a0bf846e7714c2b2fa8c29462cb7a0d18eae3019066104946a3d1974e8449ee24628b962458cc233e875e14a8d55826c31e0e45f3b7ce8c8d7b3cb6a7b3605b2c48af60e4517b2f9917a63a605332f8551813c1be0738055812c81e15f4a832a78aa22ec8bb62a045df32c85dd810ccc623247b744587b55d3cb6e30d45df2ad8efe5d38e610a3c28e07740e735a8561038cd0203984c20388b2d117c5de11760272838a7d741c0360098149718c5da17a46f774187161c686f67185d0780986fa1c79d05809dc3e1bf9c45808c0360098141568c7ea5685ba383c85c61679ba10b9c2a60b9601f38e86b17f0c7467f0600f133845d7fee0a6840893172bc77272b5fe7100a0717c2ca7a7c25e6f1039e8172ecb4e79b599b07e9d666664f471049e81256d0ea78583a272e420329a820102bc1362dd8bee22a89de29c80ae24c82f63d181ba25642e30a982e1076c04a00c81d97f4c2b20f047c762087c57f3de0e1228cca24e5fc37898f6627e8c4a1ac5fb315595921265faf62485fa11f5a1f10f9a1e1225fa70239f9f33284897e5caa62a6831d7e3da0a3b19a6d645c72e64549f732789f66edc89e42e90256e9dbb66e94ad32d88ad17decd8e15f5d8b7de9d061c09d897dec6ea1bd9d1162cd8ae62c8bc53a0ce8e3978e817dbc06e0f281a57acc15a06a5bb716985be16e9be96e9dbb616c85c66e95bb773f85ae6ed537b21a937a1d85e937ac9e915d4c2b20c34b272a68aa23a34b07352813e5d442030808b061008b9a2e88a022c983f146ad1aa3c349ef2528a1e07e8be206683a20f589ee3fd8ffe42b8fa27f95f673be8f157d4c05e3258982719c8fe2275c43719871a7105f470b4a0555e7d79e1ce5f230d18eae5c74d3f34f8d326cd5d6743a9e167595bf3197a01d2b7cffe6fc90f22b789f17c7cb1a3b9517339b8b5e45c44af04884ad2c1c4022c15f172cca04d557cb36557438b2dd8389049c4420495d932f79d91288ca228145f13289a0997c1ca267db5ef72cd9f21792cb3e792498b28689892bacaea3c35edf35289397b0c7263918e8d69dcafe7b749ef07e9a7627b48e334c88e224b5d573cf9695455ca2e07e8b422fd88d64499d5643a91557aec35623b5ea33378e8d7a7ceaa3b95e6b2c68549799c0a21235e3734c8ee5708ccce3a35b576d582427085e234aa80f65535e1f2a98aa21b65e1b3c996116cacf264f955d33c996f523ac95223a43e32d79b290f7d0ea78581fa0f883de2bb9f151dad5d24df876a4e357ff02697fd771cd5e1525dbf29985fd5e7e0221cc538b112979d297c11e77d4a070818a5e2548a051e9c7a64e248bb22e8acd769d0ba4525d6707e9f962bb89f1756cde2295c9522959fd9755cffe78590f2449a0ae27a5cbb25281fa7e75bf33ff9e1643c912682c5bcb2c483427994b032c09fa52b0c2d22b05baf00b804e0c3496f25b96a5542ccd278d4797542935a1e5937d542c79a1ea95094d3c0a20c74ba70298ba51e3c78e1e887a64d342c30bc82c102bcb760c080ad6dac47617c56fb137863112cc4b25be50cf348894a43340db) (ReplayFast.packedGroup 6 0x471c94a0ea8bfa0548ff63ff96a643c919648d4ae70ca8ae527cc3aa0f497a61ef92526ab81fa4929c86471832a28c95be3ff90f23e89dd227c5c872fa8b6a3018a9e014804a0f08ff26ffcea620c90e16abd24a2da8bea6ff9aae46f5bff2fa9e0610591c127cd22223580f627c8e060964aeb40191b23ff90f23738aea27c5aaf29d8c256a2ceee49d59b33ca9275661c03e012803201491ed460c88a00c80522d78bee4609b115e9c7ea479573f3938459452c88a00c80522ea914a4894ad72d78e762b552bf39d92bd42acbe642a52bf2d892bd572c5367e94c13846a1210d3ceae304834e5cf55c332195bb3228c6231f8c7231055b70e8a0967fc55ab6ff8ece70355a35688ec23b19d6274285aa6fd55a356895aa3b39d1216a9bfd56add1e16a9c0d568dd7e3b39d69530ccde7b054371728f2d4ddca5a30c50db08b9a89263d0da2634d0b10c8cf234246a30cb86a26ab52bf0c18ad546bc30683850df39d93f52bbc13e46b49eb07e866a27b8aee27a4b5b43789950e3c0f62d2832a2438ece66142b30ac8f1a56842b30ac95a220d9c950acd5ca53082b256d95a20ac8f2a56994360e88b5a0e38b6a2fa9dd25268c2683d95aa28492be4dd95ba561c8d63739dc54ddc32a4dd4bc303d81fa2439f4e3478ee63a58b877c48af22e195bd2d6d5a20e395b63ca8bea3d195a50acc38e0ac8bc256994362f892be83d84165618be67c6a07229a838e7c68a1256895c256a95ba2268b362d6919639399b1561d4360e3a0f61058be67c6a07229a937657095aa26295b92f0cf2a56842b350d82b20ca83a22f08ff67fc4bc306689663f89e867a282c60b3838e57095862f98e765e942b308995a27219c8a3ca95a64dd838e2988a121048bc20b1943656e83a20ac9e85722d5a20e39efe7c69c8a1049c973ca95a5722c41a21a9129721d5aa089896607794360669c8565fc1ea65f5c875688f2a5699376259838e104945e3bf9b8e22695c1720cb4e797598707e832a293998672e4eff3bf9f420e15c7f0ca9e4971bcbea3d15baf29a91356e4cb8258c55cf21c8ca5568d5a250d50ff2cd889a28588d643f55a37ff95ce569885256859db0b480f655799da8345b8b00b9bae63a5b7f7bf9226331891a355438f0e3a0393b6ceda1cd5b030229f690e3c38e20e95a5571cbd60e89fbe468552f81d90ed53fdb02779518701a94fd460cace452ce760c350e300f80520d5973d40dcea62dc8d3e3b94f730f591262b8cae23064f6329c89d53bfc0a62304ca70e88b3e7d149432f69ee10f8ddca05443b3105a07d0e3cf3e57142e726b98990a3c35a041400b1679c8e36683b271b82e623c83e27248caa0e38ca672885826e0809a21985b21c2848611f9c9a7218c563b28efe70987227228e3a39591764619e263d990c62509c7e0a3889e002806a8079aca1d0976d0a3cd9a0f89c921609b8216c9c8625989760a39c953bfc866726807e4604ca71608cde121809a6e0438f0f89c920b988f20ec9c6e366858213185b2721852e1479aca71f806a02e8ca60e3948e1c986e654b4ca70ec9c6e16c9c8614c9c9a1479c7e33b83e2724852e6b282e61319ca277a870a4388eca5834c9701f8efd0f8c3b271b858233883e26b285ea3cb8c950f8dc8e0ec9c6e02a8582338848e1b99e4613182e623c83e2728948e1c99c2672280620d785b20a99c861479c7e02e91490f8c3b271b858279183e271f851e1498c976df9c850f8cca60ec9c6e1609e4613182e623c80ba0f89c26018835e0438f7e43285b272185327268eca3d849fb0a99fc10f8cca60ec9c6e1609e4613180aa338848e0b988f21c89c8a16c874672185327268eca33b90367ba42e70ec9c6e36685823dc9aca6e29b9213185321479c9a71f9c8e3258cee7209c9233880aa232848e2aa86e60b99ca23b283e21c89c8a1d18e6227e8ad378991750f8c0aa1608ce212382e67288eca23295b22fb8ad270983e20d793c62409c9626b9b810b9c6e602a8ce22328aaa2e987267099c8a018835e0a982e67f08fb1720db8a0ec9c6e6e48532726851e71f8cee3dc9aca02e9c8e131858201a88fe72086e64389ca2523872654bdc26722835e0a9914b0439fc23db50e31b988fe3258eca51a8d2e709914a1c890e254b9c89720cd9a0ec9c6e3dc9b8a6e485327269aca23f9c8e0e39ca21c28eca15495f56e4c3b271b8d9a1609b9272688666e05b933dc9aca0ec9c6e1609e4672488fe723851655451837919c9232a809a616847e72886e62ad8efe43091827328e616e2c5b27215b7f3859c993dcc3b271b858217a9c9a3dc8e167214f730ec9c6e160808e366852e6e0827e3dc5ad7051984f00d81d13dcdd0607443b3366a1190e3c582832948e337963280284c601680aa023838e0ec9ad680c851e3dc9c9e70c9cc28479cc66139c8210d815e2218cee02e810e3db9e263d089fa0a987426b49ca93dcc5a27099c927269c8e71f88fe7d4835e02e908a3df810d0e3c4c6)) (q (ReplayFast.packedGroup 6 0x3de807a32e8cae32d8ca265b9982664997a26e9f3e5e6972a01c80ba230810a04088f20d78ba6611407b1178622133805a4068f7a01e996e02082e65e680c21d19962112845e695972a02e849605b8aa21d08aa61b884921138b122bd995a14e886e169854254085f626d81d602598460e4881e0d79359117c05a03087466588aa21d08aa61b887be40590a6117995a21b85a6202445f133805a01e996e02097f6117862666240c3016900a78984ce03045435ca996e2c28af665c893223e824e4a74497089826a04288fa65c40c3126849633c80c2662864e5fd42e701690163ef84ce20199920b9874221c8ec61ec42e762382e611388062a98aa215099621b6873e0228a9a6ef4807113805a0b9901616e854265890a62a88aa61ca90ca61187420f286e21ef887220150cb11384ce016807a0b990163ef85ba15099620638a9a1ca98460f290ca623887211387b21eb8ebe0d69dbe44a50cb2a88b9650885fe3338e811caca9a2a9808a1ca831d150c4922ee8bb62a68aa62c38b121a787461d787de1509846022901f0c48e130e0988d1afc08a7e545432a982c60f2962a50e44bf2a68aa60229bbd0b9c05a01e996e020901a3de897213384925ca80ba230810a623972a23e9972230818e020844e2a685ba0b9829e18893065fd889a7ac42e717c86bd01ed01a3de807a5e685422a682e612f972a7cf891e7d0997a26a8e0e66044bf01c84ce2a68aa602e88c212f8102611835a0c448c308a88c1150c4ce02480a65ca984602e835e12f8542230c2425fd862265642e701e979a01c84ce65c82e602480a65ca984602e824612f42e765c979a4068f7a0b98e2665e42e72a69f3e810972a23c80ba5e9407b40790ca4068f7a1338a9a02782e665c807a65e9f3e810972a23c806602e810e47b835a6e898450b9c09e2a682e626b997a60d88c233b999223c8eca34b407b2a689ba3849981016c05a1338a9a32e8cae328996e660997a26e979a817858236e95be26a998a3809971016e00e016806601e972a6119c2b6f7988d6ffd97a7cf996d695c0862a78aa605b9a556f7ca9a2a99bbf0e083116e8ca9a2a99a7d6c9d7220d7983d6abd84a0d7973112fc4d2019870e0d784be80349fb27e8f6d6a2da8a171859e6ef5a8b6fa859a74f5a6b16a85b663e5a2b2609a2966cccce2c9598f1e79511661c97e68c59477e38ece688582b3ca96f55eed68622696951c6e0a61c6559365187061c0870a711442f260842d3bacbea7fb463335b8632564855d1f6c7da3ba57a709181095d9c2b60c457375cd9bdd5c6d71a75e8e0e760571b37b8dfa75d45df01f85dd27dc06a27d4a232358a2110bc08210b454301785413aec58a3ae50ff2f690fd397cb4e3974abf2cf8abd45ecb5645e47972a9879544ec59244e56a71769e3156fcd726c54c972cfa0f112cccb232543530d484b147ed1fa0d34e331788e31248c5ee24851732fb9171504d4120d3525b1a297b9288cb3628847972c497191e3c78e1e544b304884b1495cbe6663525320a84f92b9cbd62b951f36e986020ac51ef0d7810d45acd6a0d8d0c60d8442f32e9ff610b513b0599765439dd0a3b09d1113bdd0a13b9cd122ecbee22e4ff329f90e62a14f736c88dee6c94c7b3168c793d1c4663554ebb35b87c21564eb719c9a690b6c31e015834244e41932f781920b683cd357c4663574af30cd8af23fe95d5397ca267df4acf6c4872e2b3434f0d3881e39792310d3c34e4874e5f0d38e5e4874ac32cf8bde3fd9dee5cf8ac1397c85266c439b3a7839a5754c3f0029ca52b7cb7224e4a2f2fb8e5d20bcbd60e88a2e07e8ade7598f710d3c34e49b91ee0d3925230f882e479888a3ad8baa4639efe0b191ca10184162848b5247c91c20ca89ee7df924a774923d3adc03201483123c68c8631891ca49d8e7e4958b5220f82d247c8eb610591c23fb8ff23b19c793addc3a3b19c2920bcc8631c8c621048b6e5178f4639f8bea20b8f1a479924a47c92763ad92160cd89ee4709cb645a8d4d2e4c19a7a2482f2e4883e20b8eb9490c32a710523774d85a673944ab1a3813a12a4e372dd8e3547bc34e47b92313aec33e3ae51ef3cd926d47acbaa5239225471c0f64718b7248851c7222888e03b80f67b79221469d1ca03d923d2bac1fa3bb8a322ba4ff30ea98293c7c2b23c79ba12f2cc7e3188db11c6dd8a1c6870a7624ae77ef9ff104dc13204d8d5527cc9f249a434f0d395c127ccbd6479434f5e992320d38f462fa924a0d388363018e4a4948bfa25289f220e9a8a47983a65a98ff66619f9a48549f351792550d3d14a49589f200c8052012803e47b92525e992322b991e62da883e6a2834e2528bfa0e996a646992764858dce3a78f0d2b9d7a648c87be4928bea781840672149f35e9925227c923247291c63018ae60f492352b9c04a01483d21ef83c20ea8a9e6a28ff22f28ae647051c745283d2105a07248d9a8a47291c647a52372da8c066ff51eb47a925a2629241) (ReplayFast.packedGroup 6 0x5ca988e136990a0348056050826e06240c35e6826261183ca043995a16b815a01698d210f996621b95a617e8466500850e136997a6428d0211580c1098d79a384805a634815a043995a16b996621b95a6119972a1429541056c05a6348a9a2a9934e2a98aa22ed8bba05687de1b6881a098979a043995a659886e61187060f29441098c10e656805a634a046660868e01698d2026810e656996621b8a9a2a9972a098831a611835e1c1937d098ca9a2a98b122bda099056caa22a986de0568262659979a658810e01698d22c38b121ba875e150972a02385227eb4263658805a6348b0e2c4809a1af99661d786ea1c385267e7415b2a88aa61b799620568aa22a986de65885c25e699661af972a01698d2026810e656850a1c49f9e09847131af805a634870e149990a1d195d91c3d72a01698d265e80b657e86ef2a68b0a2bd893a24f89ae64946bf043995a01698d281199821a3d5ca3859979192cab658145c32a88aa61b79962043805a634818e170972a0239fae148990a65987461ba86be61183ca50e45c32a88aa61b79962056854303b805a6348b122bd996611798460e483ca0d7931d117ca9a2a9934d098d97a03b805a6348b0a2bd9e0e65b893a23f950d056c6ea659410f01698d22a88aa6056972a04385e25e68262147868e119990a659845e1b7879665886ea1d188c24b0445f056972a01698d2098851e64280ba14c997a043846613185e25e6805e17999822ee8bb62a88a9a2a987de23086da1d09eea409903242e8f7a7d4810a65b88f2453426301698d204385e666085e25e6815a5ca8bb22e5826223092ae623829e65c89d625f9559098c05a6348262659815a5ca8b0e2bd84e6145990a65e8d02332970d098d966056972a01698d204385e25e6805e1608b122bd991661183921c183ca0d7931e6818726139996264282e21868fae5fd8f8e08a845d043c15a5ca805a6348bba2ed8b122bd810e5238cde6118262121985a83280225e687260f287de65983920d7931a4c5932213985161f9990a65e932620a97d9098c15a5ca805a634810e523984601884c61478532642996665e80ba33b826265b88fe47b8f6e78984a21d087466b49961098c0ba01698d252398460188a9a4539efa23c86e61c991ee27e9961043c15a01698d22a68b0a2c38af6664826210b84c61478532642996665e8ee23268eca0439926453893e26a89ae660979a17182b1043d97a33b972a02e805a6348b0a2bd996e24e806a23f8d2e45191527898f7a128810e1d9874657d84331c8996110bc05a63480a2664972a2c28b0e2bd9e46121996e6598cca65e8ee224e8eca1458541098d966056972a611806201698d22a68b122bd835e0e48262131851e14c990a65e80ba33b8c9a3b2946a65b914e23ca081098c15a5ca835e01698d22a69e4665b8ab64d784e610b415b188996601698d214b8bba2ed8b0e2bd815a645999210c8f2e52485ea315872265e8ee21f78eca55c967e0ac84ea1f9990a098969d10cc05a634852e05699166649966023843e2ee8bb22a78a9a2a98b9617885e606280561c280d2170990a660979a659805a6348bb22c38b122e5996e276898257f87221d799621d19641056d7f6659805a634808e14b843e2ee8bb22a78a9a2a98b0e2c49846192858217885e65e6818a660815a01b83ca01580b2034990a10c86ee5fc87261d799621d182a64fe91d23d384ea3e2997a06b9f3e260996d1bbca9a664941a52984ea2ad9bfd192d846659805a634852e2a68b0e2bd8f2e17a9e46337997a65b99923b88ab63b2956613a842d170d926453891e275452b33b978d117c15a7db444333d845502dca9a02d407b2ad898256b406723f89f5016d966016990a117995a21b85a613c806601e900e416844219b44572a88a9e32fa001110d95a02497f619280c33819989024c22608b823608f979a5ca997202180d214a84a501ec45e65684f2169807a11484560248cae6604067117995a169844e01985f60ac4067024806662340932a6808201c996e26e9799019c05a64280665ca80d2117995a13c807a169997a328845640689721108a9e2a68aa61708092030891e54289ba0159972259979a055824a06a45c3019972a117995a169997a113996e170861717c82b1170c05a64280d2117995a13c807a1698ca211590163ef808609e9bde61185c223c81460d68495170c45e65684f201e85a6328845640690c6016990a1108aa22a78dfe12c998a6648d0e801406765e845e65684f2169844e2a680ee152950201985f223f89ba65b40b723c88fe240996e6899971019c06601e84f2114901a3de805a6428dfe02d998a19297f502dc0b608d8109030c0922a688ca33480c1150c8fe55344973b3887a1ee445f016842f1859909030ce16660407b1b9870e1c486ee6119992658807a65e85020b9979a2a988161ca996e03097290b9c0967e540c366c998201e997a23f85c210b407b3308b25016c7021338a9a016901a))) (q (q (ReplayFast.packedGroup 6 0x1f09d25056c1aa089814e0528382032989608b97e1043c07605798766128d6e157904641390be25c889e06a88f2089822e05280ca5f7410310f80b611085ea160853632c8076000815e2ee8bb61c887de59b87c267c8d6e157904641390be25c889e06a88f2089814e030c38262740b717a853600080c202d89821608cb239380762c38af645a889e23c8ede35640b70638b962258bb227680022ee8bb62a68b0e2c4986e68487221f780b667b875e65087c21d19622587889a25e961a24a9a49030ca9a2ad83ca52940b7332843e10e405b3378ee63a2400301698d210f815a03080021c8810e17b846611e810210b80b665e843b34086462a0442f030805a63480020269c29043c05a634815a000872e66499663b1810e10b84960ac87f252b410f10b805a634815a000872e66480c22a6810e26e996e32c88861c8996238e843a1b9843e2a88a9e2c38af63af8ee22c68e5614984423589176642998a33c8c51043c10e656998216c82b110bc05a634815a00099661cb80c2043995a248842e66085b21a3449701698d205680021c899626598bb62ee87de2c38b1212585267bc990a144c74658b4497131810e656805a634815a000996621b872e66487226588e3a030809a1b98a9a2a9997a3268eca39586ce424957d024c746562400300080c2056810e656805a634849666085b2659886e5698466043995a01698d210f8a9e2a9954214384da142997a642972a0349a5607097f602492ed128c96664940b75ca810e656805a6348d1e14480b61bb9551125c0c201698d22488002056810e6568b0e2c4996621b84961c999621288522642875e1d19639128d846000810e656996621b8b122bd972a0e4835e4ef4497043995a659886e0308a9a26e996e01698d224885ee00098462c48af666484962ad8cb24ed86b20e44003611805a63480c20568a9a2c48af665980021c9999212584a265b8ab632c85c217b89221ac83924f646b313180c205686e601698d210f9a5617a85225fd997a6428eca14a8ad239845c3611805a634815a00087266648496128996e2ad810e6568a9a66085b24f682b25cb840a11993061999569128c05a63480c2043995a2a6992626e89ae6608e2265c44976649966030810e656805a634843e2a68b0e2bd835e5ca988e695827a5fd849665b914e7cf891e65e8ee265c8eca08f930d125d88e030835e5ca827a0d6999201698d2026815a043995a2a68ab6125998216c82b2119814255a80d21369909125c10e656805a634843e030835e5ca9a565fd988e09e8a9a2ad930608f99720d6815a1b985ee26d85ea7d2997a23c8eca177400361199621708002131996621a80c205686e601698d210f835e5ca9a5614885365fd990a65e874614a902e3ef8ece1ec400317084c61af984665882a6659886a05686e6125990a1d187ae41f90827898f663ed86b20b88c4a00084a1125c5c213186be6589846659815a1b9810e656805a6348522149972a65e80620b88f5a42384951afc5c201698d205684666118bb62ee87de65899660308b122bd82b21fc86be1d1990a14885265ca839265e86ee0d780b64e746bf01698d20568466131996621a86e6043995a4448f6641f87b277e8ece0d7997a17a9729170d846659815a043995a2a88a9a2c38b122bd979e3b98102494972a0e4850a84d41036589966043995a2c38b12642875e136a129030c102030810e65699661af85c2136925264245c30408a9a1af9f3e65b996617080c25e6815a01698d22c38b121c498460f2940e2ad99921c9870e658471301698d2040808e70a470f494990a1d78c391afc05a63481020238a9a2a9901e043995a659997a14385c25e68b0e2bd98460f28ee63b394151a3c10e656805a63485ea540850e65e45c3040810e656979a16b815a01698d22c38af6119852214d996665e85c261183ca1a387266648ee23b294311a3d90a6598b0e2c499621d7874650945c365e990a659805a6348b0e2c48af61cb87226648ee2658875e3b287465654103043995a5e685ae056805a6348102098c4660ac41035e6972a017810e6568242030886a16b815a01698d22a68aa62c38af609885fa11d9966142868e1cb87226649962040997a3b88eca62392aa1028311040c10e656850a01698d211e86e610f85c23af844266281026428d02043995a14285c23af8e3a35588f21af8f6e41f810a1ec80b21d097d91afcf66274810a3de905e19b468f5ca810e6569966142979a16b815a01698d22c48af661183920f284330d79a05040c10e656810278996f9040c0ba043995a14286e601698d23db907e04087b20d7874610c9845170c10e65694a2560998a6429e4e5be45435be84de7934263043995a540850a65940c3043995a5e685ae056805a63480c211d95a621b9965030ca9a2a980c20c48261115c4da1d1951d09bc26e61c4263030810e656979a16b815a01698d210f8bba2ec8a9e2a998460f2996621b95a64c984660d79402) (ReplayFast.packedGroup 6 0x4854e195818e02485fa1108e2a682407301c806e60e415b02d844a004815a618822e1108e2e619422f063858e1538656155415b163854e195818e0568555069c97a661415b02d844a004858e1538b0e2bd84420569a460f284c21c99a023b89a5a1438eca50c8466505415b02d80120f2815e01b824a16381a625c905e06382b2112844235c854e1958aa22a785f211e8c8e3438e2e682993a21b84da19b40b700484a2163854e195818e61483ca02d99e205682b217c843e1108e2e679415b678818e2ec8b9667b85fa27584f502dc4a261480120f2806e163815e1538656063815a7db8f8a15590be153822e02d896626a99de09b99e6461973a0a5989d09bd38a11040b7153865602d99e6110843e17c8db502dd02a78e86e602d846263840b735c8aa22a7843e3358c8e343991a138852a02d422f35c86562a88a9e4a191b617c846611e844232392826798d0e1389919056c22e02dc64e6004013128801238199f1004c55e02d858e057854e19586e62a68726024846611d80126159a1a6489a2201b83ca3599046413902a25c96fa7db81ae5d0824a259826e64999f9004c0b6157809211986e62a88aa621b801261d994a0f284da3e485c2500401302d855e1c9858e057854e2a68d66413897237f815a60f995264e806e0f2801210b81ad056c58e157886e0578d6637f904640a809211d84661c9854e1b98aa22a98cf213696fa1269e9663d8742089824a02c86e21ef8f9261e986605684a661845c31ef882a1b8455f163854e130c656063861502dc4a202d886e61599d621b9a1a0f2806e21b858e057854e19586e62a68d66411904e78e89727db8d8606b824a090865e259a05e1308726649974268899fa148808e09b44c319097e902dc4a21308d0215780b661d455f17087be187855e37f99e5187caa22a9861d170c6e63e444c312886e613085c21ef8f91187d84267c45c30f2806e163815e15799f2359904e25c8d861909801157caa22a99841130c4a2163815e2a88aa661498763599116415984220784a261486ba153858e195818e569a0ce11984c2615864203497de5c4850a6cc44a31538bba2ed869e1f087de128855e3819875157c7c22ee818e2ed854e1a787de12898564e2873a163815e195855e33a8cf6343986660f850e1d19fb1157c49e155c5fa0ac44a3163854e195818e1b983ca50a85f211993fe163815e1558f92413865e4a8449f2a88a9e80144973ee82e110bc4a264a42ef37d9a110a3cbb666a410f11e82b1040c4760ac40b737f986501ecd021878a81004c0b6225818e33280022ec8a9a2e586561638012276810201e9762260810e12195ae0288ab65c4410f06385f901ec18e000858e19585fa0638b962258bb22768a9a1219502028850a615807a68441030008466024c58e0ac4013000858e02d8cb2221815e10f8a9a2c48af611080121318526119810202482c62ad83924db835e6c9976a5c58cf2359912a411877240a8499024c5261318002163815e0248d6e359905204397125c887223428e3a5ce410f163815e090842d024c46614980022ee8bb62c38b1261d994a7bc87221f799f21f08091040d7426868632648401310f8442000858e02d8cb201d888605786e633284362a68aa6040810e5d098566868242028872235b8d6667590461f08e3a41a8f764ae86b633a801235588f20a38311043c0b6000858e10f8442040815e043815a09082ee1c8987610bc86e7a542ef02d843e1108002040858e043815a090815e2ee8bb61f7886e332843e2a88a9e2c38b127a599f21f0958e3588c8e340875e6528746546415b000858e05786e65da971235b8d661c8886e56390465ce822e41a87c238e970a79486425c8410f10f84421638cb205786e6332850a136976a5c49722359872234090465ce8d5245f8e3a3af8e55040ce4e2ad8af62c482c60e4858e0578a9a1ce83ca503932e0409742686824235989867db41032a6850a136877a5c8875a51640b7000815e1b9843e02385ea14d858202d85e61108102043815a25e826f2ad8076000815e0f2826e42284b223c842e7db8f8a3e08fba44582ee359835a694904262f442f08997d2052426f0578f963f1905236182ee35998be609835a09b415b01d815e229908a3e583ca06b410f39380760f2810e82b88a5043cb0e2bd897a04399ad040c43e02d844217a85e6160853632c8886000815e10d8102259897a05699c661299ae35b872224a999637687c238e8cea4508561056ce4e05685ea1608536023843e10b8722618892a6208dd910bc002057818e2ee8bb22a78aa610b80d2015843b190818910bcd66411902a4148d6e10d842e3128e3a675991a678886e136892a563849e08980b2052442f4ae8d0a33a993224a8dd9056c43e11085362c38af6694810f3b7990d040c43e02d844217a85e616085360238cb201d8896000815e06386e62ec8b96043872204089ce24a8dda340815a3e28f8241a91163599a1a67c994a)) (q (ReplayFast.packedGroup 4 0x1c84ca114900e4169b32381863660944cb05680b63819901129c15a00480021609a6a1298cbe3f044a705680b616a990237f98f1118c462697443361b9a7a2ad9a31056c43205680b6129975d118da7a3b29a1110cc462056c18e12984a20bb80b616b84ca05681a60f284f668c843214d84f110cd762816843268444f72608df668e44cb02d82ee12985ae0638b962ec84a227684c913cca9a50389822269a4a24a9405132c4ca0f2987637d986d132d40a119942d129c01210bd6a600042ef004800212982ee130842e13284da63942ef10b84da02d82ee68644a710b84da16d9a12160842e13784ca13684c6639a0de5d0442f16b842e129994202d8df665244a7129801200084c317682b1129c42e63284f264844a32ec8a9a2e59926453891a275449b1118aa22a78d7e3358c8d118c0b6699442f004862e000426f138852908bc4da1439939056d86e260985d02dc01218e8001024caa22a7a011004c0b61128012163854e195818e02485561108e2a6194093157818e08b815a02d844a004854e1958aa22a78a9a1c98092119847a17e8d721108c8e34383ca09b9a6e64e84da5038ab668b89aa649426f2bd8b0e3b8850e5058eca651422f02d844a) (ReplayFast.packedGroup 0 0x7369c8e0a692401321d86e6004800202d82ee129815a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,22859012653),(3,58550957),(4,14524141822477),(5,14315832778760),(7,256661320673644413977103364),(22,2273371579291108731045),(25,7225763712521),(28,8390126728173617),(30,2180921192110883425954),(36,8636626584839842),(43,3844293517493483153),(48,7436155152044594),(53,4439367835568378503),(54,15829951401615),(55,8989156283858585),(56,2273154701721228365991),(57,10492441101620746),(64,24336730668),(67,30783392300),(68,16448426692230),(73,1144918902398055750640772),(77,8213794818171529),(83,13766483845257),(84,38401752601),(100,9998206727889413),(105,8318037950503437),(110,54368969),(112,3500891359399975558),(113,4602449396973798562),(118,14044990873741),(119,27425579149),(120,27425327757),(121,66699329),(127,34123072028),(128,30253334161),(130,6836922119429764),(132,31998184587),(133,2032968233056112547972),(139,8177296429310505),(152,24337795628),(155,20217631886863),(163,66968787),(170,14816060118673427),(172,88108),(176,25146241683),(182,469914741051359855680754820),(184,4973807084423358980),(185,28367202957),(186,32140282028),(188,267901344633604298373859193488),(190,1894292158914627964036),(191,4475042379126354565),(197,28501422229),(200,9855477985060881),(210,34150121536),(211,105667),(212,13837221043335),(216,11442425605167148),(217,19248976242696),(219,9859946764315668),(220,19257708261896),(221,11839114384521),(223,12528190827145),(225,21515020424),(226,13834129844359),(227,2182562408059122193),(230,4476813809827357),(236,15491464528529),(238,813190677333598021649),(239,6838640511356036),(245,19657937923086),(246,38394410006),(247,28391902035473),(248,37730663961),(252,11016497343630),(255,25950240401),(267,31864998442),(268,4403831274281687125),(270,7118947927791755),(272,16455825729186),(277,1774171966985063916071),(278,34290919649),(279,28367211157),(280,8601235780072044),(287,12392635386500),(288,15692245061797),(289,15691170269828),(290,15692244011652),(291,15692245060228),(293,7153549304070679044),(294,16317441463973),(295,8636626986706594),(296,8319551822711436),(298,7084658792944273),(299,13835337014407),(300,22280832846357),(301,16317580155052),(303,28362222217),(304,31854512684),(315,4185192337487710217),(318,31320526473),(324,6556807952885287),(336,2001853407536357385),(340,65399016),(341,16241463466028),(342,20492646373419),(344,10492234943190538),(345,20492646372874),(351,16105367230090),(353,17075375810732),(371,15691170269833),(372,16317171196587),(375,4230174511228949),(378,31317904009),(389,12117487982636),(396,2001149307240846345),(402,7471472110233621),(424,10915272179083801),(426,10770410850248210),(427,10774259678341171),(429,10774259677816338),(432,8742042120313000),(433,15691170269837),(436,4758337232224129540),(437,31871060013),(438,16654588274322),(439,16655125145234),(440,16655125669522),(443,8177301155289736),(445,16791486146613),(447,2165851271476565519),(454,32795871285),(468,10915271776422937),(472,4474338760936452153),(474,3465180459479367737),(483,6767791535354425),(485,14524822153382),(489,1718831175732067594806),(493,26746521409579),(497,17074301016232),(498,16245767637132),(500,11842739051140),(502,7826077127374507),(515,162603),(523,3876957330356753),(537,16034767653517),(551,11406618723912196),(552,11406619797654020),(553,22280833894933),(555,11970671010933277),(556,3970782161124006538),(557,16798347274957),(558,14872049166469),(559,16864779538629),(561,31326309001),(562,15696547383940),(563,2051487103507484191878),(568,8776811894903492),(569,8177644760814215),(570,16383072345223),(571,1163827537165161588665478),(579,491939214894153164399112),(581,4439755275993715350),(584,31853726349),(585,11970669802986004),(589,8775229330510472),(592,2093335253306581512),(595,15486488490641),(598,7442766773364734481),(599,16383070510219),(600,1182753896725525078029450),(603,3848347209169083053069),(610,2996110820129305),(611,7659361836674353164),(612,11688643994617868),(614,23667754636),(617,16867604926632),(622,31865277069),(624,3356741605425482884),(631,28642218644),(632,5922471102452356),(633,11759150581194310),(634,1443936746285578769),(635,2784860963089425),(636,58820189),(639,16383207118022),(640,14321487285390),(641,31998188177),(642,16383071298190),(643,16383071587470),(648,5851778945556),(651,17139791923348),(661,17140733536921),(663,13833189533831),(665,8742039295707284),(672,4295746193206367394),(674,4295322396969738382),(677,5922058382938758),(686,2183831177381321289),(687,11969020128410137),(688,5179121528474974745),(690,32805067465),(691,7755433906367141),(693,17139789556372),(694,16797136145029),(695,8776878598490248),(696,24202299088919),(697,3418942152129046),(698,10106652781723153),(699,8774743989760662),(700,1090054355677905436189),(702,34140111418),(704,33193800328),(705,8776398368232089),(709,31860283021),(710,4494115958587740834),(713,32943220404),(726,7425738431041672204),(735,16311525660298),(736,15147331832453),(737,1018473647945519507741355025),(739,295536007888346133676176406),(740,5119085143619285521),(745,32935873173),(746,30254925972),(747,17556546373836),(752,158090122471261836142235707780113),(754,62228140),(755,16791892482729),(764,3826243522003241536),(765,24202299085329),(772,16240656597037),(774,24202299093072),(777,30256771280),(778,15490927663776),(779,30256771232),(780,30256767136),(781,30255718560),(783,8315629299851309),(784,8530729333014690),(785,34290919577),(798,32945055924),(805,23380213643801),(809,5848679856665),(830,8213862748890262),(834,7335878853892539431),(836,33484826837),(837,33484810933),(847,4602520039787431074),(849,4367733621030212258),(854,33347178664),(855,4475783381916144276),(857,20493313791498),(861,33484804777),(862,8354875116201114),(864,8425243860378778),(868,27295045803),(869,8176061522465416),(872,3418735993697302),(878,62232748),(880,8847524773337740),(885,8988677133927586),(886,16317849112744),(902,17132666303124),(908,31319214733),(909,8986473002528409),(912,17488500085946),(914,17140997254809),(918,16317171194027),(919,2784586084132881),(928,4422057950488651924),(929,33350330548),(932,16383207119558),(940,34291176167),(941,16242942761641),(942,20493315629611),(950,2254708166344273385634),(954,16455824425693),(959,7473132551356569),(960,8847113526539938),(961,34157218490),(963,26267917806702),(965,34291182830),(967,16240926607500),(968,7330053753970733),(971,15691842407049),(976,7009925527627107332),(977,4205462953221511845),(978,34290903733),(979,7154040715702963204),(980,12814615305017387),(981,221977),(983,14675322630318099),(984,4259152724754768524),(985,199475),(986,4511425704497862283),(988,16386946527240),(989,203529),(993,12389946041485),(999,168721),(1000,217873),(1001,221969),(1002,7516303143849202714),(1003,204565),(1006,203541),(1012,9892103855810577),(1014,6768205466986536),(1016,213789),(1019,4087232486191633),(1020,7614214443188368),(1024,8322989976095),(1025,221983),(1028,603204246493442935081223322),(1032,4902736579635454472),(1034,203559),(1037,8989296944317602),(1038,215849),(1039,17135753573012),(1048,174879),(1049,33484292791),(1050,203571),(1051,204595),(1052,159513),(1053,215863),(1054,32677140652),(1057,203577),(1058,208709),(1061,213819),(1063,2092913038010362900),(1064,34150109224),(1065,204605),(1066,17072685155993),(1067,213837),(1068,215881),(1071,203589),(1073,207685),(1075,572404129033603184366148),(1076,16035842445477),(1078,2887238926039522824),(1079,17141404625556),(1080,4439367833563511960),(1081,8600951751733284),(1082,211791),(1084,217935),(1087,4088545417140809),(1088,174877),(1091,7444104811786046486),(1092,10770410850248213),(1093,199467),(1094,6767926818665001),(1095,3419217037377049),(1096,1588262417285523468),(1101,30253593233),(1102,20493046666767),(1103,25949454481),(1106,17141404632728),(1107,28506688165),(1109,1750639056296619025),(1111,1016519721563463126084),(1114,11442424793552939),(1115,6838365632402564),(1116,33480354509),(1118,7931148401453193),(1120,17139791922840),(1122,8776396485258905),(1123,59091616),(1124,16040145817797),(1125,22969371630153),(1126,30255718605),(1127,2310120247737570400922),(1128,38400704026),(1129,13770107658761),(1130,23038102400110),(1131,17139791915673),(1137,2300139211907817284105),(1146,15490522110117),(1148,31721605260),(1150,59082385),(1151,27431622765),(1161,32808217284),(1165,3753199043803634218),(1168,1533303605060973073),(1173,7931148401453197),(1174,1097437181592323515031684),(1193,3500680253165605508),(1197,17144231334569),(1199,17139789556377),(1230,17475179919384),(1235,14592731589266),(1236,6415121025106489),(1244,11841933744778),(1245,15491464534688),(1246,8738255421866553),(1250,47531668),(1252,10915478337514006),(1277,32808217236),(1284,31734471363),(1287,34141684288),(1293,15691842144905),(1301,8741420820416660),(1303,30254924441),(1315,32928516757),(1316,12393307523721),(1318,30255718093),(1327,37729615389),(1328,32939009701),(1341,3665026206672904),(1342,2995145783654937),(1343,10033394724647446),(1345,17131724417160),(1355,3092013497195602152516),(1357,9859944751049745),(1358,9857678894709273),(1361,16248989638712),(1367,23376050819604),(1377,1172812185147399482385),(1380,32792193077),(1382,7047339142091398),(1383,62246572),(1384,4403688127314588205),(1386,8600948530538508),(1388,27432946341),(1389,2711330852710417),(1390,63553731),(1391,32140284588),(1392,114883),(1393,3418942158421533),(1394,31320001161),(1395,5849887816217),(1396,34156376161),(1397,38400704029),(1417,27836125841),(1418,6556824489765010),(1420,16860476164740),(1449,62215845),(1450,4439155484330061838),(1478,16386971754544),(1479,33065617046),(1481,33193800340),(1485,2254039801739206746124),(1487,34290909813),(1489,4403832713893959722),(1491,1154290462286006700283014),(1492,12390349482628),(1493,6380489240038536),(1494,38394411545),(1497,14592593963652),(1499,15829951401609),(1501,8740318624148032),(1503,4257602202076471341),(1505,13217940406316),(1509,22586360369),(1516,2143431396337335214212),(1518,7472856568203840),(1521,4273499685822697996),(1524,16378902418055),(1526,16036109831814),(1529,16383207117969),(1531,2236333553466789681826),(1532,16860475116164),(1535,14041767813261),(1537,7438219821477905),(1538,16310720350852),(1540,8177645701632135),(1542,63822540),(1544,2994456709839385),(1546,34156376129),(1555,11839114382980),(1558,16860072462989),(1562,33350342356),(1568,62246604),(1570,31869474987),(1572,16310719302276),(1574,16039743163012),(1577,7049266503930420),(1580,4511354510035203152),(1584,8316799010820748),(1587,4476204769075349640),(1589,6274920389828629),(1591,6380489240302220),(1594,7931148401453188),(1595,16655125145237),(1597,20218434833926),(1599,8601641915345572),(1601,16791891169940),(1604,7436158243466800),(1605,32927468181),(1607,33347719848),(1609,28507736741),(1611,15966585836196),(1613,16860071664265),(1615,2291601657314299973782),(1619,16860475116173),(1621,12527377613369),(1623,4186954599251923601),(1626,30254931657),(1629,5174431337616544794),(1631,2578877039325487628),(1635,2290644776101278410777),(1638,1984404021099373068),(1640,15489718126728),(1646,30256766665),(1648,8314525739932172),(1650,5912387944550011462),(1652,3772094908675214472),(1654,785430489233037210129),(1658,24981566517),(1661,22967089928777),(1663,5912387943879447108),(1667,19664389029393),(1669,7470643046277660),(1671,3248514064563375236),(1674,3808369918563359245),(1677,7189729393057837),(1683,24467488279),(1685,14521590422153),(1688,8777704307526276),(1693,65392839),(1695,14588969297037),(1698,8315629294608429),(1701,1749476389053805076),(1705,3176173414194881038),(1707,3807240723739467801),(1715,3176173276195987983),(1717,3608941878620525188),(1721,17132664728724),(1722,8174203805159465),(1725,4494221511301360290),(1726,31863166629),(1728,7049264363806857),(1732,16797136956100),(1733,31871062700),(1734,16797136956052),(1735,16317309628629),(1738,34131198488),(1739,2180902046927863978504),(1741,8989294401258658),(1742,5066204208534424598),(1743,8777913827689634),(1746,7469548514339352),(1749,1921636923615767436297),(1754,6380489240287365),(1759,8601029356923560),(1760,16240655538221),(1761,27418237485),(1762,4060747981552436888),(1764,4421283068725254309),(1769,16241461893165),(1771,30253331089),(1773,10386271933336068),(1778,1182643179314186465122948),(1788,4902736169602916878),(1800,16868814727348),(1815,12254117392437),(1816,16317833628297),(1817,8776879538801800),(1819,30252827289),(1820,16791486152757),(1823,1533938094002944537),(1824,9856644067895313),(1835,9856649445257748),(1838,9856648229432337),(1845,17139786148505),(1856,33476144821),(1873,4401717386933198893),(1877,28504539732),(1878,34279889609),(1879,17144229513944),(1891,2093475991198667276),(1892,2092666194026312209),(1893,2272847611142675662896),(1896,16799558127732),(1897,30253596313),(1898,17143959761095),(1899,14038809516682),(1900,191337),(1901,8811378329066123),(1902,215833),(1904,9575449339634190),(1906,147225),(1907,8740317004098064),(1908,59087561),(1909,15489718391438),(1910,16385488818830),(1911,34290919625),(1912,30253355662),(1913,9857472864203286),(1915,213845),(1916,62232621),(1917,13833189533832),(1919,2347050046295766572186),(1920,12186336434820),(1921,33479309472),(1922,5640831240906476548),(1923,26488164517),(1924,5174290599591316502),(1925,211743),(1926,34138538548),(1927,28367743155),(1928,2291005065728112996873),(1930,16455287541928),(1931,14820737078289430),(1933,17144227934409),(1935,30252806801),(1936,4277449768890374298),(1937,26486067365),(1938,1533938094002418198),(1941,166669),(1942,38394410009),(1944,33484288183),(1945,15692245060245),(1946,1178105532474597271749768),(1947,30256738961),(1948,10919471986273814),(1949,7444104398663094806),(1950,30256742041),(1951,13834129845393),(1952,1984368422127414289),(1953,9997656972077073),(1954,9998206727893516),(1955,65398935),(1956,7930736219359372),(1958,11979542804607061),(1959,33481150168),(1960,16868808157349),(1961,34290919640),(1962,4494256488447059094),(1963,33484826777),(1965,33481125529),(1966,156206287822143549185753293595782),(1967,16248049867460),(1969,14868009003144),(1970,16042560671909),(1971,34290913505),(1972,4402949244878872597),(1973,15695473642133),(1974,8318658069502604),(1977,24202299088921),(1979,24202295917081),(1981,8213794830508709),(1982,26488166565),(1983,59091664),(1984,11759150178277902),(1985,6026877271229082641),(1986,30256763537),(1987,8599032458209940),(1989,23380216818196),(1990,33479303328),(1991,2301059709937616769698),(1992,33468270233),(1993,4493514299661892121),(1994,174925),(1995,19657938711054),(1996,33479309520),(1997,14041896262276),(1998,310071218169265385156247110810),(1999,31328406153),(2003,7568867561991580686),(2005,12389946037892),(2006,7047339814490758),(2007,11839786261130),(2008,4276777819628180612),(2009,34290130107),(2012,8847524772546700),(2013,30256763552),(2014,17273598334602),(2016,9859950664497689),(2017,33479301792),(2018,10104240880494604),(2020,16455824414892),(2021,28367202948),(2022,38401764895),(2023,16035841395332),(2024,14864923570824),(2026,13835337804948),(2029,34291184366),(2030,11635106588817),(2033,16864778488452),(2034,16864778488461),(2035,1995876232958808756356),(2036,12803069782666),(2037,17133872687239),(2038,16383207118025),(2039,11839114910340),(2040,17075374756020),(2041,30251761297),(2042,1206513730503194565161998),(2044,38394411542),(2046,1996002546301737705101),(2050,15692245060237),(2053,33484294825),(2054,47270111824),(2056,11565311006345),(2057,2198934745580054323342),(2058,8742591207139507),(2059,32002907849),(2060,16035843758245),(2061,20486200251919),(2063,4439367835569164935),(2065,31856872077),(2066,16106306754186),(2067,3699789372880132742),(2068,33484298981),(2069,3100077202092564),(2070,28360124552),(2072,12117487982637),(2073,14038137640073),(2074,9859949053882897),(2075,30252810385),(2076,30251761809),(2078,34129113616),(2081,15147331820165),(2082,17074032593096),(2083,3753196970533992977),(2084,8600477307580562),(2087,14041762306692),(2088,14038138165892),(2090,6836920371447819),(2091,5857356555278881796),(2092,14039614823044),(2093,14592727393421),(2094,14592727389828),(2095,33336377920),(2096,3500750622851404937),(2097,12392635386509),(2098,16860476166309),(2100,4902736442195976712),(2101,3418736001052191),(2102,17135485137555),(2105,2301022659074210491029),(2106,28494080647),(2107,28494080651),(2110,8174891812573229),(2111,3876132708717076),(2112,8776741021372569),(2113,16860746704530),(2114,34291142295),(2115,27418188301),(2116,33484820633),(2117,978832084474884268047)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27653,get4 s27653 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27653 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc980fa2cd890e25096465269641146d5d63fe851a1fa921d146d03a2e79e063bd8bb63a98b7a3b98d1e1168e6a16a8c0e6cd8b1a40d8cfa0ce837a1fa887258a953259a844e03e8519245c3a23718de21a09212493833628c89ea7a0924677492391a0cde20d38dd504dc85204d8c350bbc2ee7ed41373a98b7a3b985aa116840e79ba0722e78eb204d8d560e183961cba10a1a08539037cb7a3a98c0e0cf80de7699e7a2e58b2e2459a75450db367ed512b19c82b1427c86a1fe87890fccba20fc49073cf885245444031008906427886221a841a7818b9e7ed86261938de244a9c1a4d2927e07e93d544ac66a49f509f218909d30dc7ea4b849074508f3e45d95ce53a44032f7912a45f88562da84020809fe644f8c367818a122e79fb637191864f593ca4f499f62358b3622690ee45790b23838905461de062e79fb637182d21fa967259aa0fe59b517f44a91773cf8856454c7ea59e514711b9e69450cf3e4f7513f29d919944ad09e21487ea4e9509f44a909e44cc7ea534509f44a8f3e53a884a0b48bde532832e1dc973e427512b0e894fa44a884a1298ac2796512b3cf975a1fa8ac259e475b378875a2ef9fb5432c0f62898259423c0f628ea0d141cc7ea59d505f1ff82b1163c58e7dd50572d69055286ca1a7c050575a58f365b94b5b2d694a51bece9e56d8ffa1be870678b4b5b2078b59409c466630901b82785f52f0c40a44f4b5b2f096c240690564c18f260668b5a5b88412409905b19d8881415d6764068eee2d6840a2f096c2415a0724169f1a4628a6a5b496ae5928dce4658e9e46a505b3c290c9415cf265b8501b20e96e92d6d01a529495b0668be2252895a2d6504f2988c35406c81e20d901a4f69676539832a2f096c241393060668a4227b96d220e96ea41581523ff8fa220a964a0e68dc6381a02e09780f65ab504f10587f244f82b1409cdba07799c20ac4baf3a99d5e2eb43231e48321406d01a40996e1406d4a659d93da5b8904e20f9019413d6e24138bc25b0905e785912628f9eed2f0d05a2f09c6e5b84bc34f690722f09f8642394e620f90c9423cbc241ca06e4c18bea30c8a5a7e19dd242396ad2f0cbc241c9dd25ab50831548ea23a34bc32f0908241c898620990cb5b98f1a5ba4bc341c840653990722fa90ca7cc8a122da84164c196d22f093d9432d07210194e64f690721059306423d08e5b450bb2ba9a0d2f0c32a2d38c022358bc1424c1fa2358a267fa508f0e396e5420d07210593061019dd220e96764f694e65ab96ea0ea832a2938f1a56196e626196d141cd05a5b850630b39c81417d64a7e694e5416dd5620e9019415ceee5ba504f20c9019410c46e04a853940cccca3378ee140bca0e0d341cf0739b69409c826406501f369857217e501b3c996e9405c9ae180438f289838d403d4be0dc500b4e490720db495f25795713f4cfd216f85c66ec4fd370285ba7464fc71359af13f0c60217c9b1e6224acf56c8acd3efd21a47887ea48b4fb72ea8f9326b9efd1e2c5c257c47130269f9d19bc71219b93251e1cf8e1e3878a1e193613e3c78e4e0998e57b4f7b48d85963de4f8374e859a6f940db1498d020364f7b48d858a73d49ff223889227f834d3dbc2b23d6cf5a3db858a16c9ced3dbdcfe1679cdd3d6c5a616f977d382ce0a0ac4e832bf9da939bc176812404f00b804e0c49389398c3a20ca94fe7a24e4b32590625d64e1b75185ae1629bd9384ce1a3849c51386d8d6384c7061ba9c4d382da8a16285b216b9bd136dc1762704cef33b9fd1264ca362268991361c00a7274d536e49b11343c13e352854933cc04200a81d133bc02682e4cb7337a00932bc65609382366d542bb00e82ba23b49631c397522584ca31ea8ca52b9c32a2d18ae5314c0f652d4c4b70c9c3637a9c2d203c80a20380e5257cd22554431f463831d083c20e2574c3b3c695712d0ca525714a5f0d08a5d2b8cbee2d79b112b4c2d23f49de527ee0c20e149f754183860cf8425274cf9a3e89e1644c8ae20f549872da94990d8ccaa0d8887925fc3165d9873525cd3fa1e89461240d2267b593f5230c3fa386487b32a8076227481b206935a4d49361206c81a547878254f481b1dc9352548481733585e63cb89aa179914e791853224f44b731584b5201ccca7bd47af2dc89311e6ce7a6c6475b29a97e51cac1ca275455f645855d1c4c2de0b393b51c3c0267d546cf2d786be39b8ed519bc2d6520445319b845220e94851afccc63309b1119bc83a19b84523be86b31fb96651a3c7ee4e9436f1e6836d19bc45220e95f1187c3362d08a462b945db3cf9609170d5e21fa944d114c4525138efa1fa95e116acea62da845a3308ee50bbcc0e7c88e4a0bb458f7c28419157de0e3378e8114ac5f213de0620ac44f33358cce56444cb11a85f217d8daa07544a73cf964d114cefa06942ef3bc8ef62ed8c0e0d18b7a7ad90362c68cfa84041a71f899e9056cb7a79840b70699a2a692407301c8df63889a51) (ReplayFast.packedGroup 6 0xf0532f4e29af5287c88e2248a1d4c7c036566531b4c493173c9930905bc5ee05b9f614b1ccce814521303792114b0c02261352bb20e92354aac1761759371035c23684540cf03380d52a1c08e5fc48eb4bb80fa5a140cb023915224a8a8605280ca23a52a33cb85ea4a1ccde15452831829b81370cb9e37052771899fb549ccb9e7dc467b19e82b1494c66e4df524f18285fd129c4a658e52473329e2948edb2a4f7523748d95d25bb52373c68f325bc521f40e96ee3cd96993c7d22e3cf926116dc15e16d49a31e385c21e493b917fc5fe3c742bb2688bc60ae83e621483c1486d4ae3c694b1485cf2a4ef521352a91ef3cf94853adceb65a24f3b26085b507fc1fe20e8f39474ce6634451b73cd98293ced48652b8f3a52a51ab33d8d063b9447f219847e1218e72154503b3cfa0bd152d03a15249e302389e145bd16e1d74a232888afe5264f6302680aa2764ba73d88ba5042c05e04243f30fe83f107fd4ae07f94a9382d47a51d947e43f82f117ec5fa382518b09081b1461c14a0538b7a80f51772da8ee532ec0f655448fb03d96b502ec35e0b8408332e808213480ba23e9bb663d40cb0329175454c92a454517f33585e63cb45b701da0ae22741b301d85b6260887a79581b145dc272052515333d85367b2469b1608699413cb6641343f30cf83f1314cc524d180fa4cf4c5303c8c51249cb3e24951333679495436c3aa65d509f6d79b8e2ad9b9941cc0de2f89689417cde633d8545021c0866b5503f16089022d58be67bf918e44f828a0a78e5940ec0865ec4e5b1608e5940bdb4a4f84fbf3679689396dba68189b1e39647ff19987fd286cdce2864f9f06692c511ac46a0ac453f119853d2aecaba54b99f53baddee2258abd1e9c7761e943f30fc9e792f3db0245e478703d80fa4da470f2d58be682181d61c39255170c86a1e1434b06985c1079c1e60d2487b26088792afcbde2af42f32d6948104cc1320bc4b1f28c958529dcb1e6f2495b6a99ace08d90d9253cbe62d5860217d817622c40df3cd80dd240defa47a46cf2d5913d037c0de25688521b348bb39e88b51afc6be35347fb0c288b91b3c0de60a451b223889240b40df3ca80de1b387fa2179cd614647fb03786ce1fe8f2a2178e7614647fb0378bce25386ce3ab8b6a21a93f648980a64639efe3b5841a29d98991b3cbce03786ce2408be629587fa3ca9611375cbe679b49032f98a56214909d1b3cbce037894e3e78eea2f986ce375886a5758ffa76e8f2a16396124f982ce3ef46cf4528be62da886a3a9845278186ce1638f16106913e6e289013efd3e672b96b93e7ceea0378bce4528be62da894e21a918e163841a44f9b8a3ca94f23a984521b38f16240c1c62404eeb0378bce2538e764fd830a4898b6a21a918e7bf841a44f9a61037c0de3e7885241c48c73a98b6a7578ee90e1cb7a39d830646b92be0e197262314f4b2d78ed53c0ce763c04bcf3cf8f4a2f381e63a984523c581e649a92622d781c67a94f4b2f38f4a0794f037a38f01253c84e2188f2a2534f9f3ca96e93dbcb5e39d974d3c0ce763c048c72318ee12f3c0de2f34f0346b83064af950623185512fbca9a45c8bee3c09f393bfca9a6c79e413adcf3e5b14bcf21a9d565b84a1f280834d238ca7223842fb35e8db1037cf2a0be80de5bd491728e99d904cc1327e849132f387351ffca3a03ea0d1077c9a2077457715d85f9097c3ca09747eb18b85390bec7ea03782fa3ca96810d1c16e19442fb2458a1e0d180de3ca82f915aca422cd80fa34a889a8348f9e24442fb0be851b1fe96110becc36213884253c8b6a59595d63fd8fe242b87fe0ac851a0be9579146d5d63ff8fa20cd866a1468a4227b9dc283496de07a9de203e96b9146d6ce5269dd25b7851a5ae81fa6fc42fb15a83a20b0927649c8bde3ad86721198d9a17c818e0f382c67f58efe5b381ce0be4eff24189925b78b065ae4c373ca93112f3de9a1cc4a232968e9127ac672637491703789160378f2a595884e30d49a72fa85fe27689d629b914d0d1cf2a0d180de253c7ea5a047733b789a63b943470378a1e2da8772288834678f840e253839640f9e7e03b82c63ca96ce55e89ea5ae4a230378772245c8463ca93e653c87fa58486ba329975a417879e3fd957a77b89162f347732878b6a037913e37587721039bae81c8f2a2884af33a78bfe2bc4a232aa96ce5b796ba288889a0b19fba55e876e3bf9cb1375cf2a59547733759fe63ca96ce4f987725ae4dd73ca8c374f994fa53c47730cb87727924a1f03781e527acd2a53d40df037885225643bb2cd83b9256c7ea59f494336a97ed245ce4e325490f2fa8a5a7b6490728789591c4c5f61c485f923bc03a0ce88ed100c5f665385f904dc5f63db40df1008906214909e21480de04d451b2848a3246696bd037c66a1168e6a16a80de21a885e44c89167ed8fbe2de8b9e3098a123bd8bb63a98ee6347845a39a8e4e16a8c0e14692166cd8b1a40d8cfa549963e)) (q (ReplayFast.packedGroup 6 0x58a86ca010802a0148c8e15c89ea17d8942075409783a801e119868a096897e1fa8095132c46658a9456357804200a992e13248b330090da05447ff2f98b561ff802622c498734d9e9d253d0823b947ff2f98c062538bc23f047fb223888a24b4123048981108dc236773473700786771a285f31048881096c01e119873e1cd94427d6825a5d9432300a9629097c5f2250a065096c01e119868a63f8aca6069025007c82a007905a50692ae549825a10484064d994ba0e8883a207957a54c8c3a57587ee2ba8ff654595623f894f62618b5a2e49559096d56e52790a1007c82a207905a0078406104924220e825a19d87fe2a280f209794ca53486660cb877a1fb83a66c394c605394f67748ad1097c0f20ca975a3fe8ffe76e8fa24088b5a53d9efe1fe8a120c895da1de866609783652a2d29a4b892d6518982253e47ff3d7930e403832a0e8975a516911e3fe8eee5949dba2ba877a0e69cba5b68dc680b96b5096c40610490ca49f93a64e5934a4f99f9a2ba8eee0e68ffe4f58dc63e8898680b93d21ff93c9007d05a00781ef20d841d06ed482107401f20a883a4c6923641683f6490881e2be967a5bc964e53a925e49983a63bb86662ff95d60e68aea3fd8ffa3ff8dc63728e025b58fe23e887ee5828f022d68a922f781920aa8faa251801e03e96b206e96c62a2819a65f401f096a0d207c81ee007549f2098af9490c82a41694d6101841220e86764cd929652c93f251980f21de86662079b0e51c814e0548aea490949e65a8b5953fc9862eb54fb2d694f739d8d161548eaa6df54f33aa8b7278d54e70ca8ffa76e90214c3e07a4c354db52f94a9535d4aa20e94bf3c994b1528c832486548320f923551ac83a486533b53a87ae4fc511f0ca953677283d92f4cbd244753331fb95f93f2de763f2511f28f911d0f8d33a4cc43230b383e20c854631fb92c91fed2e24e995e258b82ce0c88fca78595d61fe4ad32d68ad2538545b5bd96564f9832e54d8fca7859f9a20d94f1403d3a658b967e03c900e1fec836534447711d80262d58be61fe88b14b9d67a1fb9609418cc3a55d501726a90152e1c1fa2e14cbb32e92ad3d7d2e653b4f4770e83ca6e648b322c8fc12f0e0b23bf4b23629951234a95f52becf322be8f2620e96f52bec83a2824a171fb95fd282cafa1eb8a0a3c08bc1282cbc22c8882a1eb8e7634587f22588e960ac98fe1199a4e3058a0a6ca90a27e6877a3fe9a9641d82c6285874d2d7ca3e5b34b430ca90612ccdd020038a9a2d7917239d8aca15489627a38cfa3d198fd0ccc83248d42ab0cc82a90b2c2ca3d747af20e882a51687ae2d68b322d08a09516d38a20e8e49510c08e022873d1ebc81e1eb4e4b3c994f11ebc83a1eb8af92f0c7ee7864b233c994411ebc7f20ac8c163c9944248d8c161eb8bc24c647af2d68b32305945a2dc923a0b4975a2b9832a3928ff63fe8a123939dee76e8ede2af836a2c8889603b87ad516cf266ca8ae629196b9510d38a53c541f78287b94e2c836037886250752bf0c1938946bc30639d92be46b9f0d50ec44a10f8735406d01a18054331fc92e150bca527b9542b03786b21e2537b03796954cfc0de5a151d303796390aac2ca0aa502f03787f25994a171a7873925cca1625c417305c933d268c4c6268447f026847d2aacb3667243af2aa902d0aac3ae0aa47531e08751446c79e44647634de876105bc26a05b48e32dc88e1278c52227849633a891d10c3df9625842db0b6830d451c02e451456b199856923bcaa623b516b3aa9ea9168c5a245a481720599250d8c9820d847770378775082c21e0d38209025c4761cf809617c4a0b3c996551a9d6a203794b10aac6a60aa42070818a09505ce7280553437169d722ad9d854a4dd565a44f4b39d8f49441d69a03794a9433cd2a43f498b037934253994da26292912f6c0de57c96960b780de4f0a0fe5a14abb5a597ba5a1968e2f690cd25cc89a2cd88d62ae477725c876e1dd94152e2d49657f87ee59b498f4418b8a263513729e9135509c0de5a25193246855102ec06202e48bf22f91921544c3730d92ed494caaa03782d249454233c69611503c0de537540730083363a69e127e64b872358b4a30083363a68b867d353fb4cd93ef03793bd4f1d4ae037969d4f0d49e037968d4edd4de03793f10e3d5fa0e39601432d3b64f843df07e83de3e690c9443c0de4a54bfb0379489279cbfa0cb8e9e54e8fca43a89e6443521748593c13cad4863ca94b14edcf1a4f9539f0ca9c814b9cf1a53c52a734a9abd46dd1b65a891b63c6969d45bd71e4a9916d408cb3e0b4836928cca32408528f4b680de4a3529353580de4fb476b4b980de4a447631da8761446c35a446877a58d5393316a0891d4ce9a1d4424b08f824a6a042470919b514e0d11a20652f31ea8196398527b49e80f203e93c549ed2f203f92794d8de224d8536f1e195554dac85e079535f20992354d4cb2a54153474b191413cfd2ee3cf93094cfccf2) (ReplayFast.packedGroup 6 0x3791e50e6c3aa0e68412570439b0e68425058c2b217f81626e9439b0df839a31f8c6236b834e0df83da2988b7a00c80520128c7200f83f605885fe20183fe1029a1e3b985522ca872e0e4440b00c8c6219c8552844848e1cb93510ffc03200f852e05243f70df85fa0d38892223863618e8a0d0f6c39a31f8c6228789fe18f862a36b85f90e6c34e22288927a4437f2de834e00c804a07481d6003839a0df83ab32183fa56e439b00c804a2de81d60d38c2a570437f52684250dcc9b6466436f7bf90de39da0e50c2cbea4dd42cb3f6830a03782c90ccdd2e1349b410c2d4021f893fd0b2c7ee54a42c33818e1e76742bf0af9b4e1719c1d0afc5be16e9b590aac2aa16f85ba6e542ab6de85c671d425f1629b662ad9bc5096c5ae1669c4a2ad9d31081dc8e709835e6b241ff30f858a36141bb75b9c562ad9d7d064dba61f48f5905adefa3544163184860e146405f4db92b1003c00e1a483fe05a800e416840a105805e058819253a96c64f78c020e8975a3fd881e4b9967a20e96f23bb81ba2d68e767408962345855259398fe3aa839a119847a3558dc637382065b541bb77b8fe27a2896e2af41ab0e89f8a5d64193058805e003905a1028afa2098e4a6ca8ae63c98b5d058c00e416841652a81fe017800e416840a51c93f24cd8bd2525405f003905a105840a05a8ebe089858221a896606e86e6097825a207883a53a967a5bc93de0e881523bb8ff63f89dee2cc8b5a2a48bde2cf8ca60649e8a3258abe22c805e0588cb206a8f8a42190be22780fe23d8af21ec425b09781ba00381ca416840a05a86922be87ae39d91823448eaa096425f003905a10594d5096c99a45c8962250857632341ff209800e416841653641ef22a88e106ec00e416841605a883a20794da28292e5064d4e65d6416b003869222084164ae411b71787021c186ea70f409732a8f39013cb828218601007cd2a5ad400f20a800e05a881e007836e119868a0138b321ff404f207816a007868a0038882101836e04694162da8986119804e096809683aa0ee39a85f67d6808a774831240680520978dad05ac11a007868a07b8881046c00e3af81fe007836e11986e61a284c621a835a3438b7a46b8b5a1eb8a922f785f259396b24c2925e499811a2cd967a0e9888250589860fd933a30083364688ff63fe8fe24259dee41d82aa06489121a781ba5bc8eee3a78af23ea87ce1d388da05a941d06ed26a4988ea63119b3642491426bd8dd25b5411b0038826007836e0b0882207f84661a28d0e46b8b5a2f78a921eb835a3af86e6131886a59396b24ce92624c2926a49792665bc8b360e883365758e9e2bc8ff63fe88da3f89dee41d8192244869e1d387560b287ba124907e41097563d0811a82a400f20a81ba007868a0038406220400f007836e207833207f868a0038b5a132883a0258e4e4c38f5e3fb90c9003c81e0cc81ba007836e119800e1a28b562f9830a1ff84761e682bd0ccc01e1a285f206ec332007868a0dc81ba220437307f801e0db8466003868a22083f64d78afa59e96ee59394ea3a683367e68ff63fe9dee41d83722a68b620c199061cc962a39e869e0ce87567ea849264f853d0dcce9a119868a2d68bde2ce89121a78756124853e5d5838235741ff0db801e478881e07f83720df82c620a82590dfc01e1a281fe0dc8882104933610193f220794720db81523fe9dba3fd9dee0ca92961199c825229dd235294961ff85522d68e4e24943730dc8832536437352a81fe20792960db801e1a294660dc8882107883e52f437351c84661a28d0e46b948a2d68a4a22083f683593f107fd4a207f94ae2079472007836e119868a5198e9a0dc93362d487820cb888210193f20ea81528158ffa0b1907679c87310dcc73607f436f007868a0df881e19d836e220841210183724b2883a20a95e25848eee53193865d6900646c8b6a5768e9e3c38dc65848ffe3e893862ba8e06580949a80b8a1642393310dcc82a0df801e1a28882101867620783721fb94d10dcc01e1a2837e220841219d881e0e89a4e1a883da3fe9dba0dc82ce2d095b62e29dd24cc96690dcc01e1a2837e220841219d881e1a3436f20a86ca19d881e0df801e1a2836e4e195da58392ca578837220d94c50dcc3a62d487827e68ca63fea0562d69dba41d82c681a83721d48baa57e80ee12499d27bf436f0db8882101934a53294ee53482ce0cb90090dbda4e1a89ff23fe9dba1d982ce2d095b60db87e91d9d3964f890024e946a31fb92e119dc81e0df801e1a29296513947219d933651a888210193f20ca81523fe9dba41d86a220a94651a8c7661a89cba3a58d7652247eb5b29dd25ad46cb1cd837f20794d62be92e5097cd7e097430b0c2801e1a288821019efe2d58a9a1198c061ff9dd222e901648984661a2925a64f837e63342bf2a684661cc962a27782be64f925917dce6a2da8466301868a365853a3b4862e43889ea17d894276b425b2da8986505868a1198732))) (q (q (ReplayFast.packedGroup 6 0x4e0911a4ee46cb4cf948903ac0ea01542b753195164e192ca4bc960d092d5921c683160ada091091c24673885be7524247165859e743423b08e98da16c98f908ec5a616f99bd08cd68a28e9685005c23a005824a08c9aa908ec23a09143f70fd8f8d1aac00e5e19541006d1163d986aa1ab801a3138561159cd6e0598565092c24a32b801519dd7025c18bc5092ccae09241ef33d86c902bc1ee2b280ae19d43f71b989a20fd4a3328c8f9a78590ea7c14a8b3038d827ed48a721481e50e0c38210a423308f82326a4423b08e8a89091db56093824506bc07600388a62ad908a3e581ae037929126cc9b24674acb3998ac92b4c08e40c848d2a7d3ee4c9481350f80de577480b20480de2024a8b32b9b5608a9be129dccca222883e17e4a4b33586d5287c71e1e246c340b86c10baccd60ba4a1732a8f511f2c7ca2738cd625586d51b0c6c252147e71fc96791b0c7e651c458316086c10bac5820ba437f160837d282c582831472b1608db50acc72a0ac404f01382b105ac58205a4193160819100cc0320ac49ff40682b1003c00e0ac4087160808527ec5825674377160837527cc5824b045cf16085cd1b1c5821b141731608171077c58207749eb1609e6511fc58211f49c31609f5d240c58224049a764182b1266c9a60ac468b1a282b10bec5820be47131c482b1100c4020ac44ab12a82b125fd01e0ac41cf07382b112dc58212d496f16091e9257c58232d49431609371249c58233c49131609b1523dc5822df48e316090d1236c58256f48bb1609f9122cc5823cb48931609ef9223c5823b6488b160a031219c5828324587160858520fc5828024833160a049209c5827de480716096311ffc58260247fb1609079070c1c20ac45eb16085e91fdc582219412704982b11fac5827f747d316094911f3c58252347bb1609e451ecc582364479b36982b117bc5ee0ac45e717982b1123c58212345d717582b1178c5e20ac45cb17282b115cc5720ac456f15b82b106fc1be0ac44831608481121c582121457f160857d1e3cdaa0ac41b706d82b10c0defe46392264fd841a0c09a611d9c63e3b7421f0879de11d5cbfe3a7832e6ce9c811d4ce5a3f082b1072c1ca0ac474f21581e51b0cd5a77486c11cdd27a4d847036db9b626a180666dc425f09785ae16c9c027058ab66dd46eb427859a7249c262ad9ca1096c25a386425f4d085c65cd425b096825e5cd46cb36284d100cc03281346a300c916d1a7c0324d1469300c932d1a3c032450468b00c89411a1c0323db467700c8bed19cc032451463f00c9b3d180c03227e42db00c82d917dc03240d413300c8131071c03207140af00c80ad17cc03229d45c300c8d3d070c032070457700c8b190efc0320ef453f00c8d45146c0326bd44ff00c901113dc0326cd44d300c8c8d015c03201544cf1a18415007c95e349801d105c41622044cb6b79cce1399ce1124c5c67439cda1399aed11ec5be11e9b221339afd11ec4fe1349d2911dc47616f9a9e13f9bf911dda8e6e784e66ea44671199d1a1659d51119c5be1679ce9107c41e16985be75d441f74685b273e440b0038e6d0ffc7f652143f71e385c254f43db2de8ee10ecd9a67b498490eacd127ab83150e6c5e214786c50dfc0325678db23208d72450436b73c85ba6f5436700382aa0ac434f3679641076c00e36e414305081d348b80de478419f07585fd058c44610f899a13d4143481800e0ac8802478405300c9f1d012c5ba73a403f037944d00cc14249b8052050834e222803231f804a31c8c6200f95c22d59efe2f9949a29a8a621af90aa36b924a470923e07581464698d226cb40530ea923200380525708c7e3188161014c05247081d248c800e0ac8c860508c6239f8c7e36f924a076819e47f9c15014c1d248c800e5708c860508c6239f834e00c805229a9bae0ec84164798a1e0c48bea7cd8f45074d23200382b2570834e00c8c7e31881d229a83b21058a1e27f8bea7cd863e36f9b81074d1c248c800e0ac814249b95c231f8c6236c941247f924a076819e3b19bf9058cdb2504414357091fa0df91ca05881d205091e60b1888a03782d20b3922a2b59201074d1ba03791bd050c1620df834e22280320148c72318803e0da814207491da473879e03c836676e912e0e6914a66883124778d564a9439b49a89f250b41d300f80320df836a050816231f8c863228c7231880de47d80f2074436b058837e0d38c0a00c8a9e223803e0e680ee0518b7235287fa2848a6249a89f22d18c1a44b9dba0da83260cb8b2e3ab91d6037920d0e6c16231f8c863228c7231891e603791c6074cc42058837e0d3888a00c805245299a20c492226ad8a4e2fc8a5a6ae4163003803201281d2318839a0f685fa19f81610f6c00e2f2439b00f8052003804a00c881e270416312181610dfc37e0e683da0fd800e2de834e31f8c723188c2a2208dbe41381624a888062c0a1110fdc3da00382b20e691e649a87ae0e1880248243db48c83ab) (ReplayFast.packedGroup 6 0x69e83ca46242372a68aa64d3800a2c28af608d893a24c8cca222853217285e600082e6816800e0a78aa22a68b0e2bd841a2138e8e3b783f66158a1e68842e723c80975e098ba62a983205783ca025423700288f22c28af602395ca45f87d214b892e00385ca2a1848a0a6800232482e608d978262e98aa60c815e0f28f3908dcb0e2bd841a3b9862621682350b9c08e0028bba1f485ca10f8bb22a9811e015862206242372a69da21fe87765dd400b2c28af60b9800a38c85e21f48939002c0062c28af6002800e282883e332893a04e9b85002e046026800610f8b0a2bd831a24e89327f38cca1498d4a20f800a09a81b603a400b8288a9a2a88e8a0028e1e2a69a7a60782365d8431b81180062c28af6572892e0a09b860e6846a2c98a9a2c38af60e0800a3b8831a5dd866a773439b2c28af6572892e0a0994e002a04665383820c68a9a2c38af63b981cd002ca9a61283b200243832a6986669b9a2e1c786490c6ce1669e41cf5e59775002d9ce1c79605001c43e2a68aa62c28af60e68a7229b80060738382026a0462578a0a20f8cca24e88e61f4813e015831a05d80020f68b5a10a80090f6c43216483b10e0c1ce0018bb22c28b962bd89da1ff808e24e888a0f641cf001839a29b8a722ec8b0a2e58af6073838227683ee24e917e0f643ef10f8bb62a68b0e2c485ea11083da14c869a5a98b5a3c580021668a4a5de991e53695060b492390f6c06a10b4383001839a29c89b60e087f614c83d90e0c39a26d81ce0018a7223c8b0a2bd893a0e083db4aa8ac90e0c6e664d8382167860a000438368c9a7a11885de61b41cf001839a29c8b0a2bd81ce0e089b62b28e3224e84be002438307380021c880061f38bb22c28b962bd89da01a8cd645f886a24e41cf2a980a22a68312001839a29c8bb22c28b962bd92aa2768aea126813e34e893906bc06a00040cb2c38b121d797d65eb97a25ea97925f087463b2865a4b4406b166858a5e840673b8921d001c0661178bb22e580062768a9a2a88066708806a13080020e68a6e2598a9a5e098aa631983205781ad019c06a2ec8b9600189da179843e2a8868a130800e0e68a6e29c88f22c28b122bd81ce032921e6b98d320198939032ca9a2a98b0e2c48af60c4872e0e580ca0f6921d01acbb22e58006276843e2a8868a003839a29b8a722c28af601a838224e8d32487406b0e68a720038a6e1098bb22e5800627685e6130806a0fb944e21381a652143ef037938a5a6406b003842610a843e2ee8bb22a981ce29780560fb8189001c96623c843e2a98b1200c85a60479df600385d600085e217b8a9a2a98b0a2c38b122bda0b61c8826216d8006765974a01a99f9001ccaa00145b766f9a125d8806b14289a1001cd6a285915a458911642f889e001806a15887c25ce45a7175800217b800e0e68a6e29c896623c8a9a2a9842a69f806662e98aa60c971632a806222790c64598a15019c42a62a896610f8a9a2a9808e032831262d9832327807e22790b6445806616985ee4aa85e269598ba000989644e97e1169d8aa2598bb22e589da5e084c200083ca16d406700280650e6cbb22c28b962bd89ca273893224b85ea17b408300f937d019ca9a2c28af65e085c616685ae62e80026258cd6205943618397165f8822a01985321a640675c598aa2c28af662d893a23f8769002ca9a6e1896602092aa002800226e8cd662a858a6258e3245f839a62d97160199885020d87e2d78b2e00085a602098952d7cb5e002d2aa00298b9020db8626d8a9a26e89662ee8bb62ec8b9605d861218183765c598b262a987e62f80826214b8752b94661e093352a2ca8a6f34b7f2df8b831629bd637f9bcd2dfdbe637e9bed2ded7a216997892dccb0216e90e63b18ece7474adb14a800e2b680aa028825a2d6436b0da859a1659bb92d8cf7a389a0f92d7d8ba16f987d2d4db421679b052d0c72263b482762a98322ad98c5132da1213a994111ec8262f140eb2c48b0a2a980e9091c24611e8b4213284e61679cd92d1cb4616785be7394b4775385967454b436b7859e6bb4b33304800d2cbc59661f4aeb33580a212147fb6849a1a37a9a09012c04a1668b3112dc00e2cb84b61059b8512dcb2e003816247c852a12d87fa35f84d232f8ae92cedc1216e9d212cbc4ce0039df22cb4b331659bb12cbc00e6e1924d2c6db860aa4b032c09c0e3b19bf52c0cec256a4a2728985c616697452baccce5684a8b1629be5289ca266f0859e6fe4a27289859e3b39c09289cece6f3404b0129bcd124cd7e20c447711d847a124438f4e192ca531838e58349935579f2a264488f3bd8a891bcca262e143ff20083fd02ec6f202e447f11f800d07bc44607b416f026816d20cc83200345374af8141112c44a39184d10f7ca260f742db05082d9032c536032486b50e888d1e8c0de21a93c61e894192b5cbe62ea925663a95b26e9804d2b2c0022a7c58a16799bd1eac86e2688a9e1ea93c5268c86e550481b2068776)) (q (ReplayFast.packedGroup 6 0x260887a502947a430879e3eb82e1025c8f2002803e0448262023872639386e6001843e2ee8bb62a3843615387de025985a695999e61296fe669999666f97fa0a9807e22187c232a8166039904641a90be3d391121ad88a222780c602f874a38f8ab22ab896a2e383c607840972ed8bba15387de00386e623c85fa07c97aa5eb977a5ed97ca1f0807e07880de0f1965a02581560a4928d055ca9a00380de5988aa6764939a0478056055880d078c00e07841f32ee8bb615387de00386e605781f26179a3267e99de0f2806e35a87c2158946e4ff90461e7849507ccbba2ed854e1f7800e1b9807604582ca61b9a1267b87c2078d46e4ff879e1db82e2073c01a3ec411732a89821688879044c00a00f87261b9843e2ee8bb62a9865607381e200087de09f9a560a68a9e0988116044892a00280021958a9e003872600181f21f099de67b980267899d625d823e21b92e907cc00a00086562a782620038bb62ee87261f7800607c886e67e9a026019a1225d92dd07cd52a19992d9044c6560a68a9e0038112619985661487c207c411310f9a5604481f608399e507dc00e2c28b0e2c48af61f081f660581f25aa41f71f0800e80d904641a902a44481f607c826e64841f7682874664e4113003843e695808e2a98b0a03489e2015835a07d9a2e68299e6605888601f886e1f081124b641f707d820f38599ed07dc00e2c28b0e2c48af61f0928e07c99fa5aa888601f811107cc86e1439529044c2a6055800e10da036411906a3ee8f4e44482e207c81f61d080de533965e044820d0a6c58a17b427f2ed8bba002803e1c981e21f78002073808e00486560018bb22a98b0e2c497aa5eb85fa01a87c221b81da098952a0c686a210e875d078c1ce002801200f8cde0018b0a2c381c207897ca12684c271885ce148827322e8d19078caa22c28af6078892e07b8df65f341e324a8e165f041cf00280120018bba2ed8bb22c48b9677d81ce07097ae5de8676142886e0d79afa5f285b200382624d641cf2ed8bba002803e1c987de0008b1277d80122ec8b96162826207397aa5eb977a19d87c2142835e4d541cf002800216285ee098858a0038656020ce1e16d403f073808200f81c200099ce002858a098800e61e8b12078977277d9a22142835e21b9359078c1ce0209a3e00f81c200099ce16285ee69e8caa61e807e23c843e695982e44e904642f889e25d9a5a24a8e1669b41cf00f80062c28af638c85e224e827e6e1408300f81c2002800623c80820ec984a66984b201f908a3df81ce2b29b86248822608d84c604e826a5cc86d25fe41cf003984a1b98a9a5a58f36177408300f81c2000800a10f858a003826202081ce5e581e2199954108dc43e2a98b0a2bd893224b85ea04541e34ab86624bb41cf2a98b0a2bd811624c828a20941c300181e1020c00a0988081045c11607040830038a9a4de82f100fc03e2a68b5a4de94a500fcaf62c2823624e8cca002800623c81ce02088f2001800a2bd8b0a08d893a332893209c83b20a5803e10c85ca00082e635a829e0d8985e5d283ca4a5822a188980d073c2720ec97d60a5803e07384310a5c5d2179859a0004273195829908dc00a09c917e0a582360ec829b0a680125f54297002827245f80060768a9a0a5829a4de431b00497ae14384da5f084fa5e4429b0ec8012020427300280062a6803e003827203782965a5968a0208a9a037969600483b206680b60a692ed0b2d7ca0f2986d09cca9a529800a00f88f210c81ce020800610c949602d898224a8e0e68b41cf68f97d621e8caa260801216883b2172800100fc03e08d843207385c65f542372a694a500fca9a0a581ce2d6803d073c43217180835de8ab65ed403f2a69379002ca9a2c38af600282361178082023803e20187fe2b48319016cbba2ec8aa60458272062805500fc0825728aa22a68b0e2bd805a002845e0038082572808e0018a9a2c38af6073989204f813a3b8803e41582ca51395e64948f9e5de403f0b2803d073c00a08d8082023843e2a985fa073811e0f6429761e83ca5f541cf08d800a17e845e0e6800e2c28af602095ca24b808e10f8aa62c383820a58ed607388e60f6c56e01541cf2a681ce0fd9a210e0c45e02095ca0e0800a08d839a38598b9020c3da0038af62c2893a3328b2611780822a682ca00f882657a40830f6800e02043db2bd8b0a24e8cca117823600280062a88a9a238806a35280023a29afa0c6c25e41540832bd8b0a24e8cca2c9845e020944e0b2c2ca61e870668842cb1c2871e61540830028236117839a2bd8b0a24c8b1277d82ca23c8a9a2c380de020831a3b79775020c0de1178b1277d8af62c2893a2a684c200083da020852635287961d8977668843db2ee8bb62a88aa61f788461b642cb1088a7a10640830378aa22a68aa61b782ca0f6808257a88120b487c261443db0378a9a1fb866e4e6879261542f368582f10e6ca9a61297a20ec99ce1c783ca511431b61e977268f97d6) (ReplayFast.packedGroup 6 0x54c880a1db801a42640b75a280de525407723c800600286e600f8722018826201e805a02c800e02d85d60008076035d542037941901dc00e143850a21b968a01d99de679973a25d892a67840b721b8d9a5a29542143850a03597b668b974a24a80b5035c97626097be5f0892a5c040b3003999e67e99d601d800217597ae260968a55680de19781b101dc7c220287b6426405b0168002002803e1c880762c38b1218b875d016cb0e2c4800a00f872201d875e1d0807a01882621cb80a21b9843e15380d602c9a2268499d638e85ee1f0805a1ab844241b9a1a4128eb9035d9961f0801a426880902ccbb62ee800a00f872215387de01d8062098800e028843e21b80b267b85ee03599e61439541035c54e2c38b121d78bba2ec8aa611099f21908d6e06286a203540b321b800e034407701e800a018800e00f87222ee8bb602c80021f7807617b99be68499ee21b80d31f0966502cc07a00280620438262003803e1c880a213099be68499ee21b80b2115994102ccaa22a9812501dc07a0028062098803e1c8872e028800610f8b0a2c38b122bd854e155811601d99fa68899d632c805a03696aa1f18ebe1bf405b2c28af624e892e01680d22a598a101dc43e001800a00f872e1c88062098807a045854e155810e1b98b0a2bd807602c893a620976d02cc43e2a88d0203684fa1348d6221b80d61f080b1035d73a600850a03540b3156904a429880901dc43e001800a00f872e1c88062098807a045854e15586e623c99ce66999965e88e3a01d87c204e844203697da13e99c65fe80b25cc822a159904641a8f761ab810a1de810504ec00a01e803e1c899961f0872e01882622ed8bba15387de0038b0e2bd8ee21dd9665045c00e2c38af60458ee204e8776055822e550413b2ed8bba15387de6679a0a67599221f084e254c41171538556003844202f892a04597ae67e9a226759922686815e2218cb238e8d6e34290523594117055811604e9791055cbb62ee854e1f7999664487c2474945104ecbb62ee854e1f7886e045991a64a99321f0897a596411713689a102fc0be044d7ae66799225d09a1a05784de18c40bf003811202f97a9044cbb62ee854e1f787c204480de21b9912514411354a96166448746142972102fd9965ce991a67c824221b854101ec00a018810e098803e1c8800623c843e2ee8bb62c38b1217885ca17980021f780be01e875e0449a1267b97ca65087c21d1961e54680b6139892a5d841132c38b121d7811205581165ea813a5e44157677992a04ec7c214441135eb811667e40e71dd93c6031d5421df963902fc00a00f872e2ed80621798bba1c885ca1f7800217888f203980be03140e72c28af624e803e0188bba17285e2028843e2ec8aa60348056186818902fcb0e2bd8ee202f81165f597aa5eb97c21f08eca59f40bf2c38b121d78af63b89a3e67e99de64a9a2e01bc7463b29651018c00a00f87221cb8b0a2bd806e032893a45f80be171800a00f872e1c8806e0328062031807e1818001032ccca21a40c7002803e684872267b99421d18b0e2c4875e1cb8b0a2bd893a3b88462697852e132952102fc00a00f806e01887220018b0e2c497aa5eb97ca01f8002181875e5e487460d3406f018803e01b8aea02ec0965f285b25e8406f2c38af6002803e1cb806e3b88b0a24e806201a80021c8800611c813a14880ca0258272126409716b85c666f406f018803e028843e2a885ea3328486149853e01a800201b857a03a406f01a8636000406300f80a2001843e2c28af6018806e2b297fe05d823609a828203a893a14987f501bc0062c28af638c893a24b82826e1406300f8b0a2bd8aea018853245f8939018c03e0018b0a2bd806224e892e12f82825ff9a35018c03e2ba800610f8b0a2bd85ea110852624c9afa05b865100fc00a0018bba2ed8b0a2c38b122bd803e3378726044806e24e9df601880960708e321b180021f78aca66799961498d4a0769aae1f0875e4e887a64e64097018811200180965e8806a17180026be99bd025c06200f806e2bd8b0a24c893a337800614c80961a6829e5e085c60a598b9025c06200181da21f928101fc59e16697c9018c00a098800e00f8b1201b9df604487261b98bba2ed8062070985a00087de667984a66597326ab87c24e69356037876e07380b9018cb1201b9df6044800601885ca130999e61299a666f97a26ab89820f29329018cb962ee800a098800e00f8b1201b9df604487261b988f22ed8bb200087de01f85e607c97aa5eb977a19d87c2018835e4fb81e101fd99e61299965e89aae1f083ca4c8406f044800a00f87261b98bba2ed806e45f999e61299a6665807e025826213085ee00087de5e887c20f281e1025c03e01b917e337800610f8b0a2c385ce17a852222e8d1a126800201a9a56194406f044803e337806e22c99be2b285c607097a101bc112002803e1c986e600188f20038262025800217281c2667984a669999666f97a20f2806e)))) (q (q (q (ReplayFast.packedGroup 6 0x10f844600c9dd22eb85fe04d802e0a1a07100cc44610f8b6a00c816204d803f0dc8bad00ccb6a00c81d100bc44610f802e0118bae06740330508c82111843e0118c763198ea60039ea60df87721a485fe1a589c1006d29e52d81fa55240135099479002d3b65a594865a386ca4ef82d239740070018f0a30d40073c28006002930d001c00649f400b003800a4a5882250c400b4c5800a2da92964b2929a0049efe7408e7628492d6489855257588960db88aa3478ffa52692f642c93022d399fd004d2962da93062a48b3e004949a77493024bd88d62bc9f264b540134a593060b48bde003a10e06a400b00388024a54007001945e4c54007001800e4c2841271b81da6e1a10e67092fd001c7ae4a540032a680066498ce210f8aa22c480020049f3e246801a003800a3a38e7e1cb826234c95061a2808200f401b00187ba02a8532016806666f40130008a9a0018ce22a88b0e2bd8ee639f400b2a699262ec8b0a2e58af620585e227540032a680066498b0a2c38af60028ee20068002003801201e893d004c012002801a2e580020038a9a001992610f8bb22a9891e2759a5617880320d4811e2c38af63b895461ea87a201840030018a9a6498ce21ee809601a80022b288b21bb807d01ad2aa18280b9006c00a2a680066498b0a2c38af620589aa24f801a1ee806a148849a18e8d19006ca9a00199260038af60028b0e3b89dd2487400b004800a2a68006649843e2a88aa62c28af67cf801a2d086de7b1807620589ba11080aa003826201b868a00f80023408d321ea811102acb0a2a68af600188161ee806a34e849901dcaa60028012006800602a8b12128807617587ba1ca863612b407700184a238c8b962bd8aa60028aa2004801a1b78a9a7cf8b427b1891a6498bb22b2800e09882b216d803e388885a10698ad00fd99e6ab93f9006c0062468a9a6498b0e2bd86ba2249e0e00392b6466921d004c00a2a680062c28b122bd9e1e1c8801a7cf9df600f800e098801202c881617884a1004ca9a0019926098800e2c49f3e77d843e2a8801201d89ba1a297ae34c881901dc00601b8a9a64982622469f3e02a8ce210f84a206f807502cd99e6ab93664e5876e4ef407701d8d322a0864e19180e901dc00e2069a023889a1101bc5d613084a100fc00a78787222c480062a6801a7cf9df62468aa62a886e23388b0e1ee92b634e853201b807601a849a00f406b2a680022b289ba01a40776ab93e2655881e01c406f01b999d006c00a78787220018a9a2c28b0e2c48af63b8801a1ee9faa01d9a0a01b999e2058e0e684406f2a685b201b89ba68440972c28af629c995d01dc0062a699262e1905601d93c61eb9dd25bb40770018a9a649995601c87ae01d82d277493dd01dd87a3b2986501cd63a1e093bd006cb0e2bd8ee20029e1e00382624f1801a1e880c5006ca9a00199262bd800a78787222c2801a66788161788095006ca9a19580125eb89ba26b9545002ca9a0019926006865601c800a26a807602c80b66828e2e68040b72c28af60018a9a649800a26a801a195807201d80b224f8b0e3b8800e039800e098813e1d840b313080022a68006649843e2a8868a1e689ba7cf844214f8d0202f40772a680066498072002843e2a8868a2c38b1212e875d002c0762ed80720038bba6758096175800a00087de03780d1025da1200184a23839a0901dca9a001992601c800e2ec8b0e2e58af601d84a22758ee201eca6e48740772a680066498bb601c800e00680aa2ee8aa626b85d607280021f7886e4bb948659987ee1f0878a678873a0938312030973901cc01a01c805b16c805901cc006224873a1ee801a19580aa2a699262a98b0a2bd89ba26a806a000849a34e893e04f831101bc5ae5eb405b00187ba19580aa2a69926338843e2a88aa62bd8aca02597ca26b8176015812200fc1ee01c401b0018a9a2c28b0e2c48af600f801a22487ba4ad805a20580ca1479a1267b84621d78076650405b001803e00687ba13188921b988f22a699ce667999666f8e3a26e806a000849a33a8d3a66d8eca3268d2e76c8e55006cbba2ed800e01699ce667999666f870a13080021f787c25789666202826242695321db8019016ca9a2ed8bba2c28b0e2bd881617885ca67b84a200087de3b884621f0967d00fca9a00199262ec8b0e2bd8d9a016999e01b800e00f406f0018ce222485c603288b21bb97ad016c0063388b0e2c4805a22487ba4ad806603288b214786ee1d785c65f597aa5f0806e5e440771d19651019c0061ee8d9a02a8a9a6498ce210f8aa22a98af62b280965e889ae05d99ae015812207b8df2671405b36688720038bb60018bba016999601884a217580021f780d1018d9ce2c38af63b899b63b2969d016c00e2a680066498bb22c38af600fc5e217284a22668065002cbba2ed85d600087de1f09471001c8f22ee8bb6001800a1b9803e1c88062003826201e805a02c8076669999602d89825e885d600087de1f09666) (ReplayFast.packedGroup 6 0x2590f63e9825203b9fa1039c0e22e680de5a89dd25a2819a290822646d940e0e880b60f393c23fa8b067758fa255081ea0258255038c0de5a89dd25a28a4279e99ba50380b64f040db0b791b62da80de036968a2fa949a79e940e5a880cb4f080ca42e9665036ca4e034c19a2f883ba557889a26340c30668916387899102cc36a37e8049029cbe646d8b6a02c9b127bf918e0299f0a44f829e0a295b21d440a746d8b6a2f980b26c69b120299efe030949a69840c3037918e46d80b2030940e0fe92164bb8be62da9b126c682c67bf80c72258a122da93c203191921b240c70378b4e03d88d62428ede4358eae3d5963a0cb9c81030cbe62da9b126c69efe4638a9a30180de0f4841a0c0815a14d8a5657c82f60de9dd245c89ae0ea896245a85521b6863e355871a14c816a25f40b32f980de46d8e7657c80c259980c679e9e6e4bb86a64ed80ca5a2884202c9639032c3a246d8b6a0379dd252696864f08b1e0cd80c9031c6a603791b639d95f248582ce03096660509efe2f9918e2da8c0603193c266e8a6a52696864bb841a5a2870e2f380f60ed819a3bf9a866a78ac637b8e0e6cb9aa233d84fd031d1b639d80de48580c259995f27bf8a1237380c65a18b4e23589e6032c84258e40c703780c25998be6213858d030c0de46d8e761fb95f102fcf863ed40b70668dce2418e1e66640b357583361be40ab7749ebe2969efe7f2409b32591027a2409719886664bb409310f844604d408326d9df101fcfbe037913101ecbbe2e78ba649c405f017807a4be80f24f3407b017878603f927d01bceae45d406b3329285019c5be01986060cc85061359afd019c5be165844e11985066c2405b2499629014c4ea1459ad9013db86003401f0078b5100bdc6e6e1400320e8002013845a00b8b6a49d8b9e2ed8bbe3bc84520049e063098e7639c869a1a08862188860a019985a179899a01a40133a98ef23bd8051000c45a00b80022e79fb6004803f39a8e721a040130008b9e7ed803e116805a004886618e8401004c00200f8b9e7ed801218e85f9005c0163078959004cb6a3a98ee60008bea013805a1168be65308b9e2e892aa1f79fb6371883a3528de201b80de2f68011016c03e0008b9e01e9fb5000c00200f805a01ec63a04d400301680027818b6a20e804e116802e7ed886201940775c68e2a0b0406b7ed8bbe013802e3a98b6a16a8ee617d868e33fa025019cef63a99f663038452146807e45a405b2da8ea63b9845a33780027818b6a309803e013802e3a98c0e0168d36352868e13d863a17e809a76d80660ae8a7d019d49a075405b016845a337802e00f855e219871231b863a1a3405b1168cde00b80022da8c26781803e20e804e39d8e6a1cb805a1348eb233d8cfe53c8bbe453806618d8a0e29f92aa2764067116802e3378e6a2da804e20e803e7818c26000872e01684d233d88623038cfa34085fa026841a0d0833a0d18055016cc6a3bd888e1a383e645481ee17e809a10685f20e4400300f845a00b8aa20a39ece330809207b8b260118aca0988002491403f019805a2da803d019cb6a53f405b016807618580662da807a3099e063a9883a013802e3038ee601a8a7e267863a1f69fb61a78cfa0fa807f114841a0bb833a0de962901ac02e2da8ea63b985c201a40770198b6a01e9e060168ea6757883a013845a00b8c0e3b980763bc8ef613d85f615d8cfa15799160c983ea04091861069ec601f95424bb866602093ea51f947603e8a31020d33e03e9ab20f29a9101fc0de5e5910e50680de01f876e519407f6c380fa1b2407701e8b6a3a98ee63099fb6454807a781802e2da8ea63b98eb21169fb635c851a21481c62188c260198c0e7578bae26c8cee774839e1128dc620e804e01f878a2da8e1201d88761068392537968e0c99e8101fc83a01392ca06992ed01ecb9e2319fb501dd6861f89669019cb6a116802e0a391aa127405b2da8ea601640632de85ae16e98d9016dd5e0df404f018804e1058059013cb6a44f8bae018845a3038be67bf8e767c29e6e0198a6a114903e2b585fa7ed804e362830d016c8622da913e2eb806201691f204d80662e7806b18e9fb5019cb6a781828a309405b1d68b6a44f845a393802e3a98c0e337806618e9fb60a3868e2e79f0a79b8ee645a8986347832601a80de016406b4f0949652990fe1b240671168cde2178b6a44f8bae018802e3a98c0e17e806639a86823b99fb60a3868e34d80e22e7865278182763094067026875a1168ea62da8c0e7a8994e2578c6e06d806610391367ee88ee0b64067214806a29e806601bc34a521406b116994e2da913e64988521d68e4e3a99f1a09e89360198ee6347806d019c85e1d68b6a44f80de019806a0cd832a4e3406f0d28e0901ac0de7fc93ee2b09695016c05a0199ff22b09379019c98a53840632da80660188c25019c29e78180632e79275016d3da4d693ae4ea90ce4ec40473628d7204d40333149ac237b9ac500bcb6a)) (q (ReplayFast.packedGroup 6 0xa9b8602a9dd23a38e8631b8ea22da882a7ae406b104831610184ce003806a06491f20279b862fa9ebe77480967cc95920e3409700384ce47c9b862fa819200a802604d823a1018c0607780963638bc61f583c1025d1f2102813501ac03200381da01a89b6020c06614a406b0769dd22fa8412133800e7cc806a14a8b6202185823538d0214e406b003806735f86d500cc00e00c8902019806a104831501ac00e00c890201980a20c788820ab87d20c58b6e0e5406701980323378cd6332800e224890213380822d69b8601a4083020883a01980323378cd6332800e22489023168c567af9c6e3799da22d6809603dd42258340970eb82d6312408320e806600c8cde3358cca00388922408c5a31584ce10184122d680966e19ebe7748de60218081025c00e00c89022d68412101883a0198cde3358cca2248c5a31584ce09787d201a9ebe7748de6020dda277380fa0e383ae39488f901ac06a583a10e2c0406b097806a3948a261849da101ac80252b406701a803300c92c600c8cce07688b63178cbe3349c6e02083162d684060199dd22fa8c5a133800e13c809619f882a03d89261b6409700380fe5ec854a025408300c81da3339c6e0928081019c032333806671c808300c81da2fa8cce32f8c3200380827e18b72583406700c81da33388b671b9dd213384060c586f60198a5a4b1838d019c87e00c81da2fa8cbe3098af60038c060368b6100ccc5e3168c5620e84ce00380663318cc24898b5a04084061048316042818e2499b867749ebe0218de6043906635086da1bd944e4e182d2045811200c411700192cd044cbde0b481a9043cb5a20e84ce3d790ca4c3921a3fb8e623b1824a583410b040810721f91f1040c4ce0038b1a2fa8c2e2bd8101019cc5a20e800e133810e6e18c5604280aa37981061049dd202189263e18cda0198466107867e181882a6baa1060469515019c00e38a8dfa383971a7669c6a7489b4623f80661c5867e543410b0038ce604284ce003809e6e1819278089ae2d18e261194107133800e0418ce60439b8626f89ae30c410f042800d041c00e041810b3f485fe47c800e1848dfa3838b39041d18e133800e6e19f863a141030038c060368c1103fcb220ad81ba196928903ecf724868ec6200960d03dc4123a1824a2d68406133800e2448b720ad944903cc9563d840e73778a21038c7da11e40db316883206081861f68bc620e8f05032ca8a16b8f81031c5ae2e040c328b8ae239d8f85025c0261248ad9014daea1408051022d69a294969a08994864e293b610983a20cd8ae636893be0e19695004d69a29494864e293b60e88bd607480124f081fa20b8dc637386a6022963a0cd83d64559e1640e86ca44988523a99fb6170a01a50a8f4a5a5408b00493c2521969a4e293b620b8dce21786a5004c0124da9639004d69a5218bd600496862fd9126785938a57593b5004c1e603093be2dd88de5a68a52521938a4ed83a22f581d23789d5a5a2819a0228a0e07a89d20958666550903a0049fb5022c0c24ef88de521969a4e293b62ec8e3658e808a3f79e167e688a6599408b2379d5a5a28de208494865a6938a4ed83a20899e860b1808a02595f1022d4865a6938a109838a0748f324f1a0da02289f5030d69a294948602dd38a2b993b5029c0024f180a63af91b5029d5f2521809721486b1022c12e015407f079800b03791b62da80a65a5800a4bb913e5a2807e44d8a7a7f9921650383a20ca809607a975a3fd8ffa3f89dba7a2902206381a20224097037800a4bb91b62da913e01f80967f9940e44d92165a29f2e3ff90f25a88a1a4f040977c28b9a589407f03791b62da800a4bb913e5a280a65a596862cd889a01f9bae29a8202485940e0b48abe0e8832a43e910a4489e163d5818e0689f2e40881ea022c0ee19e82a101fc0de029969646d8b6a00292ee44f968a2f786a62268a364f091962358dce43b915e42c8e0e2aa400b03780a65a58a9246d8b6a01f92160b48b3e1a9808a5a180c25a2949a00293c223587562169639022c6a603780a65a5807e485822646d9dd25a28a4202293c202d940e0258e4e76483a62139665025d3c225282d22f780de02580c6408832e4199639031c19a2908fce3f590ae3e88996387a0d1025c0de03b80f25508d4a3a09c660318add022d04e087841901fc6a646d80de029969603682262da81d2025807e0fe9e7a2309da60fc9fa22fa808a3fc8132086814901fc0de025968629381d246d80a65a580da0898b6a032968a22f819a22680d215a82c6550898601f86aa09889a60388e4e5f1813501fddf201f9b8670040e3269857214640cb037940e46d8b6a52680c9025c1d203780a65a580da08991b62da9dd2038968a2e68a42039940e02d93c22c19dd629888de80b95427fe862a025a08d039cb6a0fe88c20fc9fa2836808a08240db03795f20369686774968a0668a420b78bde08991b62da96a203983fa0cf83f20878aee07a93c25508a1a) (ReplayFast.packedGroup 6 0x681ca37088a600f4033001802e00581e6006800e01b874e212969a4ed84a618795d61b28ff62779dee22b9291009c00600681ca00b801639381e63038f1e0b1807a00f874e21284a65a693b618795d61b28ff602b9dee7c59291006c0063ad801a00b8a3e5a6401b00b801a009402f001921100ac0065ee4027005802300193ee02d9105006c006079801e006800600892920078eb648781e60bb84a64418a3e03da0d65994023001801e4878f0201b401f00188a5006cf1200f40170019485003c08e001c0c213380c20058006003813621f80160018b32003c006005800e0069b860aa801600680060039b86041401b006817600c800600389c2207882a016401b7749c6e005800600391f22438656181867e183883605382be11d801a4d992ae55883de52e4017001801e0308c060768bea008800e27e883a7749c6e19f8dda005804a02c8e2635c8de62968f21005ddd227e8dda0538d7e01a86060058b720149061008c00e018852a0368065007c0c2076800626d89c6003803271b9f327bf8a662499a7d005d2c61b5400700d887e2078006003801e33284860098036030840600887ba17a803a20c8c6a35599a2088849220e802a1fd8015007c03a007800600b96a6003855233784860098042362807500ec0c200e801e001800e335848600a802627e8a4a076803630184062da8bea77487722c38d7a20783c100ec01e001847e00d887e17e401f00d800e00187ba4ae841200e89221fd92aa2509b86027817a2fa89ca29b805e007403b4ae800e00187ba25b8b5a00e80461ee85fa2ba8586096403b001800e1ee92ba25b803610496a621f8b5a00387ba00e800e337986a1218026010404721f8035010c83217e403b09785fa028a0ee1218c5a20c403700d802e00380061ee9b822ba80c20039b82076896e7e18b5a16186e900dc60a220402f4aa800e00d802e0304037030800600387f611f8922017804e774814e0074007011867e00d81da17e863a003883a84380061969bea37b9bed005c5fa1ec8c060f080e2005800500dc046207809600c846e11c867e2208412301883a20d882a0038bea77480ea0218c2203b80ce031862e151804200d803a0f08091010c81e025883a7748bea00c8c0620d843e00396a602e89da4538056010857e1a19391015c0560d5857a64f80821d940c7003881e19f883620e80963018882104803211b80462fa9dd203a808630880ee033847206b85fa03c80ca0108222031864635c905d032c67e17e800e06b846e11c843e01582fa05f82ea031c65214980ca2df80c637e859a75040f300d803a0f082f9033d31e051803a0f080e206b85fa5f480ce35e8d0637940e323d80ba03840ef26787b217e40870259dd22fa803211b84720039efe23287c9011c81e025803211b847219f88821048c0620e883620a800e05c87ea25089f22499b8605e83562fa9dd202180ee232804646689ca2bd82f9011db862fa92aa3018c2226d8a5a2b280f21498cfa011865103cc546191807503bcf9225b40eb2fa949a29689522d58215030c81e025c0c20259471030c83a00387f2536409311180e218d80e9011c9f20249dfe37981720ef80f201140ab309828a30b40970038afa1f9406f1e2834a025405f01b805e0139dd202a406f00b800d017c00e6e1883a774805e01b80c20dc406f20e9dd2017806e030cb6a030406f003892627c883a774805e03b806e030cf1a03f406f46689ae7748032301847e0309a7e1cf8e720408ee601b80522ca8b0e23341030038d5631a8d02102824503fc04e71b9dd21cd403f0798f1e48791067ed91ee50a803e03ed10647b80f6079921e3a980fa2b99eae4fb40fb441921e0798a4677786c903dd1ee4e2940d02fc1e602f8efa1b040bf48781e63a98f1618e86c2079921e21580be3a99eae10881fd02fd21e49d81e502accba4d9409f8088375014c0526ba809e3f19ae1027c50613b407f01f8f29025c6b2521408f17695f1020c57e39087b23da4007001931101accce0194033133806a0209f8600c800e6e181da0d9403301a80827e181da2da918e00c800e27a809629d894d020c08220e80f5020c00e20080820239c6e12d94ad023c08201a918e00c8316092a02a0464083003880201a918e00c883a05089ea123848220f802600a808e2d6809618083e20b582061669b5d01ac00e01a890200c809e020806621f8529020c06a2f9800e2408b56133887e020409f01a8412133800e24980be6e14083064a08647c406b104831601a8082025c09600c800e123802631e8831025c0320038482123802620f88922d6867e0038492097408300c800e01a8482123883e22484122d6883a13380822fa87ca30880962b685fa31e8a49025c83e2248966123808e1208316222851e25390ca4c3921a0b481961c04083076867e17e406b21f8032003809602080960769dd201a800e0dc89b62da9fe22c58b61025c06a104840600c84ce0038c0608e819247c8022))) (q (ReplayFast.packedGroup 5 0x8dd6004400300180de0068026007804628d8862018800200e8b4a0058086012802a00880366eb806601a8dee25c4023037804a0d69c7e2af802243e884a785815200c401f006886200180de0058086009800200e808a21780523a6806200180de78f80360ca8b4a004804a2a4803e7e08fca019401b00580862d9913e00580867f980060378016021800200e808a44d801a001806203780360e880120128e623b18099006c006037804606880620058086000803a0228036007804a3298ca200884aa006401f00180de00580860048089005c01677480060378046066805a0058b66218806221780520cd83a208989ee29080663788a622379dda7f681ea7fe89460f59c063fd8ffe42b8fa22658df6095401700180de0898016214801e00c401700180de218885e0148062000803a00986f20198de23488a4e2d28bea0398a5a3a48afe234885200c94062a49a421af9055001c00e0058f3600e8002001401f02187be01e819a01580720378026020808e0108076017806e007856a00686aa09889a61cc8e4e3919d8e366813601f85720bf812a19c405f02187be01e805600980de023804201d819a01c8b562f98ace437925645e803a1d48d221aa912a0178d5a6a640770e980de0b19e860ee8fe60129dba0c1939e01d408f2188005021d10e02140132f99f0a004407f06489fd007c016011801e00d4007001807d022c006029408700192ed020c00608c407b001942501dc0064fb4073001902d01bc0064de406b0018ab9019c0064f0406300193b5017c00623a405b0019071015c00601b40530019639013c0065a6404b0019695011c0065a2404300194dd007ca3a007403f29a8bea254830a4668afe28081ea0999f2e2738eea3fd403b00193c500dc0064ef4033001966500bcc1600340272fe80065a140130018b562f9918e10686ce2b38011008c00601c401f0b480d1002c006002401b00180d5004cb562f99efe46380aa0a78751003c0064878006007800e00481e63a986c27d988da00680bd007c00e154801b39c801d003c00600483fe003401300180fa00680121e3801f001801e2298006129802e00581e6006803e01b91065998f1239d80f602283a64a483363cf8da22818a2a4f0401f001802e00581e63c7884a00f91063c484f60bb94f20088a464cf401300780063cf802e004401f001802e0058e4e079801a072802600c8e7600d8a1229c801e00f80223c492720bb9fc6453832100dc006) (ReplayFast.packedGroup 1 0x180de00b804e002800e21880160218006037808a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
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
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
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
  have good : Claims4 f s27653 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z812,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R u30 Z1536 30),(zp false [6,24] [40] 1 0 (by decide)),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,33,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z162,(zb 41 2 (by decide)),Z162,Z162⟩,⟨Z1004,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨Z1856,(zp false [17,54] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z335,(zp true [25,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R Z1147 u94 94),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2044,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z2044,Z2044⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩,⟨⟨Z500,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R u30 Z1318 30),(zp false [3,5] [40] 1 0 (by decide)),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨bk107.2.1.1.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u95 (R u87 Z1609 87) 95),(zp false [9,18] [46] 0 1 (by decide)),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨bk49.1.1.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z188,(zb 48 5 (by decide)),Z188,Z188⟩,⟨Z1038,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1038,Z1038⟩,⟨Z1889,(zp false [18,53] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨Z2669,(zp false [20,23,54] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z365,(zp true [35,62] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u56 Z2065 56),(zp false [39,51] [40] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,14,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1360,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 27 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z931,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1095,(zp true [21,25,37] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1962,(zp false [20,53] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(zp false [23,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z392,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨(R u87 Z1233 87),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2099 u120 120),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z602,(zp true [11,25,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1423,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1423,Z1423⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z986,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨Z1779,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z285,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨Z1114,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1988,(zp false [23,53] [46] 0 1 (by decide)),Z1988,Z1988⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨Z455,(zp true [7,25,26] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1286,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1286,Z1286⟩,⟨Z2178,(zp false [3,9,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(zp true [11,31,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1471 30),(zp false [5,51] [40] 1 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z822,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R (R u30 Z1544 30) u62 62),(zp false [6,39] [46] 0 1 (by decide)),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,53,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z172,(zb 42 2 (by decide)),Z172,Z172⟩,⟨Z1008,(zp true [19,25,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1863,(zp false [18,23] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z342 87),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1178 87),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2049,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2049,Z2049⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,(zp false [3,9] [40] 1 0 (by decide)),Z1322,Z1322⟩,⟨bk107.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z904,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨(R u95 (R u87 Z1613 87) 95),(zp false [9,24] [40] 1 0 (by decide)),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u49 Z2505 49),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,(zb 51 4 (by decide)),Z193,Z193⟩,⟨Z1062,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1062,Z1062⟩,⟨bk109.1.1.2.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2676 u120 120),(zp false [20,51,53] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z376,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z376,Z376⟩,⟨(R u87 Z1197 87),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2069 56),(zp false [39,54] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1385 u31 31),(zp false [3,39] [40] 1 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk43.2.2.1.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 27 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z936,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2522,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z258,(m.conC 8 (by decide)),Z258,Z258⟩,⟨Z1099,(zp true [21,26,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1966,(zp false [20,57] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z396,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z396,Z396⟩,⟨Z1241,(zp true [31,41,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z615 u92 92),(zp true [11,26,59] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1427,(zp false [5,18] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1784,(zp false [17,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1125,(zp true [25,26,31] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1992,(zp false [23,57] [46] 0 1 (by decide)),Z1992,Z1992⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z472,(zp true [7,26,59] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1301,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨Z2204,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z724,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R u95 Z1503 95),(zp false [5,54] [46] 0 1 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk45.2.2.1.1.1,(zp false [5,20,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z826 u78 78),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1601 95),(zp false [6,53] [46] 0 1 (by decide)),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2479,(zp false [6,23,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z177,(m.conC 4 (by decide)),Z177,Z177⟩,⟨Z1018,(zp true [19,26,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1879,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨(R u56 Z2645 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z348,(zp true [31,35] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u95 (R u87 Z1182 87) 95),(zp true [26,28,41] [] 0 0 (by decide)),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨(R u56 Z2055 56),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,(zp false [3,18] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z908,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R u95 (R u87 Z1618 87) 95),(zp false [9,39] [40] 1 0 (by decide)),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 53 2 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1067,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1939,(zp false [20,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2681,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z380,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨(R u56 Z1219 56),(zp true [28,31,41] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2080,(zp false [51,53] [46] 0 1 (by decide)),Z2080,Z2080⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z581,(zp true [11,19,59] [] 0 0 (by decide)),Z581,Z581⟩,⟨Z1414,(zp false [3,53] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk107.2.1.2.1.1,(zp false [5,9,18] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 29 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z960,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1755,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1755,Z1755⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z267,(m.conC 6 (by decide)),Z267,Z267⟩,⟨Z1105,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z1973,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1973,Z1973⟩,⟨(R Z2759 u62 62),(zp false [51,53,57] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z402,(zp true [7,19,38] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1255,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,5,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,28,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1431,(zp false [5,23] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.2.1.2,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z996,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,24] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1133,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1133,Z1133⟩,⟨Z1997,(zp false [24,39] [40] 1 0 (by decide)),Z1997,Z1997⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨Z480,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨Z1306,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u30 Z1520 30),(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk45.2.1.2.1.1,(zp false [5,23,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1605 95),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2485 u128 128),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z184,(zb 47 3 (by decide)),Z184,Z184⟩,⟨Z1028,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1028,Z1028⟩,⟨Z1885,(zp false [18,39] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2662,(zp false [20,23,33] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z357,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z357,Z357⟩,⟨(R u87 Z1187 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),(zp false [33,53] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R (R Z1354 u92 92) u94 94),(zp false [3,23] [40] 1 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z924,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z924,Z924⟩,⟨(R u64 (R u30 Z1638 30) 64),(zp false [9,53] [46] 0 1 (by decide)),(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 9 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1072 87),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1953,(zp false [20,39] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨bk113.2.2.1.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z386,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z386,Z386⟩,⟨(R u87 Z1228 87),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2088,(zp false [53,54] [40] 1 0 (by decide)),Z2088,Z2088⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [11,21,47] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(zp false [3,57] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 11 (by decide)),Z88,Z88⟩,⟨Z970,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z970,Z970⟩,⟨Z1772,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z273,(zb 62 5 (by decide)),Z273,Z273⟩,⟨(R u30 Z1110 30),(zp true [21,37,59] [] 0 0 (by decide)),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1983,(zp false [23,39] [46] 0 1 (by decide)),Z1983,Z1983⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,19,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1278,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨Z2173,(zp false [3,9,23] [] 0 0 (by decide)),Z2173,Z2173⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,31,38] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1435,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1435,Z1435⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 38 3 (by decide)),Z158,Z158⟩,⟨Z1000,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1000,Z1000⟩,⟨Z1837,(zp false [17,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z305,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z305,Z305⟩,⟨(R Z1142 u94 94),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2021,(zp false [24,54] [40] 1 0 (by decide)),Z2021,Z2021⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨Z488,(zp true [7,35,59] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1310,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1310,Z1310⟩,⟨(R u43 Z2225 43),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z772,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z772,Z772⟩,⟨(R u30 Z1527 30),(zp false [6,18] [46] 0 1 (by decide)),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨Z2382,(zp false [5,23,57] [] 0 0 (by decide)),Z2382,Z2382⟩,(zb 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 14 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z813,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z813,Z813⟩,⟨(R u30 Z1540 30),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,39,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z163,(zb 41 3 (by decide)),Z163,Z163⟩,⟨Z1005,(zp true [19,25,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1858,(zp false [17,54] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2046,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2046,Z2046⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩,⟨⟨Z501,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨(R u30 Z1319 30),(zp false [3,5] [46] 0 1 (by decide)),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 20 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 Z1610 95),(zp false [9,20] [40] 1 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 51 0 (by decide)),Z189,Z189⟩,⟨(R Z1040 u92 92),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1890,(zp false [18,53] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2670,(zp false [20,23,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z366,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R u56 Z2066 56),(zp false [39,51] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,14,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1362,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1362,Z1362⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,53,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 27 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z932,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z932,Z932⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1096,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1963,(zp false [20,53] [46] 0 1 (by decide)),Z1963,Z1963⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z393,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z393,Z393⟩,⟨(R u87 Z1235 87),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2100 u120 120),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1424,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1424,Z1424⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 33 4 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z989,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨Z1780,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z286,(zp true [11,31] [32] 0 1 (by decide)),Z286,Z286⟩,⟨(R u30 Z1115 30),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1989,(zp false [23,54] [40] 1 0 (by decide)),Z1989,Z1989⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z459,(zp true [7,25,31] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1287,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1287,Z1287⟩,⟨Z2201,(zp false [3,9,54] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R u30 Z677 30),(zp true [11,35,59] [] 0 0 (by decide)),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1474 30),(zp false [5,51] [46] 0 1 (by decide)),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2328 109),(zp false [5,20,33] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 17 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z823,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R (R u30 Z1545 30) u62 62),(zp false [6,51] [40] 1 0 (by decide)),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨Z2435,(zp false [5,53,57] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z174,(zb 44 0 (by decide)),Z174,Z174⟩,⟨Z1009,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1869,(zp false [18,23] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z343 87),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u95 (R u87 Z1179 87) 95),(zp true [26,28,31] [] 0 0 (by decide)),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2050,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2050,Z2050⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1324 30),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 23 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨(R u95 Z1614 95),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk113.1.1.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z194,(zb 51 5 (by decide)),Z194,Z194⟩,⟨(R Z1063 u23 23),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk109.1.1.2.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2677 u120 120),(zp false [20,53,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1201,Z1201⟩,⟨Z2076,(zp false [39,54] [46] 0 1 (by decide)),Z2076,Z2076⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z559,(zp true [11,19,28] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R Z1386 u31 31),(zp false [3,39] [46] 0 0 (by decide)),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 28 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z957 u23 23),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1731,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z261,(m.conC 0 (by decide)),Z261,Z261⟩,⟨(R u30 Z1100 30),(zp true [21,26,59] [] 0 0 (by decide)),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1967,(zp false [23,24] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2731,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z397,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z397,Z397⟩,⟨Z1244,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1244,Z1244⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1428,(zp false [5,18] [46] 0 1 (by decide)),Z1428,Z1428⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(zp true [14,31,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,(zp true [25,26,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1993,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1993,Z1993⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z475,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨Z1302,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨Z2205,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1506 95),(zp false [5,57] [40] 1 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z827 u78 78),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 Z1602 95),(zp false [6,54] [40] 1 0 (by decide)),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R Z2482 u128 128),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z178,(zb 47 0 (by decide)),Z178,Z178⟩,⟨Z1019,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1019,Z1019⟩,⟨Z1880,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1880,Z1880⟩,⟨(R u56 Z2646 56),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z353,(zp true [31,37] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u95 (R u87 Z1183 87) 95),(zp true [26,28,47] [] 0 0 (by decide)),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2056,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2056,Z2056⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩,⟨⟨Z512,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1342,(zp false [3,18] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z920,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z920,Z920⟩,⟨(R u95 Z1621 95),(zp false [9,51] [40] 1 0 (by decide)),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1068 u23 23),(zp true [19,41,59] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z381,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z381,Z381⟩,⟨(R u56 Z1220 56),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2082,(zp false [51,54] [40] 1 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,(zp false [3,53] [46] 0 1 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 29 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z962 u23 23),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1756,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1756,Z1756⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z268,(zb 62 1 (by decide)),Z268,Z268⟩,⟨(R u30 Z1106 30),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1975,(zp false [23,33] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2770,(zp false [51,54,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,19,47] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1266,(zp true [35,37,38] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1432,(zp false [5,23] [46] 0 1 (by decide)),Z1432,Z1432⟩,⟨bk109.2.1.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z997,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2574,(zp false [17,20,39] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1134,(zp true [25,31,37] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z2017,(zp false [24,51] [40] 1 0 (by decide)),Z2017,Z2017⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z483,(zp true [7,31,35] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1307,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u95 Z753 95),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u30 Z1521 30),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨bk109.2.2.1.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R Z2486 u128 128),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z185,(m.conC 10 (by decide)),Z185,Z185⟩,⟨Z1031,(zp true [19,28,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1886,(zp false [18,39] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2663,(zp false [20,23,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z359,(zp true [35,41] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R u95 (R u87 Z1188 87) 95),(zp true [26,31,59] [] 0 0 (by decide)),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u56 Z2061 56),(zp false [33,53] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1355 u92 92) u94 94),(zp false [3,23] [46] 0 1 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z926,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R u64 (R u30 Z1640 30) 64),(zp false [9,54] [40] 1 0 (by decide)),(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 57 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1077,(zp true [19,59,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1955,(zp false [20,39] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z388,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z388,Z388⟩,⟨(R u87 Z1229 87),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2090,(zp false [53,54] [46] 0 1 (by decide)),Z2090,Z2090⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1420,(zp false [5,6] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z979 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1774,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z276,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z276,Z276⟩,⟨Z1111,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z1985,(zp false [23,51] [40] 1 0 (by decide)),Z1985,Z1985⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,21,25] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1279,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2175,(zp false [3,9,33] [] 0 0 (by decide)),Z2175,Z2175⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,31,41] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1438,(zp false [5,33] [40] 1 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 5 (by decide)),Z159,Z159⟩,⟨Z1001,(zp true [19,21,28] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1841,(zp false [17,51] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z307,(zp true [19,31] [32] 0 1 (by decide)),Z307,Z307⟩,⟨(R Z1143 u94 94),(zp true [25,35,59] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,(zp false [24,54] [46] 0 1 (by decide)),Z2032,Z2032⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨Z489,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨(R u30 Z1312 30),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z809,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨(R u30 Z1530 30),(zp false [6,20] [40] 1 0 (by decide)),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z820,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R (R u30 Z1541 30) u62 62),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z164,(zb 41 5 (by decide)),Z164,Z164⟩,⟨Z1006,(zp true [19,25,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1859,(zp false [18,20] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z2047,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2047,Z2047⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨Z505,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨(R u30 Z1320 30),(zp false [3,6] [40] 1 0 (by decide)),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u95 Z1611 95),(zp false [9,23] [40] 1 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 51 1 (by decide)),Z190,Z190⟩,⟨(R Z1041 u92 92),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk45.1.1.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2674,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z369,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨(R u87 Z1193 87),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,(zp false [39,53] [40] 1 0 (by decide)),Z2067,Z2067⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1364,(zp false [3,33] [40] 1 0 (by decide)),Z1364,Z1364⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 27 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z933,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z933,Z933⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z244,(zb 57 5 (by decide)),Z244,Z244⟩,⟨(R u30 Z1097 30),(zp true [21,26,28] [] 0 0 (by decide)),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1964,(zp false [20,54] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z394,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1238,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1238,Z1238⟩,⟨(R Z2101 u120 120),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z613,(zp true [11,26,28] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1425,(zp false [5,17] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z990,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨Z1781,(zp false [17,18] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z289,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z289,Z289⟩,⟨Z1122,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨Z1990,(zp false [23,54] [46] 0 1 (by decide)),Z1990,Z1990⟩,(R u56 (zu 54 0 [55,52,62] (by decide)) 56)⟩,⟨⟨Z466,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z466,Z466⟩,⟨Z1290,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1290,Z1290⟩,⟨Z2202,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u30 Z688 30),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1475 30),(zp false [5,53] [40] 1 0 (by decide)),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2329,(zp false [5,20,39] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z824 u78 78),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1599 95),(zp false [6,51] [46] 0 1 (by decide)),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z175,(zb 44 1 (by decide)),Z175,Z175⟩,⟨Z1015,(zp true [19,26,28] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨Z1875,(zp false [18,24] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2626,(zp false [17,51,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z344,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z344,Z344⟩,⟨(R u87 Z1180 87),(zp true [26,28,35] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2052 56),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩,⟨⟨Z509,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z509,Z509⟩,⟨(R u30 Z1325 30),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64)⟩⟩,⟨⟨⟨Z35,(zb 23 1 (by decide)),Z35,Z35⟩,⟨Z906,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1064 u23 23),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨bk109.1.1.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2679 u120 120),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [41,62] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),(zp true [28,31,37] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2077,(zp false [39,57] [40] 1 0 (by decide)),Z2077,Z2077⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z565,(zp true [11,19,31] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u95 Z1397 95),(zp false [3,39] [46] 0 1 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z958 u23 23),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1742,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z262,(m.conC 1 (by decide)),Z262,Z262⟩,⟨(R u30 Z1103 30),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1969,(zp false [23,24] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨Z2734,(zp false [33,53,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z398,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z398,Z398⟩,⟨(R Z1253 u120 120),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,5,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z617 u92 92),(zp true [11,28,31] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1429,(zp false [5,20] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 36 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z994,(zp true [14,31,38] [] 0 0 (by decide)),Z994,Z994⟩,⟨bk43.1.1.2.2.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z296,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z296,Z296⟩,⟨Z1128,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z1994,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z1994,Z1994⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨Z477,(zp true [7,28,31] [] 0 0 (by decide)),Z477,Z477⟩,⟨Z1304,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨Z2206,(zp false [3,17,18] [] 0 0 (by decide)),Z2206,Z2206⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1507 95),(zp false [5,57] [46] 0 1 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk45.2.1.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z829 u78 78),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 (R u87 Z1603 87) 95),(zp false [6,54] [46] 0 1 (by decide)),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨Z2483,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2483,Z2483⟩⟩,⟨⟨Z181,(zb 47 1 (by decide)),Z181,Z181⟩,⟨Z1025,(zp true [19,28,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1882,(zp false [18,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2647 56),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z354,(zp true [31,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u87 Z1184 87),(zp true [26,28,59] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2057 56),(zp false [33,39] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1343,(zp false [3,20] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 24 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z922,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1625,(zp false [9,51] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,53,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 53 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u87 Z1070 87),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1949,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1949,Z1949⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z383,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z383,Z383⟩,⟨(R u56 Z1221 56),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2084,(zp false [51,54] [46] 0 1 (by decide)),Z2084,Z2084⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [11,19,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1417,(zp false [3,54] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 29 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z967 87),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1768,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z270,(zb 62 3 (by decide)),Z270,Z270⟩,⟨Z1107,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨Z1981,(zp false [23,33] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2779,(zp false [53,54,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z429,(zp true [7,19,59] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1275,(zp true [35,37,47] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2155,(zp false [3,6,23] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1433,(zp false [5,24] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 38 0 (by decide)),Z139,Z139⟩,⟨Z998,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2575,(zp false [17,20,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z300,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨Z1137,(zp true [25,31,41] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z2018,(zp false [24,51] [46] 0 1 (by decide)),Z2018,Z2018⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Z484,(zp true [7,31,37] [] 0 0 (by decide)),Z484,Z484⟩,⟨(R u30 Z1308 30),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u95 Z756 95),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u30 Z1522 30),(zp false [6,17] [40] 1 0 (by decide)),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨bk109.2.1.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 19 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u95 (R u87 Z1607 87) 95),(zp false [9,17] [40] 1 0 (by decide)),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z186,(zb 48 0 (by decide)),Z186,Z186⟩,⟨(R Z1036 u92 92),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1887,(zp false [18,51] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨Z2664,(zp false [20,23,51] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z360,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z360,Z360⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2062,(zp false [33,54] [40] 1 0 (by decide)),Z2062,Z2062⟩,bk49.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1356 u92 92) u94 94),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z927,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨(R u64 Z1643 64),(zp false [9,57] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 57 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1084 87),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1956,(zp false [20,51] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z390,(zp true [7,11,59] [] 0 0 (by decide)),Z390,Z390⟩,⟨(R u87 Z1230 87),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,(zp false [53,57] [40] 1 0 (by decide)),Z2093,Z2093⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z592,(zp true [11,25,26] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1421,(zp false [5,9] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z980 87),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1775,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z277,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z277,Z277⟩,⟨(R u30 Z1112 30),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1986,(zp false [23,51] [46] 0 1 (by decide)),Z1986,Z1986⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [7,21,37] [] 0 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1281,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨Z2176,(zp false [3,9,39] [] 0 0 (by decide)),Z2176,Z2176⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,31,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1439,(zp false [5,33] [46] 0 1 (by decide)),Z1439,Z1439⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 41 0 (by decide)),Z160,Z160⟩,⟨Z1002,(zp true [19,21,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1850,(zp false [17,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z309,(zp true [19,62] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R Z1145 u94 94),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2041,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩,⟨⟨Z495,(zp true [7,35,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u30 Z1313 30),(zp false [23] [40,46] 0 1 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.2.2.1⟩,⟨⟨Z810,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R u30 Z1531 30),(zp false [6,23] [40] 1 0 (by decide)),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z821,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨(R (R u30 Z1542 30) u62 62),(zp false [6,33] [40] 1 0 (by decide)),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,51,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z165,(zb 42 0 (by decide)),Z165,Z165⟩,⟨Z1007,(zp true [19,25,35] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1862,(zp false [18,20] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z341,(zp true [26,31] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R u87 Z1177 87),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2048,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2048,Z2048⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,(zp false [3,6] [46] 0 1 (by decide)),Z1321,Z1321⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 20 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z883,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z883,Z883⟩,⟨(R u95 (R u87 Z1612 87) 95),(zp false [9,23] [46] 0 1 (by decide)),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z192,(zb 51 3 (by decide)),Z192,Z192⟩,⟨Z1042,(zp true [19,35,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1913,(zp false [18,54] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R Z2675 u120 120),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z372,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z372,Z372⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u56 Z2068 56),(zp false [39,53] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,19,25] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1383 u31 31),(zp false [3,39] [40] 0 0 (by decide)),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 27 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z934,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u113 Z2521 113),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,(m.conC 2 (by decide)),Z247,Z247⟩,⟨Z1098,(zp true [21,26,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1965,(zp false [20,54] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z395,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1239,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1239,Z1239⟩,⟨Z2102,(zp false [3,5,17] [] 0 0 (by decide)),Z2102,Z2102⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z614 u92 92),(zp true [11,26,31] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1426,(zp false [5,17] [46] 0 1 (by decide)),Z1426,Z1426⟩,⟨(R u45 Z2312 45),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z991,(zp true [14,28,31] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1782,(zp false [17,18] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z292,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z292,Z292⟩,⟨Z1124,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1124,Z1124⟩,⟨Z1991,(zp false [23,57] [40] 1 0 (by decide)),Z1991,Z1991⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨Z471,(zp true [7,25,62] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1293,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1293,Z1293⟩,⟨Z2203,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(zp true [11,35,62] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1492 u31 31),(zp false [5,54] [40] 1 0 (by decide)),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 (R u87 Z1600 87) 95),(zp false [6,53] [40] 1 0 (by decide)),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨Z2476,(zp false [6,17,53] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z176,(zb 44 2 (by decide)),Z176,Z176⟩,⟨Z1016,(zp true [19,26,31] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1876,(zp false [18,24] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2628,(zp false [17,51,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1181 87),(zp true [26,28,37] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2053,Z2053⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1326 30),(zp false [3,17] [46] 0 1 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z907,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u95 (R u87 Z1616 87) 95),(zp false [9,33] [40] 1 0 (by decide)),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [19,38,47] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2680 u120 120),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1218,(zp true [28,31,38] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2079,(zp false [51,53] [40] 1 0 (by decide)),Z2079,Z2079⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z579,(zp true [11,19,41] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R Z1410 u92 92),(zp false [3,51] [46] 0 1 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 29 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z959 u23 23),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1754,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(m.conC 7 (by decide)),Z263,Z263⟩,⟨(R u30 Z1104 30),(zp true [21,28,31] [] 0 0 (by decide)),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1972,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1972,Z1972⟩,⟨(R u56 Z2750 56),(zp false [51,53,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z399,(zp true [7,19,35] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1254,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z618,(zp true [11,28,35] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1430,(zp false [5,20] [46] 0 1 (by decide)),Z1430,Z1430⟩,⟨bk109.2.1.1.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z995,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,(zp true [25,28,31] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1995,(zp false [24,33] [40] 1 0 (by decide)),Z1995,Z1995⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨Z478,(zp true [7,28,37] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1305,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1305,Z1305⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1517 u94 94),(zp false [6,9] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1604 95),(zp false [6,57] [40] 1 0 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R Z2484 u128 128),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z182,(zb 47 2 (by decide)),Z182,Z182⟩,⟨Z1027,(zp true [19,28,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1884,(zp false [18,33] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2652,(zp false [18,51,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z356,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z356,Z356⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2058,(zp false [33,51] [40] 1 0 (by decide)),Z2058,Z2058⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1353,(zp false [3,20] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(zp false [3,33,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 24 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z923,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨(R u30 Z1636 30),(zp false [9,53] [40] 1 0 (by decide)),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1071 87),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,(zp false [20,33] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨bk49.2.2.1.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z384,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z384,Z384⟩,⟨(R Z1222 u23 23),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2086,(zp false [51,57] [40] 1 0 (by decide)),Z2086,Z2086⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [11,21,41] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1418,(zp false [3,54] [46] 0 1 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,9,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z87,(m.conC 5 (by decide)),Z87,Z87⟩,⟨(R u87 Z968 87),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1770,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z272,(zb 62 4 (by decide)),Z272,Z272⟩,⟨(R u30 Z1109 30),(zp true [21,37,41] [] 0 0 (by decide)),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1982,(zp false [23,39] [40] 1 0 (by decide)),Z1982,Z1982⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1276,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨Z2170,(zp false [3,6,39] [] 0 0 (by decide)),Z2170,Z2170⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [11,31,37] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1434,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1434,Z1434⟩,⟨bk109.2.1.1.1.2,(zp false [5,17,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 2 (by decide)),Z141,Z141⟩,⟨Z999,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨Z1833,(zp false [17,33] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z302,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z302,Z302⟩,⟨Z1140,(zp true [25,31,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2020,(zp false [24,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩,⟨⟨Z485,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1309,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1309,Z1309⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u95 Z758 95),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u30 Z1525 30),(zp false [6,17] [46] 0 1 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk109.2.1.2.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u95 Z1608 95),(zp false [9,18] [40] 1 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk49.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 48 2 (by decide)),Z187,Z187⟩,⟨(R Z1037 u92 92),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1888,(zp false [18,51] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨Z2668,(zp false [20,23,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z363,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z363,Z363⟩,⟨(R u87 Z1190 87),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),(zp false [33,57] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,bk49.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,14,19] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1359 u92 92) u94 94),(zp false [3,24] [46] 0 1 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.2.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z930,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨(R u95 Z1659 95),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1093,(zp true [21,25,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1959,(zp false [20,51] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(zp false [23,51,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z391,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z391,Z391⟩,⟨(R u87 Z1232 87),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2098 u120 120),(zp false [53,57] [46] 0 1 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z593,(zp true [11,25,31] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1422,(zp false [5,9] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 33 2 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨(R u87 Z981 87),(zp true [14,21,47] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1778,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z283,(zp true [7,31] [32] 0 1 (by decide)),Z283,Z283⟩,⟨(R u30 Z1113 30),(zp true [21,41,47] [] 0 0 (by decide)),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1987,(zp false [23,53] [40] 1 0 (by decide)),Z1987,Z1987⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1283,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨Z2177,(zp false [3,9,51] [] 0 0 (by decide)),Z2177,Z2177⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1466,(zp false [5,39] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 41 1 (by decide)),Z161,Z161⟩,⟨Z1003,(zp true [19,21,37] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1853,(zp false [17,53] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1146 u94 94),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2043,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),Z2043,Z2043⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨Z499,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨(R u30 Z1314 30),(zp false [23] [40,46] 1 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,18,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z811,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u30 Z1533 30),(zp false [6,23] [46] 0 1 (by decide)),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
