import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 93469628776486) (lf 57349)) (node (lf 8486322021408760414342) (lf 1080987063388209187) (lf 8707718987882426777656) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 9371900847131911159852) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3342703) (lf 17181474884) (lf 110511187370119)) (node (lf 33538393350181) (lf 7822284257551779889168) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 8855446067257749012544) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 819744752580083736) (lf 8781587017975575740452) (lf 1187857)) (node (lf 35737416605713) (lf 8265042148516679974936) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412305) (lf 950363984509779982) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 7231952416195958210572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 1144021519279570988) (lf 8781505956480817807402) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 9372026940224896368670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826967) (lf 950367285326413872) (lf 1826967) (lf 1826967)) (node (lf 1711434936395595868) (lf 103364025614356) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1597587) (lf 3522869) (lf 127554758180906) (lf 1597587)) (node (lf 57728185999397) (lf 7822104113566684741648) (lf 8560172059089269456956) (lf 57728185999397)) (node (lf 1441187619047669808) (lf 1144019866924613678) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3539325) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 95119232770189) (lf 9371954874934276915216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9372026966613175435342) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724190736521) (lf 878296495940796446) (lf 8781442903887011250214) (lf 79724190736521)) (node (lf 864788446778294416) (lf 7379454321087469649950) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178595473) (lf 14966734898) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 8707800028486463782924) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850651272) (lf 900827140072210486) (lf 6936804530807277813808) (lf 972878684850651272)) (node (lf 35737953443865) (lf 1144006672784932904) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 1099000916571226162) (lf 15101272265) (lf 15101272265)) (node (lf 140204310388927) (lf 1153011674492731412) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 103366038880306) (lf 10000375941)) (node (lf 97318121808009) (lf 756683905322778640) (lf 1153049061915164752) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 7600923349557583544374) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927719) (lf 6936768480020026228744) (lf 7449927719) (lf 7449927719))) (node (node (lf 1206988890464952324) (lf 774708755769425936) (lf 6936768495413189017636) (lf 1206988890464952324)) (node (lf 8707709974640019669132) (lf 774702701878804504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 1004406080123928584) (lf 15906414733) (lf 15906414733)) (node (lf 140203773452495) (lf 6494001588452941152268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 1153025969352065062) (lf 10134659219)) (node (lf 4094058533) (lf 900806791724908574) (lf 4094058533) (lf 4094058533)) (node (lf 1728659) (lf 1004393987374891044) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 130851414065166) (lf 2023607) (lf 2023607))) (node (node (lf 122058542669974) (lf 954868685058244672) (lf 8707746005082144538672) (lf 122058542669974)) (node (lf 16845873323) (lf 9372026945722454507560) (lf 16845873323) (lf 16845873323)) (node (lf 2056403) (lf 1062972120223285308) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 8707664924895688933396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 17181376568) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 864770297587679248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369674949) (lf 9371900852629469298742) (lf 15369674949) (lf 15369674949)) (node (lf 15638257865) (lf 1153024867827154952) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789794823) (lf 954870333050617872) (lf 8560118002699601379364) (lf 43432789794823)) (node (lf 61026049777679) (lf 1143997876691910680) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 950360685840629772) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 6567833600744187363340) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691192343) (lf 864785697394393132) (lf 8707664936990316838954) (lf 3691192343)) (node (lf 11363716799950966112276) (lf 8855301933377975222302) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 729111) (lf 1099000915631702052) (lf 729111) (lf 729111)) (node (lf 17248886969) (lf 1153018271159943182) (lf 17248886969) (lf 17248886969))) (node (node (lf 125905692598437) (lf 954876383787122766) (lf 1153024870645727282) (lf 125905692598437)) (node (lf 1548461) (lf 7600923344060025405484) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 76974940848136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440913) (lf 1153051256911921172) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 103365233573926) (lf 1138821)) (node (lf 31338833174565) (lf 1144037461594194016) (lf 1153029269094957112) (lf 31338833174565)) (node (lf 17114325151) (lf 864791188308672558) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 97865662087176) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3482023) (lf 17181573200) (lf 92919001325701)) (node (lf 59927477755949) (lf 7600959357463881646096) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614661) (lf 8265069196502723313736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 91268860657676) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 900827138058944536) (lf 8781713118765142343716) (lf 26939175854089)) (node (lf 62126769446953) (lf 8855364980474223640600) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 950356288330924052) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057660081) (lf 1153022669072302092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560971784) (lf 107215269134382) (lf 8707800044979138199594) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 7379472340983537303592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 1044957720908464176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020074998952721350716) (lf 129752305074196) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 97868346441776) (lf 1409359877)) (node (lf 57727649128457) (lf 6198817656675055681552) (lf 8707800054874742849596) (lf 57727649128457)) (node (lf 141300197744829) (lf 1080973869248479278) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906709733) (lf 9002749773083725561864) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3441023) (lf 6494019616045590200356) (lf 11476770955)) (node (lf 103915728511141) (lf 7084261376612771282968) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772278987) (lf 9372026976508780085344) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 6493992581253686394892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 878301993499017246) (lf 6936804525309719674918) (lf 114908697059465)) (node (lf 1080969475564830864) (lf 9371702681051725103134) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16175079633) (lf 14966816828) (lf 16175079633) (lf 16175079633)) (node (lf 958579) (lf 1153051256375050252) (lf 958579) (lf 958579))) (node (node (lf 12617678988) (lf 1008906378532012067) (lf 8707691961886615994416) (lf 12617678988)) (node (lf 101717107875993) (lf 9371765736944066543656) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564270233) (lf 950363987328352312) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 6789167512429386874900) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 127555295051826) (lf 13221666949)) (node (lf 128104447385737) (lf 8855193839290336739344) (lf 1153052362329145452) (lf 128104447385737)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1153018270757289992) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155211) (lf 107212047761424) (lf 8707655926492527198244) (lf 1155211)) (node (lf 34637904994343) (lf 7600833261072361553944) (lf 34637904994343) (lf 34637904994343)) (node (lf 129755929673868) (lf 140751649439752) (lf 129755929673868) (lf 129755929673868)) (node (lf 1144046262788374734) (lf 8707610877302113878028) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1220629) (lf 878296496611885096) (lf 1153051258119880742) (lf 1220629)) (node (lf 7852154917) (lf 1144001175226794014) (lf 7852154917) (lf 7852154917)) (node (lf 102762089264516544363790356) (lf 1004400584444756004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 6494001589552452780046) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 1080969474624847936) (lf 8707908134668730171440) (lf 319523)) (node (lf 16845791403) (lf 954857684640055340) (lf 16845791403) (lf 16845791403)) (node (lf 794717) (lf 1062972120357503038) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 7674674278363839266836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 127555966140476) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 1008885487811018768) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302198343) (lf 7600959383852160712768) (lf 5302198343) (lf 5302198343)) (node (lf 15638241481) (lf 1153049057083326472) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431691) (lf 1080943082922598416) (lf 7674692301558441803812) (lf 113809185431691)) (node (lf 35737416622125) (lf 7822239225953552613400) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532717199) (lf 950363984375562252) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312604388730732592) (lf 7231916387398939181068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893319) (lf 927836092177694764) (lf 7231952432688632627242) (lf 10268893319)) (node (lf 34638441930791) (lf 8265042151815214858270) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 1153056760913395896) (lf 7231970431693979353102) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1026913085091496068) (lf 1080977167783411779) (lf 1153035865762168882) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 9371810775139363586092) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 6789032397843495747592) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375385) (lf 96768029491236) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 134151559610406) (lf 1138823)) (node (lf 26940786663433) (lf 5829855753602429288464) (lf 1153051259327840312) (lf 26940786663433)) (node (lf 35738356260921) (lf 1008906378532012078) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 127552476479496) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3187075) (lf 130857722298476) (lf 110512261177481)) (node (lf 59926403915789) (lf 9371846788543219826704) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 8855392028460266979400) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 1008895936929988632) (lf 1153055656032239652) (lf 44531361882121)) (node (lf 97318390276241) (lf 9371900836136794882072) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206735) (lf 14161313828) (lf 15101206735) (lf 15101206735)) (node (lf 141303419117745) (lf 8560136003903971360780) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715094446217) (lf 123156241842222) (lf 9003074050948594499626) (lf 101715094446217)) (node (lf 3825655849) (lf 8855211866882985787432) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1098994319367241776) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902529118) (lf 6493992585651732906004) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 107763951239216) (lf 4630618117)) (node (lf 101716168335525) (lf 7084261372214724771856) (lf 1153051259596275772) (lf 101716168335525)) (node (lf 106115557171377) (lf 1144027563506122798) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 89619861889040) (lf 7010528450110397169700) (lf 13624500363)) (node (lf 130304812916909) (lf 8855148807692109463576) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513099) (lf 14161084424) (lf 15906513099) (lf 15906513099)) (node (lf 69826438094895) (lf 7010501415318493364236) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559501) (lf 900827138461597726) (lf 8707691956389057855526) (lf 114910844559501)) (node (lf 7717969971) (lf 7379472335485979164702) (lf 7717969971) (lf 7717969971)) (node (lf 123709085524113) (lf 15839420524) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 91268994875406) (lf 16443547861) (lf 16443547861))) (node (node (lf 12617678988) (lf 1080963977066709046) (lf 8560136023695180660784) (lf 12617678988)) (node (lf 12953526425) (lf 8855301938875533361192) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 1099000916973879352) (lf 761883) (lf 761883)) (node (lf 17249067201) (lf 6567833605142233874452) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 17181327410) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 7084324422609508073488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940559313576148996) (lf 8855337975369133785142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 8707691939896383438856) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11611021453) (lf 878301992559493136) (lf 6936777502612443775012) (lf 11611021453)) (node (lf 34637770743847) (lf 9371720692151699734552) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 14966423564) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 6936741460621285212172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408787) (lf 1008898686447255592) (lf 7010555475006696325162) (lf 14295408787)) (node (lf 7852236857) (lf 7822239229252087496734) (lf 7852236857) (lf 7852236857)) (node (lf 119311307415701) (lf 1004406082002976804) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001705) (lf 8781397854696597929998) (lf 17249001705) (lf 17249001705))) (node (node (lf 1400995) (lf 927851485340483656) (lf 1153055656837546032) (lf 1400995)) (node (lf 137451571396778) (lf 7084369473998944649260) (lf 137451571396778) (lf 137451571396778)) (node (lf 1040479) (lf 1098994320709419076) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 9002857866071852417044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 17181409340) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 7379517363785671557136) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 9371846814931498893376) (lf 15503843527) (lf 15503843527)) (node (lf 16175145129) (lf 6936615359831718608908) (lf 16175145129) (lf 16175145129))) (node (node (lf 113810124955787) (lf 1143993478645571600) (lf 1153024869706203172) (lf 113810124955787)) (node (lf 26941189333009) (lf 7379562404179991855128) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125297806) (lf 1044951121422778380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107185) (lf 8781442889593360089100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 9002839863767970807850) (lf 10671546503)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 1004406082405629994) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 8707718964792682594318) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 1008922871206674467) (lf 1153051258925187122) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 8855337969871575646252) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668560) (lf 1152998479547695112) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522841) (lf 104464611000356) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 101166478721066) (lf 1204363)) (node (lf 31339370061861) (lf 6715299469142098378768) (lf 8781505966376422457404) (lf 31339370061861)) (node (lf 11806208975238779568176) (lf 927847081589604398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 17180983304) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 6272640672762163413028) (lf 7379454313395251101828)) (node (lf 97318390292645) (lf 8265096187314162008080) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 9372026963314640552008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177963) (lf 114358605185036) (lf 16175177963) (lf 16175177963))) (node (node (lf 82209907429028706310520840) (lf 1144003925751349272) (lf 6936768496512700645414) (lf 82209907429028706310520840)) (node (lf 106114751733905) (lf 6346436652957855711262) (lf 106114751733905) (lf 106114751733905)) (node (lf 132505178595529) (lf 14966669354) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464106941382832) (lf 8707718963693170966540) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972861642219094152) (lf 139648916504622) (lf 6789203556619568693296) (lf 972861642219094152)) (node (lf 31339772715033) (lf 900812289283047464) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 1004403883919212594) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 7231862348601457147924) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 130853695766576) (lf 9463472261)) (node (lf 128104984289447) (lf 8264852992934283558928) (lf 1153051259730493502) (lf 128104984289447)) (node (lf 869299194305118384) (lf 1080987063388209198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 6936741458422261956616) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206973497100812292) (lf 734173610343907344) (lf 9002776810074652622884) (lf 1206973497100812292)) (node (lf 6936768500368374268044) (lf 7084306412609045069848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906463885) (lf 1004393985495842824) (lf 15906463885) (lf 15906463885)) (node (lf 140203907735783) (lf 8707601870102859120652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638247921714299016) (lf 954870333990141982) (lf 9002857875967457067046) (lf 7674638247921714299016)) (node (lf 4094107699) (lf 8855211861385427648542) (lf 4094107699) (lf 4094107699)) (node (lf 680003) (lf 16376389748) (lf 680003) (lf 680003)) (node (lf 8523800631) (lf 103363622961166) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399822) (lf 900825489529700416) (lf 1153024870511509552) (lf 10551960982613777399822)) (node (lf 12819341483) (lf 8855392010868080934952) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 1004410481660166204) (lf 1007643) (lf 1007643)) (node (lf 17248821441) (lf 1153018271562596372) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 114361557975096) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 8264916043329066860560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15369576645) (lf 8855364996966898057270) (lf 15369576645) (lf 15369576645)) (node (lf 13282128667113555558440) (lf 7674692286165279014920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 900799095143686160) (lf 1153019372147982372) (lf 25840603766799)) (node (lf 61027123585067) (lf 927825091356901400) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 1004396184787566604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 8560054939110678544396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408773) (lf 107213926809644) (lf 8707655929791062081578) (lf 14295408773)) (node (lf 4093943829) (lf 7379562407478526738462) (lf 4093943829) (lf 4093943829)) (node (lf 1098997070630109332) (lf 1062965521542905892) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985273) (lf 8781415869095107444750) (lf 17248985273) (lf 17248985273))) (node (node (lf 3020201989) (lf 1008916280780783688) (lf 8707691962986127622194) (lf 3020201989)) (node (lf 532541) (lf 8264961094718503436332) (lf 532541) (lf 532541)) (node (lf 2089183) (lf 1099008065611399276) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 1153035863748902932) (lf 3293455) (lf 3293455)))) (node (node (node (lf 84122371432583) (lf 3178857) (lf 114362363281476) (lf 84122371432583)) (node (lf 59926403964965) (lf 8855256889685120040976) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 9371873836529263165504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 927820697673220230) (lf 774708756306296856) (lf 1153025969217847332) (lf 927820697673220230)) (node (lf 62125695688721) (lf 8855301930079440338968) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 140752454778892) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 8707664920497642422284) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 8707709972986590625834) (lf 1253401)) (node (lf 105015777091751) (lf 8855392005370522796062) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635)) (node (lf 2089211) (lf 93468420816916) (lf 2089211) (lf 2089211))) (node (node (lf 127005875298439) (lf 1080980466318344227) (lf 8781496956978144444472) (lf 127005875298439)) (node (lf 69823216607263) (lf 8855364991469339918380) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 6051198663690790535176) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 129753378816036) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 96768163708966) (lf 90117)) (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 9002866893062316474424) (lf 1035927981061849222)) (node (lf 140200686117047) (lf 8855446056262632734764) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 3375473) (lf 127557308317776) (lf 110512261111943)) (node (lf 26941055082509) (lf 8265006115321614434320) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 9371954901322555981888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 9002677717688710758412) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 878301993096364056) (lf 1153035864822644772) (lf 9346855575561)) (node (lf 62126769446957) (lf 8855337958876459368472) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434513) (lf 14161182740) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 8560117989505461846028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988180) (lf 100066497314862) (lf 1153025969620500522) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 774711497971826728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 950373882396278832) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595836) (lf 107762072190996) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 129753781469226) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8264825971336519286800) (lf 8781532987974186729532) (lf 57727112224777)) (node (lf 1441187618913452080) (lf 927851479636181038) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3359103) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 130303739125925) (lf 9372026932528314974224) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695947) (lf 8855446078252865290324) (lf 1695947) (lf 1695947)) (node (lf 1080994218402152620) (lf 17181016076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316511015053) (lf 89620801241118) (lf 9002803832771928522790) (lf 97316511015053)) (node (lf 1080969475564863656) (lf 7822176178857304195102) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101206729) (lf 12348710968) (lf 15101206729) (lf 15101206729)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595987) (lf 927848737836482614) (lf 7010591507102250238000) (lf 2080595987)) (node (lf 106115288719529) (lf 7084369471799921393704) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843417) (lf 140751649783858) (lf 1843417) (lf 1843417)) (node (lf 9445881521099734106334) (lf 8707610881700160389140) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 104465550524466) (lf 11074117765)) (node (lf 128104984289445) (lf 7084306408210998558736) (lf 1153052360450097232) (lf 128104984289445)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 774698305241579536) (lf 7010555471708161441828) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 6715389545532692463640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756332376260) (lf 1044957718224109576) (lf 129756332376260) (lf 129756332376260)) (node (lf 9372026984762366017742) (lf 6789149493632830849036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 8560226090190170095654) (lf 12013707411)) (node (lf 4094058517) (lf 954849988058660894) (lf 4094058517) (lf 4094058517)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 17181032462) (lf 17114783987) (lf 17114783987))) (node (node (lf 122058542669966) (lf 954870336271843392) (lf 8560226095687728234544) (lf 122058542669966)) (node (lf 12819259563) (lf 819749693805674540) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 1098994320172548156) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9002812830075578630164) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 104466221613116) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 900799095143514128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295801989) (lf 8855446061760190873654) (lf 14295801989) (lf 14295801989)) (node (lf 15638257833) (lf 1153025967338799112) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 1008895936393117712) (lf 8707691955289546227748) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 7084369463003828371480) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1004403881369075724) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 6789194529629104635916) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691241495) (lf 864785690951942188) (lf 9002812842170206535722) (lf 3691241495)) (node (lf 11363716799950965997588) (lf 9371810767442782191646) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 778263) (lf 140751649669156) (lf 778263) (lf 778263)) (node (lf 17248755897) (lf 8781451897892126474254) (lf 17248755897) (lf 17248755897))) (node (node (lf 774711505958748292) (lf 1008919577168183374) (lf 8707718984583891894322) (lf 774711505958748292)) (node (lf 12953559213) (lf 7822284272944942678060) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 6124949611188743929864) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 1153055654958497812) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 104464745218086) (lf 1204357)) (node (lf 22542605918217) (lf 1144037463741677664) (lf 8707908139066776682552) (lf 22542605918217)) (node (lf 140200551833759) (lf 900819985864507438) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 101164197019656) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3506545) (lf 129757942218856) (lf 110511187370117)) (node (lf 59926672416781) (lf 7822320286348798918672) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 8855365006862502707272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 93467883945996) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 927848735823216664) (lf 9003074047650059616292) (lf 44531361898505)) (node (lf 62125695639569) (lf 9371873814539030609944) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 950367283447365652) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 7010609501709550452748) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 109964249595950) (lf 8781587021274110623786) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 7600833269868454576168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1062965522348212272) (lf 1777753) (lf 1777753)) (node (lf 1711431637323710524) (lf 134150351650836) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 101166881374256) (lf 4630585349)) (node (lf 57728185999369) (lf 6346391609265000529936) (lf 8781587031169715273788) (lf 57728185999369)) (node (lf 106115691389105) (lf 1144024264971190318) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 1153011673687425032) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3473791) (lf 6567806592340562624548) (lf 13624254603)) (node (lf 97318390243469) (lf 7379409281792660979736) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 950336496316022792) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 6567779557548658819084) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114910844559503) (lf 864780749256523806) (lf 7010591501604692099110) (lf 114910844559503)) (node (lf 8855301943827363070096) (lf 774706000413687838) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101206673) (lf 14161674320) (lf 15101206673) (lf 15101206673)) (node (lf 958565) (lf 1153052355886694412) (lf 958565) (lf 958565))) (node (node (lf 1212556) (lf 1008906383028650038) (lf 9002839867066505691184) (lf 1212556)) (node (lf 12416639145) (lf 7379562412976084877352) (lf 12416639145) (lf 12416639145)) (node (lf 1777817) (lf 1004407182856798264) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 8707628896098669903892) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 129754318340146) (lf 13221798021)) (node (lf 101716705222793) (lf 9371702673355143708688) (lf 1153055660864077932) (lf 101716705222793)) (node (lf 1630403) (lf 7600959378354602573878) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8707664918298619166728) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 819734300642795536) (lf 9002803831672416895012) (lf 9731940485)) (node (lf 26941189316623) (lf 7822194189957278826520) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756332327052) (lf 140752454746120) (lf 129756332327052) (lf 129756332327052)) (node (lf 1144046262788341966) (lf 6494019602851450667020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46730922074131) (lf 107213658374184) (lf 6567833617236861780010) (lf 46730922074131)) (node (lf 7852154901) (lf 7084369466302363254814) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 950360687451242532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 6567788565847425204238) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1080971125838446656) (lf 9003056039848619868208) (lf 352291)) (node (lf 104466222563498) (lf 1008900880973807660) (lf 104466222563498) (lf 104466222563498)) (node (lf 761941) (lf 140751649882174) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 129754989428796) (lf 40133852274697)) (node (lf 1417261) (lf 1080943082922688528) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 7822320312737077985344) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 9003074032256896827400) (lf 15638241449) (lf 15638241449))) (node (node (lf 87420906365063) (lf 1080943082922860560) (lf 8707709969688055742500) (lf 87420906365063)) (node (lf 26941189365777) (lf 8264961083723387158552) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532684431) (lf 1004407179904008204) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 7674638245168773726220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 927836086473351212) (lf 7674674290458467172394) (lf 12282175639)) (node (lf 65424633258023) (lf 8855337962174994251806) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1108019664322756792) (lf 8560136005003482988558) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1026915284114751620) (lf 1080977173353726030) (lf 1153049059901898802) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 7600959372857044434988) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 6936606350433440595976) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408153) (lf 97867541135396) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 17181229094) (lf 1204359)) (node (lf 57727649128487) (lf 6198790635077291409424) (lf 1153055657374416952) (lf 57727649128487)) (node (lf 35738356260913) (lf 1080963973643681838) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3219847) (lf 134156257230956) (lf 110512261243017)) (node (lf 59927477723149) (lf 7822347307946563190800) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 9371900862525073948744) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 103363488743436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 1008913529116033048) (lf 6494019617145101828134) (lf 44533509398541)) (node (lf 132503030833321) (lf 8855446045267516456984) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948559) (lf 14966620196) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014896) (lf 8707709956493916209164) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007061) (lf 123158389325870) (lf 1153051258388316202) (lf 119309428007061)) (node (lf 3825655833) (lf 9371720700947792756776) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 140751649767472) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902398014) (lf 6567779561946705330196) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 114361021104176) (lf 2483200005)) (node (lf 92919941079177) (lf 7379409277394614468624) (lf 1153052359107919932) (lf 92919941079177)) (node (lf 141300197728441) (lf 1008922871206674478) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933))) (node (node (lf 909820592747806859) (lf 734170311808974864) (lf 7674611236765148987428) (lf 909820592747806859)) (node (lf 103915460010125) (lf 9371657641756916432920) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027415693) (lf 14966390792) (lf 14027415693) (lf 14027415693)) (node (lf 110620845065368920025317422) (lf 7231862344203410636812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114910844559497) (lf 927831144039825438) (lf 1153022670817132582) (lf 114910844559497)) (node (lf 12282388627) (lf 7600833264370896437278) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 15839518828) (lf 132505178546321) (lf 132505178546321)) (node (lf 134706416615636) (lf 93468018163726) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302559) (lf 1080971125167358006) (lf 8707709976285125509168) (lf 1302559)) (node (lf 12416524441) (lf 9371810772940340330536) (lf 12416524441) (lf 12416524441)) (node (lf 1007699) (lf 950363987596787772) (lf 1007699) (lf 1007699)) (node (lf 141304358772929) (lf 6789194534027151147028) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 103366441533496) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 7379472327789397770256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 9371846809433940754486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 1153022668803866632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155205) (lf 864780748316999696) (lf 7674647265562168016932) (lf 1155205)) (node (lf 25841409253391) (lf 819738698689396760) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 950349690724188172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 7010528436916257636364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876933) (lf 1144006675268616232) (lf 7231916403891613597738) (lf 10268876933)) (node (lf 3825508373) (lf 8264961087021922041886) (lf 3825508373) (lf 3825508373)) (node (lf 134704470204565) (lf 950363985986175012) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 6789167509130851991566) (lf 17249001657) (lf 17249001657))) (node (node (lf 1466531) (lf 954873083104755784) (lf 6936804531906789441586) (lf 1466531)) (node (lf 137451705614506) (lf 7379517379178834346028) (lf 137451705614506) (lf 137451705614506)) (node (lf 778271) (lf 140752455237700) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1153024868632461332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 129755123646526) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 7600878292670588829712) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165191) (lf 7822347334334842257472) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 81373255860236) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 1144021517400522768) (lf 8707718976887310499876) (lf 113810124955783)) (node (lf 62125695688745) (lf 7600923333064909127704) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125265038) (lf 1044957718492545036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363561) (lf 9002803818478277361676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282224791) (lf 1008900885470511148) (lf 1153022671085568042) (lf 12282224791)) (node (lf 101717107957927) (lf 8855364983772758523934) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 140752455024682) (lf 2023641) (lf 2023641)) (node (lf 1040507) (lf 8781505941087655018510) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 1008922875703066708) (lf 1153055656971763762) (lf 88859811120682653817520134)) (node (lf 34638307647519) (lf 9371846803936382615596) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 78074452492296) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 107763145932836) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 103365502009386) (lf 1335435)) (node (lf 26940786647049) (lf 7084234350616960499728) (lf 9002866895261339729980) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 954868679756480558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 6125057697579801018376) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3441021) (lf 6494001601647080685604) (lf 7379454317793297612932)) (node (lf 97318390292621) (lf 8855391997673941401616) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 9371900865823608832078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 127552744914956) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750796) (lf 1144021517937393688) (lf 7674638259462424887334) (lf 10035389090457605750796)) (node (lf 132504104607913) (lf 756691601904173086) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858284177) (lf 14161412144) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 1153025967607234572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878684850667668) (lf 139651063988270) (lf 8707664940288851722288) (lf 972878684850667668)) (node (lf 4362543145) (lf 954855485616799784) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 950367285460631602) (lf 14564368585) (lf 14564368585)) (node (lf 141304358985967) (lf 7674584206371291693076) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 134152230699056) (lf 10000343173)) (node (lf 128105521160359) (lf 8855148803294062952464) (lf 9003074065242245660740) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 1144037459110920238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 8707628889501600137224) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 711647910458277904) (lf 1153014974101405732) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 7379454317788934766616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513093) (lf 950356287525617672) (lf 15906513093) (lf 15906513093)) (node (lf 132507192058063) (lf 9002749775282748817420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936845489248256140) (lf 1008895937332641822) (lf 1153024869840420902) (lf 936845489248256140)) (node (lf 3825623077) (lf 9371720695450234617886) (lf 3825623077) (lf 3825623077)) (node (lf 1745107) (lf 2097363) (lf 1745107) (lf 1745107)) (node (lf 2023667) (lf 104463134605326) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 8707718983484380266544) (lf 10551960982613777367054)) (node (lf 16845889725) (lf 9371900844932887904296) (lf 16845889725) (lf 16845889725)) (node (lf 1827019) (lf 1044951124644003900) (lf 1827019) (lf 1827019)) (node (lf 1157564758318907584) (lf 6789203541226405904404) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 127555697705016) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 8855211853688846254096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490495621) (lf 9371873831031705026614) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960348811304) (lf 8560136001704948105224) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43432789811215) (lf 927820693310562320) (lf 6936804524210208047140) (lf 43432789811215)) (node (lf 61026049810447) (lf 954846689523777560) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 950356287794053132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 8707628891700623392780) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 819749701120606252) (lf 9002803834970951778346) (lf 954846693886673028)) (node (lf 7852236837) (lf 7600923336363444011038) (lf 7852236837) (lf 7852236837)) (node (lf 1098995421161226388) (lf 1062972118612672548) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443580601) (lf 6936768483318561112078) (lf 16443580601) (lf 16443580601))) (node (node (lf 6778363941) (lf 1080973869248479267) (lf 9002839868166017318962) (lf 6778363941)) (node (lf 4362575917) (lf 8855256905078282829868) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 140753327874156) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 1153049057888632852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 129755526299716) (lf 92918464454791)) (node (lf 33538124898317) (lf 9371765723749927010320) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 6567707499954620760076) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394321764490) (lf 878296495538143256) (lf 1153029267752779812) (lf 927828394321764490)) (node (lf 35737416605737) (lf 9371810764144247308312) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 14966439950) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 9002812825677532119052) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759301641) (lf 1080958476085649452) (lf 8781496949281563050026) (lf 31337759301641)) (node (lf 101717107859607) (lf 9371900839435329765406) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 950362887279837232) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 96766955749396) (lf 2056435) (lf 2056435))) (node (node (lf 819747502366670982) (lf 1080980466318344259) (lf 9002857885863061717048) (lf 819747502366670982)) (node (lf 12953575607) (lf 9371873825534146887724) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 6493920521460625080328) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 130852890460196) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 97867675353126) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1080987063388209219) (lf 1153025970560024632) (lf 1384489)) (node (lf 12819292319) (lf 9371954890327439704108) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 93467615510536) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3408241) (lf 129756331606096) (lf 84122371432581)) (node (lf 59926672416805) (lf 8855301925681393827856) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 9372026958916594040896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 1153002877862707212) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 864780748853870616) (lf 8707908128071660404772) (lf 26939175854093)) (node (lf 62125695672337) (lf 9371846792941266337816) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 14966489108) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347153) (lf 8707691942095406694412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84628054252196339615170568) (lf 107214597963822) (lf 8707746001783609655338) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 6715389554328785485864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 1004417077924724784) (lf 1630359) (lf 1630359)) (node (lf 1711434936395464764) (lf 114359142055956) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 1089541) (lf 3424567) (lf 134151828045866) (lf 1089541)) (node (lf 31339370061833) (lf 8855121781696298680336) (lf 1153029269363392572) (lf 31339370061833)) (node (lf 106115691421881) (lf 954873077803057198) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3383707) (lf 8707610890496253411364) (lf 2885804043)) (node (lf 103915460059277) (lf 6346391613663047041048) (lf 103915460059277) (lf 103915460059277)) (node (lf 1925323) (lf 9371954912317672259668) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 107212987285534) (lf 1153018272770555942) (lf 114908697059469)) (node (lf 1080961228892078224) (lf 8264898036627138740254) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948553) (lf 14966784056) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 1153049057351761932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595979) (lf 954863187500105782) (lf 7674674293757002055728) (lf 2080595979)) (node (lf 106115288719513) (lf 7822239234749645635624) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 140752455090226) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099733975230) (lf 6494019607249497178132) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 107764085456946) (lf 13221601413)) (node (lf 101716168319113) (lf 7822176171160722800656) (lf 1153051262549065832) (lf 101716168319113)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 8707655911099364409352) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940491) (lf 878296495001272336) (lf 7674638258362913259556) (lf 9731940491)) (node (lf 26941189349415) (lf 7084324427007554584600) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362766885004) (lf 1062965519663857672) (lf 114362766885004) (lf 114362766885004)) (node (lf 1144046262788374758) (lf 6936723446222775697420) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 1153035864956862502) (lf 12013723795)) (node (lf 7852236851) (lf 1008893184392413214) (lf 7852236851) (lf 7852236851)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 6125057700878335901710) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552427150) (lf 1008911880586788928) (lf 8707800048277673082928) (lf 999903581552427150)) (node (lf 16845889715) (lf 864785690750468140) (lf 16845889715) (lf 16845889715)) (node (lf 137453853360330) (lf 140751649865788) (lf 137453853360330) (lf 137453853360330)) (node (lf 3514795) (lf 1153019371074240532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 107764756545596) (lf 13356032135)) (node (lf 11611234443) (lf 927820693310390288) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 9371954895824997842998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 8560226073697495678984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81605370723237347941498886) (lf 1008885487811190800) (lf 9002839860469435924516) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 7379517368183718068248) (lf 1450033) (lf 1450033)) (node (lf 131405532717255) (lf 950362884863918092) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510795824) (lf 6936768482219049484300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893331) (lf 878307491996762156) (lf 6936804527508742930474) (lf 10268893331)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 140752454975524) (lf 974919) (lf 974919)) (node (lf 1153056760913527000) (lf 6936804512115580141582) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1026915284316102818) (lf 1008919579315667022) (lf 8707746006181656166450) (lf 1026915284316102818)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 6272523563778688778248) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 114360350015526) (lf 1335429)) (node (lf 57727112241189) (lf 1144046257687216240) (lf 1153049060304551992) (lf 57727112241189)) (node (lf 1144019871287656606) (lf 927841584031383598) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925315) (lf 103363220307976) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 3252619) (lf 130857453863016) (lf 92919001391241)) (node (lf 33538124849165) (lf 8265042144118633463824) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 9371873840927309676616) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 96766418878476) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 954852741401444376) (lf 1153051257985663012) (lf 44533509398543)) (node (lf 62126769446929) (lf 8265096191712208519192) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540187664) (lf 1062965520469164052) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314353) (lf 7231970430594467725324) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094462613) (lf 113262784528430) (lf 1153049059365027882) (lf 101715094462613)) (node (lf 1515577) (lf 7822194198753371848744) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1062972119417978928) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 17181081620) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 103365904662576) (lf 1409392645)) (node (lf 89462576903014139050622984) (lf 711647909048991760) (lf 1153049060572987452) (lf 89462576903014139050622984)) (node (lf 141300197744825) (lf 1008919572671741998) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 6494001586253917896712) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3506559) (lf 6789167521225479897124) (lf 11476787339)) (node (lf 130304007577765) (lf 7600770210677578252312) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1004379691844468744) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 6789140486433576091660) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 97316510998665) (lf 878307491057238046) (lf 7674674288259443916838) (lf 97316510998665)) (node (lf 1466419) (lf 6715389548831227346974) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 14966980688) (lf 16174948497) (lf 16174948497)) (node (lf 958549) (lf 6124985643284297842702) (lf 958549) (lf 958549))) (node (node (lf 1540244) (lf 1008906378532118582) (lf 1153022671488221232) (lf 1540244)) (node (lf 12416639129) (lf 7822284270745919422504) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 936849883133509688) (lf 761931) (lf 761931)) (node (lf 17249067249) (lf 9002776801278559600660) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1105927) (lf 3457359) (lf 130853829984306) (lf 1105927)) (node (lf 128105521225897) (lf 774698303832293392) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 7822320307239519846454) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 819744752043212816) (lf 1153018272636338212) (lf 11611021453)) (node (lf 61026184060967) (lf 8264916047727113371672) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 950340894631034892) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 6567806579146423091212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5704458261) (lf 864783498371137576) (lf 6789194546121779052586) (lf 5704458261)) (node (lf 4094107685) (lf 7379517371482252951582) (lf 4094107685) (lf 4094107685)) (node (lf 102762974726246480931749908) (lf 1004403882979688484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 6936723447322287325198) (lf 17249001717) (lf 17249001717))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 9003074054247129382960) (lf 1351843)) (node (lf 137451705696434) (lf 1080958476085477420) (lf 137451705696434) (lf 137451705696434)) (node (lf 794719) (lf 140752455188542) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 9002839851673342902292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 130854501072956) (lf 40134926016521)) (node (lf 26941055131685) (lf 1143993478645399568) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 1153051256106614792) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431687) (lf 1080971122617221136) (lf 8781496945983028166692) (lf 113809185431687)) (node (lf 62125695688749) (lf 8855256894083166552088) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 950367282910494732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363565) (lf 8560081960708442816524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 927848737165393964) (lf 8560118005998136262698) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 9371846796239801221150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 140751649685542) (lf 1777875) (lf 1777875)) (node (lf 1153056760108089528) (lf 8781496933888400261134) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1368103) (lf 1144027565989544014) (lf 8781713126461723738162) (lf 1368103)) (node (lf 35738356146207) (lf 7822320301741961707564) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709958062288) (lf 8559919828922833928200) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424537) (lf 101166076067876) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 96768432144426) (lf 1335431)) (node (lf 57728185999399) (lf 6346364587667236257808) (lf 7231979464182001549372) (lf 57728185999399)) (node (lf 35738356228145) (lf 1144014369366392878) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 130851011411976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 17181802604) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 8265069165716397735952) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769540) (lf 8855446071655795523656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 104463000387596) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 1080953530968047640) (lf 6789167522324991524902) (lf 44533509398537)) (node (lf 106114751766673) (lf 9371954879332323426328) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448465) (lf 14161330214) (lf 14027448465) (lf 14027448465)) (node (lf 8892402629997261095088) (lf 8781496932788888633356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119309428007049) (lf 131952334995502) (lf 1153052357899960362) (lf 119309428007049)) (node (lf 35737953558569) (lf 819747494782418984) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 140752455073840) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544365527102) (lf 6789140490831622602772) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 127555160834096) (lf 4630683653)) (node (lf 101716705222823) (lf 7600770206279531741200) (lf 1153055657642852412) (lf 101716705222823)) (node (lf 141300197728433) (lf 1080980466318344238) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676901) (lf 6494019600652427411464) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 684626312694005776) (lf 8560054952304818077732) (lf 1155085)) (node (lf 130304812884133) (lf 6346436649659320827928) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906463941) (lf 950349690455752712) (lf 15906463941) (lf 15906463941)) (node (lf 140203907735787) (lf 7674584201973245181964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792713258540826760) (lf 927848736225869854) (lf 7010609516003201613862) (lf 792713258540826760)) (node (lf 16308953267) (lf 7822194193255813709854) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609906933904) (lf 15973638254) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 96766553096206) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1144014371850010678) (lf 8781496952580097933360) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 7822320299542938452008) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007691) (lf 1004407183125233724) (lf 1007691) (lf 1007691)) (node (lf 17248952545) (lf 8707655917696434176020) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 104465953177656) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 7600833256674315042832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11953940565910645915652) (lf 7822347328837284118582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 7010609499510527197192) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1417357) (lf 864770297789153296) (lf 8707664933691781955620) (lf 1417357)) (node (lf 61026049810471) (lf 864774695634190360) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 950350790235832332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 7231889365801174908940) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295441557) (lf 1144021519011135528) (lf 7674638261661448142890) (lf 14295441557)) (node (lf 7852204069) (lf 8855256897381701435422) (lf 7852204069) (lf 7852204069)) (node (lf 1098997070630109380) (lf 1004407181514620964) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248985321) (lf 6936741461720796839950) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351717) (lf 954873085252239432) (lf 7010591508201761865778) (lf 1351717)) (node (lf 1548349) (lf 7600878308063751618604) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1062977069569114216) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 1153025968144105492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014209030) (lf 3195235) (lf 134153170223166) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 7822239221555506102288) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 8265069192104676802624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 6051198665889813790732) (lf 15638012073) (lf 15638012073))) (node (node (lf 711647915559436422) (lf 734173610880778264) (lf 8781505953182282924068) (lf 711647915559436422)) (node (lf 35737416622097) (lf 7822284261949826400280) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092016033906830) (lf 1062965519932293132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 1153018271025725452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 7231970447087142141994) (lf 12282159239)) (node (lf 101717107957911) (lf 9371873817837565493278) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 950357389721616432) (lf 1777815) (lf 1777815)) (node (lf 17114816755) (lf 90169885884436) (lf 17114816755) (lf 17114816755))) (node (node (lf 100616656707719) (lf 1008922871206674499) (lf 7010609525898806263864) (lf 100616656707719)) (node (lf 69823216672815) (lf 7822347323339725979692) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 6936615357632695353352) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 114360215797796) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 107763548586026) (lf 1597579)) (node (lf 57727649128485) (lf 7379382255796850196496) (lf 1153025970828460092) (lf 57727649128485)) (node (lf 1441187619047702584) (lf 1008911876090232878) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 6272631650169745866760) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3473789) (lf 6789149506826970382372) (lf 7379454317793767399558)) (node (lf 130304007577771) (lf 9371900831738748370960) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 8855446074954330406990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177957) (lf 129751768203276) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035389090457605750792) (lf 878294296917508126) (lf 8560081975002093977638) (lf 10035389090457605750792)) (node (lf 132503030800529) (lf 6715371534432717832222) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353743) (lf 14966718512) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 8707745985290935238668) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822186296669536392) (lf 864791194952532022) (lf 9002812845468741419056) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 1008898681950552104) (lf 4362543129) (lf 4362543129)) (node (lf 1777877) (lf 1062965522482430002) (lf 1777877) (lf 1777877)) (node (lf 141304358953151) (lf 8707601874500905631764) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 17181311024) (lf 11074084997)) (node (lf 128104447402121) (lf 9371657637358869921808) (lf 1153051260133146692) (lf 128104447402121)) (node (lf 1153027620231151792) (lf 1144046255204073518) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 1153014972222357512) (lf 7449944167) (lf 7449944167))) (node (node (lf 1206988890464952330) (lf 878288798419763216) (lf 6567833613938326896676) (lf 1206988890464952330)) (node (lf 8707655931444491223180) (lf 8264898033328603856920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027366541) (lf 1004399483054063624) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735759) (lf 1153011673955860492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845489248239752) (lf 1008913529518686238) (lf 8781505954281794551846) (lf 936845489248239752)) (node (lf 3825623061) (lf 819741997224280094) (lf 3825623061) (lf 3825623061)) (node (lf 1728707) (lf 2097375) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 114358739402766) (lf 2089207) (lf 2089207))) (node (node (lf 105014031999119) (lf 927847087293972544) (lf 8781505959779352690736) (lf 105014031999119)) (node (lf 12685041835) (lf 8855446054063609479208) (lf 12685041835) (lf 12685041835)) (node (lf 2056415) (lf 1044957721713770556) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 129754720993336) (lf 10134610055)) (node (lf 25841543503883) (lf 9371720687753653223440) (lf 25841543503883) (lf 25841543503883)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960214593576) (lf 8707709954294892953608) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 43433863553039) (lf 927848735286345744) (lf 7010591500505180471332) (lf 43433863553039)) (node (lf 34637770711055) (lf 1008889885857529880) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 1004399483322499084) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695729) (lf 9002776796880513089548) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 878301994438541356) (lf 1153018273038991402) (lf 1237015)) (node (lf 7852236821) (lf 7822284265248361283614) (lf 7852236821) (lf 7852236821)) (node (lf 729159) (lf 1071972720797663268) (lf 729159) (lf 729159)) (node (lf 16443449529) (lf 7010555459613533536270) (lf 16443449529) (lf 16443449529))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479299) (lf 1153022671622438962) (lf 88255274378863047984037892)) (node (lf 499757) (lf 9371765739143089799212) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 140753864646772) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 8781713109969049321492) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 130855037943876) (lf 110510650499207)) (node (lf 59927477723179) (lf 7379562399781945344016) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 8855392024062220468288) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 6789068428839538032652) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764486) (lf 89620398587928) (lf 8560226089090658467876) (lf 927828394321764486)) (node (lf 26941055115281) (lf 7600959361861928157208) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523123217) (lf 950349690858405902) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191877809) (lf 6936804511016068513804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 1080971124496269356) (lf 1153024870108856362) (lf 31337759285257)) (node (lf 135802102669479) (lf 8855446048566051340318) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 1004406082808283184) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 97866467393556) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981128999074) (lf 1144030864524427348) (lf 1153024871048380472) (lf 1035927981128999074)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 134151425392676) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 101166210285606) (lf 1106053)) (node (lf 26940786663461) (lf 1080987068958376032) (lf 8707746009480191049784) (lf 26940786663461)) (node (lf 17114325175) (lf 9372026947921477763116) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 96766150443016) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454789) (lf 3457393) (lf 134154378182736) (lf 92918464454789)) (node (lf 33538393350157) (lf 9371810759746200797200) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485861384) (lf 7822347338732888768584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 90169349013516) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 878307490654584856) (lf 1153049058962374692) (lf 44531361898509)) (node (lf 35737416572945) (lf 8265069170114444247064) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 950349691261059092) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347121) (lf 9002839847275296391180) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573028832560988168) (lf 105564055535662) (lf 1153029268155433002) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 7084324435803647606824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 1044951123838697520) (lf 2023575) (lf 2023575)) (node (lf 1711434935858593852) (lf 127553281785876) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 872488965) (lf 3506487) (lf 17181261866) (lf 872488965)) (node (lf 57728186064937) (lf 9371630615761105649680) (lf 8560226102284798001212) (lf 57728186064937)) (node (lf 106115691421873) (lf 1008916274136809518) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3408255) (lf 1153012775078117412) (lf 9597722763)) (node (lf 130303739125901) (lf 6715326495137909162008) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 9372026969911710318676) (lf 1663115) (lf 1663115)) (node (lf 69826572574799) (lf 6272631652368769122316) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 819744752982736926) (lf 8707664934791293583398) (lf 97316511015049)) (node (lf 1080969475564863632) (lf 8855193846986918133790) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14027399313) (lf 14161510460) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157))) (node (node (lf 12684796045) (lf 954870335600754742) (lf 8560118009296671146032) (lf 12684796045)) (node (lf 12953526455) (lf 8855256902879259574312) (lf 12953526455) (lf 12953526455)) (node (lf 1777865) (lf 950362887816708152) (lf 1777865) (lf 1777865)) (node (lf 9445881521099197104318) (lf 6567806583544469602324) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 114361155321906) (lf 11074183301)) (node (lf 128105521160357) (lf 8264898028930557345808) (lf 9003083094431732973676) (lf 128105521160357)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 9002803816279254106120) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 79169333870608) (lf 8560081973902582349860) (lf 11610988683)) (node (lf 34637904994347) (lf 7379472332187444281368) (lf 34637904994347) (lf 34637904994347)) (node (lf 129756332376204) (lf 1098994316682887176) (lf 129756332376204) (lf 129756332376204)) (node (lf 1080995317913796814) (lf 8560036924712169029644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 945853788350218387) (lf 774711505823563816) (lf 9003074048749571244070) (lf 945853788350218387)) (node (lf 3422855189) (lf 1080950779504082974) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 950357388916310052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 8781388847497343172622) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 1008913531800387648) (lf 1153035865627951152) (lf 303139)) (node (lf 16845889707) (lf 927836086473179180) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 1062965523287736382) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 6936804515414115024916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3375457) (lf 114361826410556) (lf 1122313)) (node (lf 15772000427) (lf 954842291477266448) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9372026953419035902006) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 1153035862943596552) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 1153022670682914852) (lf 87420906365067)) (node (lf 26941189365801) (lf 7600878297068635340824) (lf 26941189365801) (lf 26941189365801)) (node (lf 113813078204559) (lf 1004406080392364044) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 7010555458514021908492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671562903) (lf 927836086473162787) (lf 7010591503803715354666) (lf 10671562903)) (node (lf 31339772796967) (lf 7822320294045380313118) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1004399485067329574) (lf 581655) (lf 581655)) (node (lf 1153056760913526968) (lf 8781478919489890746382) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8412490009117514285188) (lf 1080977167783411747) (lf 1153029268692303922) (lf 8412490009117514285188)) (node (lf 35738356211759) (lf 8855301941074556616748) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315920) (lf 6493884492663606050824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 93469494558756) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 129753513033766) (lf 1597573)) (node (lf 31339370061863) (lf 1144046259834699888) (lf 9003074058645175894072) (lf 31339370061863)) (node (lf 1581121) (lf 954863182198259758) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3449251) (lf 134155988795496) (lf 110511187435657)) (node (lf 59927477723173) (lf 8855337954478412857360) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 8265096218100487585864) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 97865930522636) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 954870333587488792) (lf 1153052357497307172) (lf 26939175837705)) (node (lf 106114751766697) (lf 8855392002071987912728) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448521) (lf 140752454844436) (lf 14027448521) (lf 14027448521)) (node (lf 132506789224625) (lf 7674692288364302270476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 116561319460910) (lf 8781713122063677227050) (lf 101715094462601)) (node (lf 4362543159) (lf 8264916056523206393896) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 1071972721602969648) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227967) (lf 6272631656766815633428) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 104465416306736) (lf 2483134469)) (node (lf 97318121824421) (lf 6715326490739862650896) (lf 8781713131959281877052) (lf 97318121824421)) (node (lf 141300197744817) (lf 1080977167783411758) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 6936723444023752441864) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3539327) (lf 6936741473815424745508) (lf 13624270987)) (node (lf 103915728511117) (lf 7822131139562495524888) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415749) (lf 950340894362599432) (lf 14027415749) (lf 14027415749)) (node (lf 61029808201775) (lf 6936714439023520940044) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 114908697043081) (lf 900809546275553310) (lf 8560118003799113007142) (lf 114908697043081)) (node (lf 3691405331) (lf 7084324430306089467934) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 15570985064) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662549) (lf 90169483231246) (lf 16443662549) (lf 16443662549))) (node (node (lf 1540236) (lf 1008913531129298998) (lf 7674692308155511570480) (lf 1540236)) (node (lf 12953526441) (lf 8265006128515753967656) (lf 12953526441) (lf 12953526441)) (node (lf 1007709) (lf 1098994319904112696) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 1153014973027663892) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 134152364916786) (lf 1006706695)) (node (lf 128104984289417) (lf 6715389541134645952528) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1153019370268934152) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 819734301515366416) (lf 6789203550022498926628) (lf 1187981)) (node (lf 61026184060943) (lf 8855211858086892765208) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 14161117196) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 6789167508031340363788) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 927848736896958504) (lf 6936768498711723900970) (lf 10268876947)) (node (lf 4094107669) (lf 7600878300367170224158) (lf 4094107669) (lf 4094107669)) (node (lf 134704738771141) (lf 950362886474530852) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896633) (lf 7010510423617259749390) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 1144021520621748288) (lf 1153051258790969392) (lf 1368227)) (node (lf 137451705696426) (lf 1144008871808188460) (lf 137451705696426) (lf 137451705696426)) (node (lf 778319) (lf 1062965523690389572) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 1153022669609173012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 134153036005436) (lf 40134926082057)) (node (lf 33538393350187) (lf 7084369458605781860368) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512007) (lf 8855337980866691924032) (lf 13490512007) (lf 13490512007)) (node (lf 16175145161) (lf 78074720927756) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124972175) (lf 1144003925214478352) (lf 9002857874867945439268) (lf 113810124972175)) (node (lf 35737416622121) (lf 9371765728147973521432) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191291231262545068174) (lf 1004410478438940684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 8707655913298387664908) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159251) (lf 954857689941966892) (lf 8707691958588081111082) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 7822347315643144585246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033)) (node (lf 1153055660596461752) (lf 9002857862773317533710) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 30239724216359) (lf 1144027568137027662) (lf 9003074055346641010738) (lf 30239724216359)) (node (lf 69823350956079) (lf 8265042159511796252716) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589668568) (lf 8707493781512778776584) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473689) (lf 103365099356196) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 97867943788586) (lf 1597575)) (node (lf 57727112241161) (lf 684626311284719632) (lf 8560145037491505184828) (lf 57727112241161)) (node (lf 35738222010417) (lf 900825483422728238) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 17181868148) (lf 7379382255801213173892)) (node (lf 90673421238059478307602444) (lf 9371873810140984098832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7969930299079227113608) (lf 9371954905720602493000) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194605) (lf 107761535320076) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035389073414974177288) (lf 1080971123154092056) (lf 6789194543922755797030) (lf 10035389073414974177288)) (node (lf 132503030833297) (lf 9372026936926361485336) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 14161362986) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107209818288) (lf 1153024868095590412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828746454143238280) (lf 131954482479150) (lf 1153055656434892842) (lf 828746454143238280)) (node (lf 35737953558553) (lf 864783491727212584) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 950360688390766642) (lf 5973286937) (lf 5973286937)) (node (lf 14093884494345342271550) (lf 6936714443421567451156) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 129754184122416) (lf 4630814725)) (node (lf 97318121824393) (lf 7822131135164449013776) (lf 1153049060707205182) (lf 97318121824393)) (node (lf 141300197695665) (lf 1144030862041055278) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 6789167505832317108232) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 878285499884830736) (lf 8707628904894762926116) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 6715371531134182948888) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624713357) (lf 1004392885984198664) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090831) (lf 8560027917512914272268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936828446616682632) (lf 954852741804097566) (lf 7231970444888118886438) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 8264916051025648255006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 696403) (lf 16376291444) (lf 696403) (lf 696403)) (node (lf 8523800679) (lf 101164599672846) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 1144021519950659638) (lf 9002857881465015205936) (lf 10551960982613777399830)) (node (lf 12819341491) (lf 8265096200508301541416) (lf 12819341491) (lf 12819341491)) (node (lf 614427) (lf 950367286131720252) (lf 614427) (lf 614427)) (node (lf 17248952513) (lf 9002803822876323872788) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 107764488110136) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 7822194185559232315408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295834821) (lf 8265069186607118663734) (lf 14295834821) (lf 14295834821)) (node (lf 108807456308923179341512744) (lf 7231970428395444469768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 878307490117713936) (lf 9002812838871671652388) (lf 1171471)) (node (lf 34637770743823) (lf 900803493190025240) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1004393985764278284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 7674611223571009454092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 94568939110444) (lf 8560081977201117233194) (lf 117108257235077)) (node (lf 7852204053) (lf 9371765731446508404766) (lf 7852204053) (lf 7852204053)) (node (lf 972894631594852500) (lf 1044957720103157796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248985305) (lf 7010528438015769264142) (lf 17248985305) (lf 17248985305))) (node (node (lf 3020234789) (lf 1008916278633300040) (lf 7674674294856513683506) (lf 3020234789)) (node (lf 4362575917) (lf 7822239236948668891180) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 140753059438696) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 1153029266679037972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 17181425726) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 8264961079325340647440) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 8855365002464456196160) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 6272559594774731063308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 878288798956634136) (lf 9002866882067200196644) (lf 7600770206283894702214)) (node (lf 62126769446959) (lf 8265006119719660945432) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 1098994316951322636) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 6789203536828359393292) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 1080958476085461027) (lf 7674692304856976687146) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 8265096195010743402526) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 950360688256548912) (lf 1728711) (lf 1728711)) (node (lf 17114816747) (lf 91269397528596) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875314855) (lf 1008922877850550356) (lf 8707709980683172020280) (lf 127005875314855)) (node (lf 69823216672799) (lf 8265069181109560524844) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 127554355527716) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 114360618450986) (lf 1335443)) (node (lf 31338833158153) (lf 7600743184681767469072) (lf 7674728343549600366652) (lf 31338833158153)) (node (lf 1441187619047702576) (lf 1080969471201902638) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 6493992579054663139336) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3506557) (lf 7010510435711887654948) (lf 7379454317793767399556)) (node (lf 103915460059301) (lf 8855446040869469945872) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 9371954909019137376334) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177901) (lf 130851279847436) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035389090457605734408) (lf 774708756708950046) (lf 8707655927592038826022) (lf 10035389090457605734408)) (node (lf 132504104607889) (lf 7084306415907579953182) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573265) (lf 14161428530) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 1153029266142167052) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 878307492667850806) (lf 1153019372953288752) (lf 972878684850667656)) (node (lf 3825541145) (lf 1080956277062221864) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1098994319501459506) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887615) (lf 9002749779680795328532) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 101167015591986) (lf 13221568645)) (node (lf 101716705222821) (lf 6346436645261274316816) (lf 9003056057440805912656) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 7379562420672666271798) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 6789194527430081380360) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206988890263601156) (lf 774698303698001936) (lf 6789194542823244169252) (lf 1206988890263601156)) (node (lf 8707709976289488486540) (lf 9371702677753190219800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906513037) (lf 950362884595482632) (lf 15906513037) (lf 15906513037)) (node (lf 140203773485263) (lf 6272640659568023879692) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 1080953531370700830) (lf 9002866883166711824422) (lf 3422724115)) (node (lf 7852204083) (lf 864777994169073694) (lf 7852204083) (lf 7852204083)) (node (lf 1990867) (lf 950350791846445092) (lf 1990867) (lf 1990867)) (node (lf 2023655) (lf 129751902421006) (lf 2023655) (lf 2023655))) (node (node (lf 122056462221454) (lf 927848738507571264) (lf 1153025970023153712) (lf 122056462221454)) (node (lf 16845873331) (lf 9371954888128416448552) (lf 16845873331) (lf 16845873331)) (node (lf 1728715) (lf 1062965523153518652) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 7674647256766074994708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 134152767569976) (lf 11208351879)) (node (lf 58827026571307) (lf 819734300642885648) (lf 58827026571307) (lf 58827026571307)) (node (lf 117111478853765) (lf 8855392018564662329398) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 8781496930589865377800) (lf 16175145191) (lf 16175145191))) (node (node (lf 43432789794827) (lf 954852740864573456) (lf 7674674287159932289060) (lf 43432789794827)) (node (lf 61027123585063) (lf 1080947480969199640) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967751) (lf 950357387305697292) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 1153014972490792972) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080579607) (lf 864785690750451747) (lf 6789203553321033809962) (lf 2080579607)) (node (lf 7852040213) (lf 8265006123018195828766) (lf 7852040213) (lf 7852040213)) (node (lf 974937) (lf 1098994318561935396) (lf 974937) (lf 974937)) (node (lf 17248887001) (lf 8781442890692871716878) (lf 17248887001) (lf 17248887001))) (node (node (lf 95119098552453) (lf 1144024269602144328) (lf 9002857882564526833714) (lf 95119098552453)) (node (lf 1581245) (lf 7379562415175108132908) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 140753864745076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 9003074038853966594068) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 134153572876356) (lf 92919001325703)) (node (lf 59926403964941) (lf 7600923328666862616592) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 7231790286609372577804) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 107212584632344) (lf 8707800041680603316260) (lf 927828394254614662)) (node (lf 62125695672361) (lf 7822320290746845429784) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 950356287928270862) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 7010591487311040937996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428896601853558792) (lf 1144008874291871788) (lf 8707718980185845383210) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 9371954882630858309662) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 950363986791481392) (lf 2023647) (lf 2023647)) (node (lf 7852630077) (lf 101165002326036) (lf 7852630077) (lf 7852630077))) (node (node (lf 1035920284480454790) (lf 1144030866671910996) (lf 8560145035292481929272) (lf 1035920284480454790)) (node (lf 17114341567) (lf 8855392013067104190508) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1153002877594271752) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 17181212708) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d062d98b8d0e5e167429d8727128e4d140b3816d02e205cc19b8b85268e4d0c1ea89472682070c9a48b930ef217141e980af24c94d2639c83eb26494d1e5c28ab5072617245c793330bda37f45c383b50a4614ac5c88b89147e0cac04e806b061a38fa9a2c5b3171a167429d8727038206fc9a28b8f0bda17bc3a683bb0b12171403084e1094e14ac07c53458b924d029a1c3df170d4d061f283d5081210145c98b85267f1ce499245b38b9616ca99ec153029e008a97ac5cb0baa168c2f685ef0f5e2e4c97a83e507d60fc4988cb8516324c1e0b981c0a5eb1ebc5c99305112e226445385d125ea1f7e2888b8a8b6714dc1ea87270fbe226442b88972622152c0a4814d156a16ac98385b3171e4cee2ea85ee8b671f7c44c88970a6e215c39383d507be4c442a58149029a2ad498393050b6634f45c9840925fd4c1e2d583df07aa1c9c3ac819b260a059c5c985b3260d4c462c5858d171e17542f787af26211f7e1ef8b870a6e0f5439387df10d2496c5c785d50b4617bc2f68dfd0eb21ebc5c88b93260a227c438885b2676152c2af8591264a2ad41f283f125fe2c6299dc4f7029205340d58ab5016a065c033812f147e0c3408f533988d6127299bc7770f094cd644c8896a64f164429b85c7029a4c9a999c7b90bdd4cc642d8871113e1e12997c7850eee496a996c5ab26570ec493c4859911e2162994c5370b1a4c9e2a5865d24b54c962e88773260a1e4c991c8971132229a990c54b03064c6e42b88990fd54c563bc873d0bb21ec41ff87a4a4f3059c0cd4777a4f2225a35ac73d0bb2197c30a87770d6a1e8a3fac16b033516ce1ea85c9163216ac393894712922e1c98a9319170a05ac3a0931b0fea226442b8897260a1e145c985b30ee21764203838507121eac38f864b263a2e342c6854b0292066a98fc0db02394c7629d87310d1218523facb87262a174c2d587f510d2496c2f18b8d0ac2164c29d81b717120fc40aa8b93033a4be42ec848b0b114c6e2e485b90f0a225c44c886924b62e340aa819aa6331724393931787d24c5c1c7841ca62f174c415882d114a22643f9889724ba16e43c2531587aa174c2d5838d075a2e141f4841d105620b441988a5113221c43f9889710de497492d85b10b722e3429d81550ab21c9c3c2531390e21fea988d30517254c3e20e930d8fe64c2e452882aa61305ac3a48384a60f1ebc5c753058ee61e12981c32305ee40f2980c3ed17054bfe0b381c0a5fb12b42e252938baa4a4a97dc59d0ed1077601b81dca5f3166c2ab52f788ae155a97ac7b50f5e2e445c986a70ee61e52973c0a925292016038880511221f22966c7790e921e92326c1cf0c9a4b321bec1cf25ea0df42c4864d25cd4bd60e781fd0edf1cfc3b752a58c961a349528202a5e7182c35152f18b561cf43b552ef8c8a08e495d52ed81ea01742c452eb8e824ba62d386750ed54b9e03281fea5cb02b413452e383a61c7c19b52e183a61c8c19b483f90ca20fa96fc1d30bfa0cda96ec4b90b894b6e05180b6a5b312dc2e252d788560ca296ac46f004502fe05180bea5a7110c2a28452a5a3074c0098336a59f166c2c452cd80ca08023b7c64d0b111d9e3b385730edd4b2e34086a28fa7224c3e952c98c5e4ab23dec7bd00091efe3df8004a58f18d43514625888618942a28454a4a3073492844b5896a17123f8c1870f8f1f1c3f841e9839a18bc0f452c58c6a4b0e0e681e8a58301942c452bf8c8619da95ec1cd00860acc0f152bb80be07fa95cc639256f07340f252b591222012404c1cd009618ec0f447c18f822022275c44b00c213ac3248474a5671a0c34285c483f3185401181f90c2a008c3a592b182ea0e220f5c1cd0c721c7c0f5800b066d4a9e11781cd2562079c2fc85fb254d4ac6003800903fe180c13452af8d0e09a2956c1cd03d54aae224804b0c761192954c1cd0c5e0792407c891101d4a9e0ff92a5802209a2951c57507114a8625384c6a53f004c237815b0b5212723ebc8650fad22363ea883d911a20f294ec23f253707340f15299839a012c31d81e68fff22343ff5297815a4a563468268a52716642f642d38396014c16981f081fb22943f940fb81f6004407e529180a218fc0f8528f8ade15b4946c0b10b894a2e05785c4908b222442245318baa168429885eca51303ac0df52878e220ca2942c30d05ea2b7a714c5d50a7616642c44e258426081c7124dfd8baa168c3da85ee9bf337e46fe83471c5137e61a583491bf14a0e2ea8511094613ba938c5d724e14a0634686c699d333a467585888d1f1a3c134527f87a2127e3be877b0c29126624f857109311a2e0e6863b03d51a2634586890b8949f62d4819ca4f716a40cf465d90d2196e44c88568beb19742fa865aa4f3226443452779fe608fc81852759d0e08fc746484f839a073c12b47c58f8a213a2b1c5690ac61e4a939c5d708d6128c28784eea4e311ac27947a78ef21e9a937c5d50a4617aa365c4a309851b2636586030d9149b63f988a50fd149ae1d685ab033d49a63c992678ff621c4456526584d21a3c0d0c6910b89065e0d08575032d498e31e867f0d6549860b681c4a4bf024c24d525d87d2496292dc5cd0b1a171c2f1525982c606da92bc5cd0a1616542f352558b2a177a055c0ab0b89494e30785fb24a3011c0f5524f82860cda926c1c703b9) (ReplayFast.packedGroup 6 0x20cc4528871114621bc9b385af271125265c386b5172625249c953958b2a1ad45c9816126ce228c452882b0fd210740c183d526c54e4e2ed9393038125264a48405076925265c3894712922e0c9ca8a3f06420bd481e53958bb6059c0df81c12512039c99e8199010a048401181a90a820edc0a35393a0ee05cc1f58b84a6fb17441f2840508422e145c1873902c21e5c166836e8d6b1ad49be536fa6de1fca9c7c53f0eea1c92993c7fb26e6107a980c5d90ef210243d551c78e5a4c9a2acc53b0ab11ad635a87af171e1eb4980873d03ca471c9c7455588ae15529c7d38b27264e3a9c4c5cd24b6178c5c6858b0b2a14ec9c453938c062e442078947080e2e0c19181fd05ee40e4801903b05aa40541dc8687205a1dfc81b538f9722103c9c78b8306460bdc81c903b0d561dfc5c590370d4618cc9c8c0cf0a2a128c262538f87ca17345c8840f0812101c58c8b8517060c8c0b182f72072107c816882b0772229480a87f305b606ea9c6c833262606e29c5c5d90ef21eaa98cc6290d45471e35a87ad0bb21e7c8e35311a0aa105c8175303894213228e3cb91081e2e0c19182f7205e0fb41f393108deb14ec2aa46b58d6a1bd28a2c87110dd1bd65c8840f26062e0a35ac73d03ca4c643b285d90ef21e8c32186a50f4a1da44a389490cde199c35e86f50dee2e2435a8b83171614fc392837103fa45142f98b8ea28b11a42c984f90b9e17242f19145238e219c16588a5109213629c4cab502aa156298cc73d0b562ad42ce8b8d0b464c645c7526da4da060a98cc5cd24b6219c43788a510e21fcc41993812632102458c531987ca17640af81bb0ef24c643d18b831722038c35e8b8aa70317643bc87a4a6034c0458c8a3f0e7a17640f293810f5a1ebc5c88b8f0b920c342e6850b0bca21bc4398871106e20cc44587e708121de43d586a50dce193c9c4876b071a0f642115389947e15d42d585a7156a2e24035811d01ae07129c0c40f064228fc9c0903ca70f05c404fc46f0b11027604e8007013d4c063bc9300a70b0e5c20e537f8cce1ad2980d385156a057c51f93870f5a1ebc5c88b8f24ae219c45287f326024dfa9c3ca3f270a2ad40af873d0bb21e941f2938126fe1fcc452882b080e2e141cb8420a6ff174c9bf81baa70b16ac51f85d3081e4e145c8832b061a40f43d78b8f0b92142c2f2886f10e220cc44583d90e7a17640f2841f08460f941c6876b0ef2193c3d586a50dcd4e162d581b3147e1cf42ec81e5128e25243d687650cce1ad429f87750e4a0f643d287a30d7a1bdc5c180fb01b20bd41db8f5aa70715842f1538185ea2e0a9bfc0d917054c661f28407170a2e0c1cb85b385ee10820f2c1e5172617642d98b8f0b461ebc2f745b383ca2e4c9be83d9081e4c640f28b930b6641c43ac87ad20a61054191902ca63307945c985b326322c649bf8b8708120f64831537f83ca4c545c9531983ca2e4c98c937da62a2e1a98cc3d903ca2e4c2d990632632101c5c2537b8b56066a997c3d9265d4de63548794a6df229443344018bb6100498347f58b561fd29a2c5d126894a260b89288a6bb039c0df41e5a6de2e1c9ae8b1903ca2e3439383d9268e4bd45c747eb873a1faa990c5910a6e4c829bbd25b083a4dd6437937390e220ca42bc3d926091fae29b859102be05340c187e90fd6229444c87f310ae06dc2d8854aa6e3169c337876ca6df4ccc9b78b8ea66717542d19332a6df07945c685cb0a6e16cc393858d24b621a444c885726c6152a9b6c77324b64d6c9b5c86726d3229445153678ba21ce41f58792a6c705240d653618bb607041e6816d02e60cda9aec1e5171a172c393935d0bb64bfc55a81c102e62e149b08b870e721dcc0f28b8d26c64d961fa8b82a6c717443c9907711461ee44528b8f10ce496a9b0c39707d641dc3ac9054a6bb10141fe8b85170e0f649a441e58e5e16cc4a3935d03ca2c642ed83fd038607040b68173066e0f341e5877d25c94d4621e8759087107962d981e50cc305540d641e5a6ba4d445c785c90ee6251c39881e50e5e17442d98727156a16540af85e310ce21a443588a51132223c45188970fda4d6c3c2935f170a0fec1d3843b035e06b43aa81490aa6060c1a68d131fe63fdc067866108fe2e229afc187069e06029adc5d10e720fdc3c9466187f614ec4a3894926b61d042ce853b0cc211b42c4817525ee115c0ac809509354d769a88b8f0b921cc4397859d0a7617442d98727128e25245c383d9260a4d249a38897170a2c6444c87410bb610140b988690b12178c2c98b8908da4d6e24f86150b8a1a441e75353880a4c1a9a8c5d50b3a4d449998b86a6a317542ce85b307b217bc0d6875902aa2ad41ce9052a68716c43c245b387aa1c9c2d985db0baa176458c8b8f17264d1c9a153418b2a178a2d9c5b3171a16741ea93411632174c1ef8b8726a22e141c783e926a62e3c2f787af17261dcc39c93598f264d5e45188a526ab20ac20e535387aa4c629a8c5b3171a0f7c5c39341163216741ea872726a22e4c20392cd0f5a2e445c1832307da0bdc8175351970e174c3b99347171e17b46fe84f717224d3c45188ab114a222444a884d260a16b4288852b171628fc06d86a709ad4d3e5c88b8707e2174c9a6c7950d522e0a9a5c30d205d4d1e1f885d3268b17249829325112e157c44c88690bc5)) (q (ReplayFast.packedGroup 6 0x50362a28d90a817175429185ec8a5f17542d387b50a5e17caa04c16117a1501e3d68be8a80b216c44f45eb8baa17aaa01c2f1178903ae07380eb004550060b381e4a7ff17342f153fd8a66023c0cc93fb8b0a12729fcc51109854fde2e9815f036d4f8627c93e0a7eb4e4c0c353f3a61610829f8d30b08354fbe415841ea7db223c4215373a72a05fa3fdc7fb26e610629f5c55f26b14fa645285d111461e4a9f3c741075a1db2981c6ab17891b8637084d30d2a4c0a2a4c5370a914f969e58422971f174c5c753e391061b9a9f0c46909091f0e39e8768800b001443287c2a683174c9a0529583a24a529efc15f03054f761f68bc2a7b70fb45e752598ba60fdc92c4b918bb22e42115c22b1c551f7e27b85010fbe2f829ecc0d917894f5e0718bc4a7ab16140cc485b90e2216a9e9c8370fcd1f869c987e09093229442453d186120c1c52d52af83c6027471f806900da2b1a0c4c1d1255d05fe0c4856102fd4f3e1fa939ca71f1d949c7937ea79b208c41553cb83064f269c9882ea78f15842af836e8aab14ec2aa53c58a764bda9e1c873278320d421148879112221a9dfc5750b0e1da2279c74909e64c029dcc2ef07de10829d7c82b08414e760f7836e9033222440c49498ba625229c6c5d305ea03649c6841ea7134cd441644f38ef2101c2799378a4d3174493453598ba24d629bcc5db26a705cc0e252f589461712966c0b5022d1ad606981b0870717342e487730d690e061c08587070549a693481b6a52f05540b5859f03352e4e2ed93529723101c9664b8f836e2e36986842097174c2c20f4b87810a01e40114b858bb606fc94480e702524cf40cc4823914a208a42fc8a510be15aa5c1c5b926b52c66447886b0bc520d641b8834956b22ac426c889109928fe03581868fbf1af423584a309d91ad63c9936b0bc513ce94b83ce83cb176c20481c083c713cc5c79333170e168c0f181e50d6a2e143a0876b273a1ed45c885d50bda14ac51f832b061a40ac68d93af0e8205ac93587f50b12124c0a9805b01311ad655a8b1902c61ad45c984f3171e4ccc5c3877326ce22b443887fb07d6168c2ea85d10bda14ac0dd8a3f01b61f7a55ac4f3171e4ccc5c3939d0f6a2e442d185d503c617b42958a3f06560c345c18ab5072e40aa5c1c4f3171e4ccc5c385a303c6059c0cd8155171a0f6439692f489e71ad45c9939d09e61edc5c8877303ca17249c48867114a228c5c58b1917064d962e883f926f14d2e1ab8180a61f0fec1ef84389717079427985c92712219c45288a30d6a2e4c3b9936508022e122efc5930a0a177a5c4c53f0b891fce322867689e72e1c2ee939d0d6a2e4c2e8930f16320fc49dc8ab502be2e242b785710b3a2e3492d8867114a1fcc45181b7037616e406b87950d4a1eec5c180d90d6228fc2798b8a97134c3c58c93b9156a057c9ce8b870d6a2e4c1f8934b170a1d042ee81e30ba207943b587bb0b921c2c337870d27122e2443388a50fe606ec06b93bf147e0274283806b1c1d4efe067813aa77b02ac01153bb8a8214ec0ad53b9a61e2c645c386b517260fc49a58b8503c61fd40a48155171a4ede2e3872d26514ece03c933d018606ba987c5db26a64c3a9d6c06b1c0d4c3e5c3930f17094e760f181e5212e4e745c287410ed216743968b8ca73b4ecc58c93ad26662e3c35a939d17254ece9d681e308022e149d98ab5072641829dac123035d4ece9d693b182ce4e8a2f7c5d50b4617ba9d6d3ad170d13ce29084f2a75b078c83093ad275f0e7455a53ad83c607942d587690e820e3c5c253ab8e821da29d4c77326b517ae29485eaa74f01ac0c053658ba21ce49b253a38bb64e8a9d2c5930a0e17829d1c3fd03814e0e4158833114a21c43f9886f270606da9a0d34102be21cc0db87fd906e1ff29d0d05320de0d547f7539f8a5617b20f1c6b5172617440f281e3074e2e1439c9333171e1dcc2e4938910ce22944519365a6ca1e4a9cec3f726954e6e1ad90d8904b223c412539983064e564359393911e1fb29bec73f0e7618529a5c6b5172617440f2934b26b6228c45688a510e2219c3fd93890b6249629a7c15100454c3e35a8b9303ca1dcc2e4936726d64e224a4d30f036d251e44c88970f0d078e5c3838d0d6a2e4c4a48b1907e2078c3b18947171e17543da85ed17221dcc2958a3f061a108441588a511464d3a4a3c6b517260fc41c685d1128e2ad40af8595272e4d364158833114a21c43f9886f036e16c42f1534b8d6a2e4c2e881e50b7216bc92c936f2711251e35a8b9307e20e341d693931709078e5c3894916321ad45c983f120ee4d2c0f29097128e0dc4828834b06923e347ff804703c54d2e1da8b8703ca425c35a8b93071a251c1d68b8526961dcc9ab534b86b60d747ff8f8d02a6078a4a4cb87071a1ad45c985db26fa25249ca8b8f0f6a2e442f6934d038205cc5c283eb0a5628fc195934aa69b1ad45c987730f6a2e442e883e50a5628fc186842110562294451934ca6fb176c1c686b5172617442ba858b0b5616742d181c1156a2e345c785c70bc6219c43788a510e2208c451883326f94d5e1f5935726cd4c2e98588a2a72b176c5c39399156a4e540e0817307694e561c683e50d6a2e4c2028b850ee64e529cccb870bb60e340b383ad03822e141f29393a7264e5e1ec841ca7271ad45c981e51056) (q (ReplayFast.packedGroup 6 0x1352a1fc0d7036919762f0865d0a9517de2fb8be4a86705b40a354278d121b1a9e8c86710d2212432d8549089e258c5ef80cf272213149e8813717c2128406b84d4a8232b142ca85c7029a17849ca93e68bef2b14116905907562f440b085950b9217844359393030605240a68be30b3a15643ac9088800b00142fb540ba6360602958c1f52561052e5ef814b17c150260af943ea807500c0c3468b80961a2aa01d39310d6179a9fec5830ed54f9e1168ac5071a0eaca0453d78b6a1e1a9e8c46708d22f8407784a309dd4f3e35483f50f2d4e9622b8962a70f12c42e249638cea12623dfc77326c911e63a0876a829711a40a540df958a037c5ef815f01c21524227847927222f840a5d3d7254903860a68ac481bf019c562815f020208b4102896312be11dc2d386752862127424c8be108ce113c952854901be0384014814b00e21efc3e5538388d612529bfc03b007e155a9a6c175265f016c2c4532988c21bd20b7c16f00451b862e786e0a63b1cbc98e52a58b9e50ca94fc5c9265d4a462e6934ca4cb17349c14e25800e4a7a452c1d124c922662d493fc91271ce49e748918f5a4dfa3f5c5c72651174e2e987ea911f010c345488986ba5042440c2fb27a121fe2e693a483bb189c0ee48778bb64e1a43ac1d1254921c61088e24906f085c94841b98ba606e22f3c5cd0bcd07c60e481f084c3072c13042638396098a228c44308a1114e221845288ab110c22a44d58b9e13522a5c5370a95151e29b85468a9b14dc2a645e58b9a17923c9c5d10f2506d62e981b48377174c0dd47958ba21e523c8c5d10f211e662e8879889b7173c26d44d98b9e1362269c5cf09a5135e2e784d6904320dc41047e590e21f92431c89310c51efe44987be9077224c41d4815911220523f1c8890fc521864478860903b223c40e481b9132206a409c8991025205e4528816905320a44404865905221fa420c82910811f6643287d88f9b21943e647bd91221ef22fbc8770bed218e43a85f68ad7218c2b5486190c215aa9cfc63f03e707240f945df8b9a177a9a9c163036f174c0db52ff8b2a17862e685e08aab166c2aa47978ba21e5a92ec5d324b94be62d593e68feb0eb43fa52f78bb64bfa977c53b25f1189601a8624a5cb074497252eb87564baa95dc1cf25754b9e0e892e6a513176c94452af8c964a02347c1d10d1d1e9e2ec87a688cb112423247258a7e1c920a3c541028d079e0e681e68403073c1004203839e080a2f8c5d50be117b62ea85ec83ff073c0ff41fd839e07f20fdc1cf03f5156e29d855a8aaf14ec2ab44ef8bae13ba2f9c5d50be511d6225847484d3074413444f18bae13c2276c5d709d913d62eb84f48f5717643d547a38bb21e8a19bc1d3066d493e0e9924ea4d705ac93541bf8bb606fa0e1c5db03851e962ec87a48f5317643d452a7880a4de2937c1cf25dd0a6614c92a6a4c316849374e3f8bb649826bcc023267a05940cc4b19811e228e0678323027908b61168dfd03c62f9c562886f14a20c2c034832b112e027470348978b46502a437c5a3108717549cf480d8b4e19bc3b547ed829206aa3f3c0cf035d08b697b8ac510862b140f1839f0459178e05a811e838b176c0e2448981ae17649ec8b2f08164d4a116cac503c629440348be50b2a173458c822d1ca602742d3866f0eda1d045e881612886061a116cbe516322b140f18a5100d216542e687ad17d217243b985e310ce21a4437886b10e6229444c8871111e20dc4518897101a1fb43f3818702fe05742b4815f02c20e0c3c88b2f17a20f9435285db038a035c1168bdf0a0e500c08e422d8e820f941c481ed02921eb45f4877317ca17240f18a5100d2169c33794190ed61c9c3c08695029a0d645f1822d0a76155c172858909121c5258ccac503c62944034859517ce0cac92b830b0a1621ac6bc92af234a38fc6bb888f0b4e12343f6818702ba05842c4874117a1210e5f281e3284e2f7c037884317ce0e7c58c9060a8871fb4447886b0b92178a58cc5950b9a1eb45f485c9163216540ae856902be0e0c597944187ca07062ed81c0908701bc2ca85cd0a0a19442f3886b111e210c3f684850ace0e7c0c3543787aa06b2a13c5a717ca078ca138be3073e14ec2ca85cd0b92178c435888f0fda50daa13c59503c6496c435888f0fda0e7c0a69427281350240c1543f829a060a3efc5d90fbd50f60af8161165e4c1c5e8542b88da162297bcbe5285617241c68ac50b2a17340f185e310d6223c42187ed076a509c5f1853b25ee2f7c037817f030e05242b38557089e120ca1dc50714a250e606781aaa5ef2f94562942b0a762f942ca85c90b9a178c435888f0fda0e340f1943914a201a40bf814925ed50e629d85950b9217342f1886b111e1fb41c69437a5ee50d64b08965029205640a8818302ba057c59785db251250a2a19c1b50b6e1352a18c46b0a361272a17c01302b549565e881610b2a17340c3939524a950b625184c6a85716745f18ac5071a509c1da47f18fe221caa14d35d0045509e2ca925b029a21ac44787ed030650960af942397262cba983c5d908164c1aa10c1a70279507e0658159035550760d681af02b20544a0dc0c300452c660c38b190fd950663c687730f761e1433794178e4e1daaa0ac76b2827193c243541186ae0d7c86d540f8ee62fa29aec5db26b9) (ReplayFast.packedGroup 6 0x6ac18585e2a6bf06ac0cc80d301924c0e0b48d78a4ab1a9c26c84d70ace348e2db81b4978b4da44248b858ee61a9c3c8856509b12b160b38b849147037c0478be7158a13dc9fe88a2958b037c2e3858d0bc221a432d8ac496330524a444ac5811e149c58c83b30cea505a3f7c0d70fbf4c0c26c47c78a7617142ab84b7896e06aa244c723249d08b605a87ec81c351cc45540df958a038427b80df0b2216545f1929317c9037e1168be70fde13dc06f8a510b92141c2808bdf17c21f7c23584a317d213b43b986a527fe2f1443393690f221e5439c83f927a108b627b80df14a2142c2848be528ae2f7a070cac501c2165c2ca8bdf112e2f92070c0e117c612243e3822d0fdf37f45f2422d8b921784435939310d24cd41168ac50ce2167492a945f0fde2f443a0876b0eda1c9c3d6940f0f09211e9b89419280d1fbe562945f17a250949af47c781c22f8c56280df14a201ac5ef8489045a019c29293a4891303845f180df14a22b149f384890b922f942cc9293112e14445ef941517c205242349455165e1f1c37a8bdf17c211a42cc933b158a1ebc3ac8be91a462e4c5e8448981c22f8c244859926761ebc5f493e72526211ca0a814917be037c5288ac50a222f8423487ef0dea1d646918bd1284651560af80db03021fde9c987f69a4717440b0945f07261ce43f48d2310bd1fbe0708be30912166499d87af17d21dcc9f39293108e50540a48bdf089e154c3f754158aae257e25e81aa908f225c244c84727ce2f9c0708be30a76037c5288ac517ca1784435887327264f4ca2f8bd10b3a12245ef9415089e155c0a4818128aa257aa0ac5e110d64e4c9f68869266a120c2b3846926be2f843c285d70946504e3b885c48913166c5f28be701be2944116867524aa1d043b684890f75211e9f380e117c61c9ca4a8bdf0b3a156437a8149089e504c949933b0f5e2fa43b987ef8fde1f1c597484581e606fa3e3c44f158a14445f084691726120c5e888470f8e517a3f7c22d158a057ca36818117a21fbc1d58741108a5052a09cbe50bc24954435949b27da504a9f3d49917ca17240708be50bc221ac9c98ac501be29440358bdf00ce2f8c11686752916037ca4e814902b24f9c956832704b552762cd93c4a92b03845f187270aa9518628c9460a8af16842f640e181c22b14a4a85a326761ebc5f48773293a2cbc0a6949310aa21749b487c70302515c2b481c107ca1e4aa4fd3ed090952760708ac502be502e0a6940b292552562e58ac5292a2f92a4dc7670ed61cf43dd40e181c22f94a4ccac501be2944035889717bd525e02481aa81c3172c07054958bc221a432d94938b960534a445491889e05242ab548f8ace061aa46c03f012d522e2cd873108ba1bd2070c5e710d2196c07094898e5a152aa43c0db254952162049380a90722a40b08860a9031e943d183e50d4a06ec26b9453909a1fe204fc05d013d12262449452a8ff1aa43ca547d8ee61e4298dd31b02fd51ee2da8790a8f316e43c9547781fa4da45c1cb8324b115ae2b5884509091ade25486b709d951d61e683cb0efa4b92a39c84d09ad51c606c83f90376499c3c9546f8076025aa36d35b28be1f1c457546b80721312a2dc0c928b551a6981884909b1212e05692948fef1fdc42592a4a8cf0fdca1a935aa8cb159c24154638d2a1b92a30c46b09dd517e0b08393030d517639a873d07062fa2a2dc4a7098949561168ac5071a0eac92a545987aa1a543c548638caa218c43d54178b4e258c24e844f0b06505c2a3545782ba05cc0c3839317a1515606b9453823a0be45e25451898a132c25286a30cd6513e318876aa87b18c43514175894a17120b7c17502dd037e43780dea86b22b4a14d31303754d3e2d187b50be5037e11680df17ca4ff45f3831d09ee25844b2942900f6021c0488bdf09f22f8425180cf2722131c09d81ab0d3a03a49a78464a85308b406f93fd17ce0c7427b80cf02794ff628284ff17be2f8404893fca82315a40c053fd8b4e19d4a1850798cb621a49ff4125a512049406180cb20f14b6e26c87c5956a1e520a5c7c51115037e06f852b029541e60df8f8582da008a370c7730f25052e5f2944d158a037c7c2886b272616540a580670252257c0c0414ba8722b142ca896112ca1b845f1815902a23e144359393286a0e4c5e89079165e052c0af8180829725944b0815902a22b142ca80df1f0a21ac9c9943507262f4483c8b2f10ce212407e817b0a4e14540a55079a51205cca144f858b2a179a370cac50b2a037c11685c728221784433886910d621b442493690cb64e4c443854b0a921c9c2278f8517be145429680cf17c22f9c2349079030211fc5e286ab0dc1421e2ba81bea0f305742b4815f287a2cbc5f481c10d4e0f943cb4f858b4e19d49fe849a92bf05740af81bf165d17de23f905681bf21bca268f8501be2f8c2fb8101045a0814562895f02b20e4c5e88741210e1cc42a992ad20f23fd419d834d03ba00dc823906710020ef40d387d7203e4b6c74c50878b3a0e3484386f50ed60d5431692ad1fe9037e5f280df289a171c56285950bc221ac9c9818102c2057c9e8d42317a1037e5f285c7158a16542f0822d00ce5134434865b10ce212407e93d101be2cbaa26c1492871512e25184eca89311a426c54478d5613622fbc5f7288b168c2f654438b6e)))) (q (q (ReplayFast.packedGroup 6 0x48d4a67939b23c1533e1a2834921e148d688894cf24695346a6894d4a7d34fa42f054d1a9a20d14a6954e58c6a0adc95654e382c2060aa6ad06f29aa413aa70c14302b5537e831842d20e15016a029304a9bb0c3c34754db8e3e493aa6cc3cd0d1e0f2aa6bc00904d152b62e594aca9ab0d047fe54d386b63faaa68d04106923fba153c2a70311533e1a091f2a99b099c30a54cb8082056a40fc85b103d53267378df3021e3cd2a63c46b0a321272a62c50b0bc9530e1f4816325df4a4420e445f88be0564977549b874e1d04a4d53e9a7d2219aa40c0e329015306034817ea97f4e4c435925aa97b169c3378494a95b058439694aca9770cd439954b98012025aa5bc3f914994eae1d393aaa96b4cd43c254b38d521e5aa58c2f902394b1e34392c6a95f0fe456054ad87264c82a55c393030552a60548268a94f51dc43354a58a2613c2a51c44d0b895286036811ca9371edc9b8549987f24962a4acbf10d7a2faaa44c5c70bc1521e35e84eca8d34dbc92d543fa4ce1e5aa0ac2f901b204729e8c3f324b303640dd46918d2202c41344d23873e078a5c1c15f029a0e4c0c193210fd216c407e9258904f209c412931311522e0a5f4c6350cdb010c95646658cca19b430a4be78d0218525f1c7b10f852f863bc83cc97bf036c69184d697a319d43b64b2f81b606d2401c1e7000e07fa3f7c21b23591afe420880281bf1b0435f86148113037c3f7815501112c6607881be94a31d640cb496588ea1622044c0df01121fbc2d2941525251fbe06f80890b4a4cec044889717be2f8c2c785cb12ca05245288b2f0e5a152c42a884901be059c044889717be16942f6851117c211a42948be709ee1fbc0df4a5192ca2f8c04480df0b4a17b42888be11086294406d85cb112e2f7c234852917ce163c27b8b1928d221524b2cbe30112225c5ef80df0b4a17b42888be108d2173c2c788430a6e06ac0648965165e059c0df819900aa03e24b2c08901be1fd43d78bd117d225860b193a90e72218643088a8890f4f440da40ab894e1322044c0df090e25844b280ab0b3e0554a1f83b3032e066c0448165004651ce06481aaa8bb45149ff40ab81be121c2cf815528ba02ac0cb819b26fe51b40b480988157517424380df0b3e05542ac853b08c602ac0c7946d0132016c3a787591a7a1622a36c1552871118e2318556a8bb121c06f93c58b3e05549e25459a7a622826bcc0db1e7902ae24380df0b3e05542ac853b12c225940cc858102d605a40b38bd11af22cbc33081ab01561de41dd875917d20fdc83b545782d6067aa28c46b09d950fe03f8169033150ee8a285e48bc714b42f147258e761c92a12c5730b0e0662a07c63708c92f962d5867107661db2243cbe5281e121a076c0ed004541e683c854aa847119431984c6a81f2f8c92d88690cb62f8c423c5c70b1a2c622f1c0cf098d121e2f18bdf17ca50ec24385e317ca2f8c2c685c70bc221a432d8bdf01be1fd4a078bd114a2211c2c685c70bc2219c42480fd26da058c5f487ad2112144c5f08469290d1b2e28986caa8331eb439e876ca82f0ecc0468196a827059c9ae928926794d7e39e87a2890f2f9c5f28be30b8e178c5ef85df10d2196c2c6940f090e211e59780df02ce16ac4b08965163206fc9af819b035601541d987df81a60262243cbe50bc62f7c5f3850517c6171c2ef88690cb6163443593ed281e294406f85ab10da221c43993d312c2259458c87df090e4d7c1d98067108e078aa07cbe327b3171c2c68b1928714b3619a8724a10715c42c2819c9c4b1ce43704dfb8cd61852243c96112ca037c2438be317ca16342f18bdf17ce14142e385e110d64fb443993d310da221c5288067108e078c03f808910d24cd443380fd281e37ec29a85d70946389432786630cd6121423284670ace16242a0853f0046185406481b109920f5434a86870f0e02cc2dc943e9c4b128c2eb896112ca2f9499a865b0b8e1634396876d0a8e1eec2278e250b12150401180c9036251642644e258bae15dc3bc85c49bf72f945f1858d0bc62f7c5f385050b8e178443593ed10e64f4c4368887108e078c5f2858d281e171c2f0887327a621a432d872d0a8e113c9ec92cd28a1211e328830b090a0474373846708d2035c3528be1094613d2243cbe317ca16342f18bdf17ce14142e385e110d64fb4528848701be1f7c2d583b303391f7e5288be50bc62f7c5f3850517c616342e385e110ce212406f857b0b0205ac5e8936d17d21de42e284a317c24f6423487de890f078c1958651061601b42438dfb1c92390c2a287551c8d1e260b381be8bc725844b280df17ca178c712808117c6171c2c6908303222c6499e88590e5a226c5f285c70a4a032425381af098e0f5434a88470f1215e42bf9412a1072f942f18e25282e2f8a806d083201a08347fa541792c2259406f808b010216340d581ad0192008c0b2814706660efc1db8bd125ee2cbc9b6940f17d21eb43d2540f8e821cf4a2e8bd107ee2fa2423c0df0b52211aa03c587033d4ff6426886ca7cf059c0cf53d18ace1352712c0df12c2259429285a926be19bc0a78153093a126471280230aee15f42368459094e228e24f85c48bc72f8c5f28be71146294428585c70b1a178443488730cb64f4c58c85e2a74b02d40d445e38a16037c2d4896112ca4d7c033809303c6) (q (ReplayFast.packedGroup 6 0x113406784c8ab971b1427655c98a4e1312721d5371f9a0cec7cf4e318d8a13d270dc6ab0d4e266a438ce1b1c8621c4851821b1c61571e224844b0b52126aae2d50d24f5570e3c995c18ad206da18dc31b088156fe0ea9553051e555aaded5bb22de0a148a655bb84da09e48d455af8e9256ba716c59f1c5956e629095b4ab6f3b8c78282731d9d56d6226844b290d390e70d8e43218e082c88e54bd8892112ca5e55a584865692ad9c59d0aad56c62d5853d08961d04ad7c16b0b1156b67be83491ee956ae3d6935e8a3314649c155a98aa611926fdc6631bf51e2e18293408f071e0c2d7878aa6831a5c3724d8d9b1a2f1c06c8a549b1b038c06d8a4c9ab716bc2dc93409aa322bc3ca4d459aa23514140828f1b1935166a282891ab556565d98b1f07ee2e8a6b4c60d04d1355e9b689c29a83036c61648038c8a08bc3178802998734a4699828f1a2532e60e981d107a10a9e05482a6906f072441b4cb7997235046ab8217196d32e66b48cb9041a330a6b4c20b044635a2ac7d58f2b29569e30182689b83108498587969aa337046be82851aa139fe0218e7e9a33344c68e826d1a315696317804303cd568e9e1925a9b9335542be857f0b0215bc6e48ce89ae735cc13b8cf8ab4319140fe4ddb8522376aacfc6710f7556763178249007a079aac8c23d2b2137261488dc8ab370a4468955998afe17642ea856f0f761c343b555978bb2175438387baab1f563c661821b1aad563e10e958eab2b351465e82231b11564e06d8cfaab23191402c8200ab1f08a465b558d8c9607f2ac5c05f03f5562660c80db14c130261f883f71811561e01d8098ab0b01640ff558380b207ea6b3c0590c8a07fa58ecb1d1ace350410e8d689acf084c1038d56963b35146c4820d1acd20064008b2907e62ea2400c3f907ea2c723ebc59318d502de40087d7016d560611b80590c9607faabfc05103e555f62eb85d90d9155ee31e8656aaf3014c170864103e155de37c86c8a9131634a44486590ca202aabac64b257555ce2d2933aaae316ac3b6556f869e0d4c877409b8b4e16ac04d488d8062114444680b8853b1a1c14e92e4aadb00bc926556b90821f3a7ddd56b1f760d64867556b86860d047ca5569819a06a2869c5a510853f2635887949f373e6c7e490df068e475a7dfc353067a42f27cdcf9b1f7e0d4c8694f9b86760cf47cd5567aace0d4c19e90d4aacf438c1a391d8aacb3e347ff835320c11aee35d847109d9558e25185130d3a1184261556188ce1a9427a462d892218b401f8464aabf164c27c85e0aabb164c2f3555b8aaa2bc2aacc0d503614ff627f86a72ab21e442af85650bc24ff42695559915622b4426914509a615742f055438b2614149f4508d9dca430414891b2a093424481c86dd211938b60aa85569c3f221c436443d863e10f270dce1f043a084c1148e1a9c3f387c111820d1c593c5e78b90492371387eaa18e1ea09343341468ef49e2f412487882831e2d412614082871d7940167f59005041a4122aa9d5592aa63b4413c8eaeaaa709fcaa955599e2643ac13b9178aaaf555c13d828d216d555e76d82751d7139fe31a81e6806700cc01b802f1cfd19762c6865caaab4f4c43945f38a2217caaa9c291215d5546021929aaa9f0a2c8bf554d84da09cc13890cf23b2539477b519fa33e46b419f833d067647447dc94eb2199552e85c910b04e6432aaa4cebb22160a2c865554786923f8a91cd0cd1d7a0a2c886518386763ffa78dd183237e09b4139827121f248e4a728f1aaa8b09e47c45543842e426aaa0d05506763fc2a9fc241253554f6a9e953f04f209dc77c553fa1aa09fc755553da2c242ac1488eccaa7754eca9e919b04da4352a9ec27304f242f2a9dd16122960a1485555398c6a4942a9bd5372a72435c1ab8f92aa730d541a98fc2aa6f476c7dd835f219d54d6a9a8eab04da3b82a9ac27704e242f2a99cecd22960a0c85555318c6a4adaa97c599267554b626b952b8b5a1782a94c0f301e2008aa93c0470096155aa92c6070c1a1b1aa91c5fb0d8d1d1e10187470c961eaa043c08704aa010c09e54a7a94e4ffaa90c14928a9547e2da84d2a8eb51d40e1551d8ede080aa8dd49d0a6903aea7f80ea89130f3c24483ca81d703ac0e14045838253fc2ba8171038606ac2ab80a7008a008aa8cc08700f6008aa72c04329c9545e05380f8aa2b0c1481b55138b2a4ffaa88c3df0879543e1fe843caa1b15d42c2849aa8d351a49a9550b850a42c2a84c739070541e62e39078a837032ca0d5507868a0db2a82c6bf08a1540e299813caa0305b49d154ff82da0702a7ec6570f9b01c43e6887ca64305349904f8582e23e12a7dc06b02fd53e63588f408ad7173c234856aa9ef019c24b54ad829a52b2a2ac3df03594c862e59320a4db058c9369352a66311a4a2a481fa662152a1b0c54b103e0d82a7acef304ee456a3ffc7ff0fa953bea7794f729ea453c1468ecaa9ef09b414182811da153d613a82771dc953bea7790c11d5209ec85454efa9de3a9c14390aea9e709b4142828122f153c613a8279236553be138826f1d5d53b613682831db905de0a08176a85f001ca1754eb808e53a631c92aca9cf002400c815aa97f52fc0c154d582be49b49fb545580d65152a69c5af27fd4dae3cb936b0bc1533e2e3854aa73709d4140915ca46b) (ReplayFast.packedGroup 6 0x581eb038adf05d22b3ab90c5050bcd5c7e31d84648bef17dc82d54d5a9aa4f7c2d89610901720a44054417882e40a2a2ed45d10655c761778c12ae37011c94d571987da0fc460a5717906a4ee2b8ac16307d206eab89d37524b5387e0e981cf07151b9e70f86e68823104420a902cae23104c831570f83a607441e5570d808e58e2ab1c3ed0b65228eab186bb11455c2e02f8200a73b058c1f9939cae1318cc31886f4829713ec23480e30d56052a428c8510ffa06d2b83c6330d455c1663883f9182d5c0e30186a2ae030f7c3f356ff8b96207ab7ec60f0d455bee0378beeadf31a54adb827f05164532a23c469288d5bae1ee96eaad17172cb4556138b92584ab7bd39527bd5bd62d485270939508ea1184c4971f0fa40b18b8eade714ac94956f185ea0472230c4610ab5576e296813a89431284aed56a38946145426355ffad4621a2afec835083d220644095ff2bfa2922b77c3db0602107ab76d3c908455bae34b8782add3017c07a5327a64e06dab73d285142e0bdc51256e587c25b42b71c5770b8901f622b859b25aa01f424b56e188ae1262b6fc457293a5b76a2d966cadb70bdc20d56d9a4ca5b62af3c5112bce512ab6cc2f7083d5b5e9ba96ccadab14442f656d3848a4af2b36c45f2cda57dab68c0d5035d5b3e34f80d5098d5b362e493fe82971b9c0a584d8ad97058c5c656c982be4c82b63c3032681137e2ec874902d64e2c26f8588ad8b221c44e56c3861a297ab60c30908455afe18682f714cd5af60b4846ead770f8483856b98e9650aab5bc30717795ad63a4840727155ace1748c32aad30f84ab4527d82d6024c1d4927cad63036406d8ad8ad5f038c50b47c18f821f52b55c3f12d555ab61868422ad570fb457056a987c206b2b53c35d20bd5a962cc8558a5ab112c96a56a3a66a1e0ab50c301179d5a7e18183d708455a760af8b8d179d5a6e1f68a6cad330fcc610569787f22982b4ac6a509d95a4e3e987caad231f8c08e568f82de1d24237479b8f361712b46c51f25255a2e0a6881ead1309b4878528da51a2292b43c3f107d23192402c83700a22012b42d68505ee0c0c5e5568598720ba46014b9dad0a30e41848b9cad0b0bbc17b8bbcad0720d4b40c2fb084559fe5ce82e903c559f620e8949128f20b42dc8946acef0fc4b3b567b8186032c0b7567987da0fa46084b8d85ea2e32b3bc3ed187559d642484daace70fe460e52718a3649c2b38c0cd06220ae2b37d1111fc60d1c8f9566d82de11bab35cfbb21b6474c1a38fc69c63181c225860d089a38c2b34c4f50df213bab33c0a72cc559960b58388acc7015407a5503811e540ab30cd651a1e0d1c6d2430f875e0c3c22046ef8dde1e8a3f0c7e10239597e02392c2acbb209c1fb836cacb7057ca38565983f607f4031876e88df11bc96756578502443203dc07b03ea0942b2ac1cd03a20ae2b29c34121c958860e9833303f11ece3d983ff2c424ceab28c779079d593e023815aac9b11bc041849aac97036c26a5649a0ba591e7c4817d1c2559168fd835921c9585e129961704b5559eab38fcb1f3a0cec7e056438e921ea2b20c56f0b8958fe237849ca4db18d495640ed87ee49b2074c0e901d958f613283ceac77159c26d56398c724b0ab1bc1d706c558d60718a94ac6745f48ae8281217558c623984f4ac5f0c7c21c562da8ee2252b15c3591ffd4a8e2b992a2ac530364175811aa4b3057c92c55e3abc60702b13c0ef037d578e0e180a72bc558964d889b30045588e3b993e8ac4315cc9c0561f807210e41c4812d046e587602c8098ac370fe461c56198bb21de494683ceac2f016410156158e4e57ae2cf95ea87470e8c18c930eac274f7cb08d3952a25583e2dc81b8ac1b4dfc0cc560b819a0f840d75609910e20c2b03c2f706062b02b02c41b2c074e243c15601a712107a5c6c0d907da2e340dd55ff91020c040f155fd86120c0c0f153cda79a0db2afdc3d70602108aafcc3f1129216e49ac526d82c2060c93687e90b724da49ad55f782a2056401155f596762fec06d8a5ca99706b4a6581aeabe74324a789158818f031c0d755f1889614f42c4554b8a76539a981c57526054616aa59185050a09b48c85185a39a09e48ad5153a2a60a2c1389184a2a7470413f9152aa9f05940a353d583a6073c1c347df84e2553a03bc57127a901d602a87de800301d40008076abdf26dc4da933c925305ac04683a9033d249e4938929004557b60b48081033157ae0aa8558abd31d243a18336abcf15c42f655e58a3e421e84385ecabc705c40a08022a6431cb4990540b8b22502aa33c16328cd4a7e396929ea71b0fb49c64c0987f230229e7c739279d19762e3865caadf0d5cab754f184da53c29e8c16327a14c462ec9310ab5318dcad4553f8ee64d9aa49c03d2a7d07762c89492838f071c0ee47218e42182c30286c70e461eaaaf0c5990aad547e353951f0f29577e99381b8abbb177c282886d110e1ba2967c53b259d576e27c846909a552c603594b0a62314f422585ab0e7a1622209d3110822104c8155229a31247141379228abb3112422680cf0a5a131240fc72d103d575e2ce86f4abab4cd498253f9889211349fc55d38b321bd2ae5c44d0c1a112c303851f2b955746224844d0a56130a4bec96d13021a9c4be4be3876216ac5f155cf81aa0f8c0d755cd8892))) (q (ReplayFast.packedGroup 6 0x220c4458849228a17942f385ad0aba134a7f1cfe324260d4c88857f38a7614fc39954b387de52cab9fc5072e7d16ce1f385b2a8f70ff4a8083df28aa532c0d781592bc5136626c84d70aca51eaaf2c0ef2bc92ad63cb8ab509b5370635883ef05ea3702428c5012e8a219cbf98850b06306ec0dc85670ad216dc2dc84db156a1e62c17c5012fce54b4b9ec8672e7944f61fa81ef227960b63bc87a2b057201c41d8450b053009c30c982788fe1142c12c2a324d9064e02e80610b12064c2ce942ea87750ec9e7431b875e0c6ac11c1012eb631b42848c809f8f3f1c7e6835b1f2960861f58b8b2a7d607e2d187af2675607639e87ad17c9606e18693c32989606652683270a220c345e386c90d4e40e2c0bc5cb264b1cb440f855f264960561ec83f130270e7420e58118d0e4b92c07c19f0872016411b81feb01b0fc42b1580b933a600e0b5874130056026396865cb00f0e3c20c5805a78a326ac01c3ad27a9158e9b480fd0ac55cf60dd81b90ac25cf2ba2c84901fa5d12c00c307294154b63fc952d109a157426c48518bca179c2d68850afff17242f257fd8a02514ea21886728a54ca6398859d2651533e2c694ceaea71634ba952cd8e8a4b3203ac12100e957b62d495ec92c317444b04b838b222e0a9b0d70f26c15c1eb8384c4aa57164ca9554f788ae117ca4e859b28b605240a892d529ee0602a95c50701b654aabfdc4a50d255fe603397f78cea126abfac71f0e65583e1fc960e9863036c61857c18b624c12a31c11b016a518abc5c1632f15583e07e960f2f815f6e1f483f118c1514e06d85012fb6179c2d885ad0aba06e4a29964a90a31584428560f81b2583abf9c5b10bc9214606d885109ad5da62f2925b2ed12f7e06d85012fb617941f288670f5603f442486a517bd5b8e35e96e2a4bb496c43380fd24ba16e494f57f187b2107abf7c58d069e0d4483c55fdabfa21cabebc7272fad54ae234952aafdb1a7c26457eb8cce1daabf4c62d007e119431b876aafcf1404a214563837206ec2dc8562afcb141caae57e382924edabf0d6af2fb95f7e17d97dd8736108abedc5010bca510c43357d98e161bfc26557d787b24d1ab4ccc092d323122beac41f288620aabe9c5930b1a321a24ac46d09295f4628080db0b2621fc23492a590ce54ac42492a4af9f0e3ca6157cd89fe5b1a98bc3d9262d5f2e4a4841d296b16e4a5a882caf9303f49b487950f2e16e4ae057c78c721ccaa69c3f1105620cc9489369228a534c2b157c58ee60f64be1c38f26ad577632895dca58b0afc96282b8af130f74bc457c1a6d203f41fc856329313abe1458eaeaf7f1cfc3b657bd8e5a5baabddc5c90b1a207aa33c3f701b61404a3394430b5e5ee643385e4a6df4f449b785e4abab575443457b78042003c0ad57b59bf6096abd9c62f24a15ec69ca8180af5f0edc1c457ad8c621cca230d4e908c24ab2bd5c44d08921322bd4c78106a21e1ab10c3352c415e9e3b98786af4b11c4a25534ba696061abcbc3f92f2d5e8e2a0853f066d5c961ed9724aedb0c0cbb657a1872a1082bb6d76d27155e7e3cb85652a3d5e763d6873d0f861d9433883b4af371eb45c8577381c65dcabccc7270fd55e5e3b98fc9285222b42b091452d9950a6a148fc8af2b1c9c9a357938b2a0e5ca615429915a038ca14578d81c6519ab9dc7e9272603f4435978cac63128cb185733ae765ccc637573b8a0a5ceabc0c0692f015e461fc86a91ab61e54456978fa28a4c4cbc6d5130b624fda934c59502be0fdc39c94a71ab616c4934578b8e7249a2bc4c6970f0d5e1e2ce8558af0b1654b09543ba87622b2bc1c75504b55e061cc8186aeff19a43b5577d87f23f22bbdc017003a112c07a84eea887212407e80db037606e42b39442aef3057c0dd57778b2a5b32b71c5d70946144cb71944aaeeb0bd453c577387da06eabb8c7790bb20f3c94692e70af24e2abb7c2f501b23d72bb6c6a526815dae0af9326aed313fc54954a38a7a528abb3c2e9083d5d962e48786aec72e346155761961613e4582575baeb629f42858c6eaebf132426584a30a695d7685d910d04fe3af2377c7050ddd5d6e283850515095d662e49304aeaf128c27856f7adee179abaac3ed14bd5d4e2e38546aea30c341808bdaae9f128c28984c6ad5f0c0418381e2943f5abc50f54a589465292451c53b0bae128c28988a2a5eb175c97a574d8a02036c243c84901fa16e42da84868d77175c25185130d761b2c34e86991711500e283806b2805495606d9254ae8712fc25c84ec97bf5d0c5ef574b8cae5d262289747907621ea5efc50117bd5d1606d9744a8c7128c2879741098e1a94a31574597be5d0e2b384d8a9630364a5846e9860a1ba2ba0c4a30a1e5142b9fc06b023954ae3fc80fd109a219ca9584d48d6f175c35d8b8888d7516c07a44598a26128c35d85d708d61adc5c4869d08b21b2a5c4c615093e2e22b9ec5b10bc106d60da8bdf0b62212443392feaa5b1fe407e884d10ce54b2a43c4a30a26521a0a3c333028d5cce28297329ccb399487e820b22855cee27f8c68a77b15ec0b493bcae731ac460f573788e21622a03c155032d15ce2b99406ae6b4e4c9ef573389f231dab98c27920355cbe7ff820720255cb61f8972b87da30f2b94c5ad09a55c9e1f68c12ab530124ad457258606107ab91c291206d) (q (ReplayFast.packedGroup 6 0x114c540d7470cb129d61e0928c840308fc1004a678552524a1bdc37b2cb1038635880dd01c21e4252bc3a70e820e12522c0412bc528de2ca8382944305ac1c248df874a4c3a334c74107f60ec40b583850b564eac97c862b29751916902921d069a0d3c87c965f1fa90c3e28e8a8128aa147454091a314420f7c1d885ab061e0fec3a0816b070a0e2419a980f0be717e432287330ed50c3e28e8a81234628841ef93b1146e19a454c9315153a29d439c83f71c4a1dcc2e488a711524cd441288df14ce2384522831b061e17ca470c3912739237e53a851d15024c5454e83df234628849d88a3707ee389445393350cd22a642e487730e720ec447088df0f6e2a6caa197891516295cb8880c72679468e3348a990a3a2a0447088df02f216548d18a7507265a9c0a4947ead4f1474a2a8a80aaaf1edc838547fac2651ec51b51a38a3a2a04b5391a310ce4da428e8a8107be147454083a707f64c5454e843b0f6e2a6c3df8a66a34719a4bbb8a988cd314749998a80884b19a48d18427084a46b28d1c669240a10c48df4669886610a421a91a28bd71dcca3f451d8bd62a74533851d15320f64b6d8a210cd229d41d6851d153217ac54e8a6707de4d1439396db1442555c54d85c90e8216ac3b586710cde291454582ef0b26604ea2e841eadb70fbcb5fc5c9289316549ff8873106a604a334d6bf0bd7299c1ec85eb15360bdc28e8a990cd228842ca839d27865b322f5c5eb146e4d3e39e87ad29092a4e2b284da8bd706ccad587ad0d7a299c07d8a9301c63d0a28ec5eb153a1dccb6d8a3707e2168c533986b1156213428e8a9b0d5217b427b85230a222a2c54980e3289114763da934f2ae614745108a9302be50a2c35d3651f922a6c54998698a3a4d3a2f9ca9b2f12295a2f5c5a30e7a1ebc9c08b9107ca299c53a85f30bd62a6a2f9d6db146e168cab98a21072e558c41580fd30be17cc5495867af9220aac32c1750c295d5e2889756adb75b6c5c98a74adb7168cc3283d92efe2a741f58e25115e20d4533838f2db5619654d87b52675019603281feaeff1cf43d79484aed30f9c20c930d30bd56ae39e87ad3059224644887752b555afebe28a9c8cd34c543348a80a6130e6cb604669a80228dc984866914e94c2698483ed14cd4c261d69317153216ac47088df0e7a2e44b5a84070f5a4c2454d85c907b20cd4b5f841f105a20cc9329335228a16e43c285df2ed21c9c545977f01bd19a651b97c5153a16ac98b8a9907b219a298bc7af2ae519a639e83e902c60e3c20e8949298620ac41985b10abe164c07e8823228a2a2c0dd836d01ae4c5c3938349069619a43d68a9b24e65da2334d0710eca3ffc7c683e10cd24942bebc5a50bd9555ec3295572fad6196be28a74b0c70f64c0357d78e82103c3c686cf0f762a64c319861075a3accbeb8a36b0c71dcc54c8a210b2a5b34433936930c61e52a69c82b29a649949b494798abe51e2c31c6a914cd618620292f6ae2305a4040927aad4f100451b5357872e4d5a9f7d23121e209e48be4d939afe1e7c6c9535387e25f249f747fb871e1fec9a9555787de299a209c6290ecd1046b8884130822414a249c05909260274ac3937b02d65642aa9c79f0d91477e8ef8f8120de0d5c82951dfa3be3dfc1a88f8aa3bf0d3cb5350ef88fa1142326c4370645143636984cf0a190df61a3834b1ff90dee1bd837c84030aa495b40638c9a08040318588a1af07bc7984fc3837e10321aec35d23be554c1ad83411f850d76aab835d21de0d2c868435d86860d7486b55579f263e5c1a28f9eaaa7477c7de83491fa1477e1af8359068e477a408d5532aae0a4c13e8ea68fb303943ec8810a0ef41c483b84272079538e1cb94e2b0bf038c0b181ba947f165c51f407d8a4e117ca4e845728b6054403e95f6b0bb0154a8b531b829a4c6c0ee585b8b6252d2c2cc3f12c1e0bd49d7585782aa5152b2ec7392cb96156c2a8353068e4772c2acfcf06763f12c29c20b04364492c28cf8d068e41427e9cfd330a23e841a190d8b0a30d641a08fc49fa743c47e9834723c1613e730847f244911b6236849ab09b6134183830b183d6136535830914c1612e009801901f144f6354913cacff59fc17782fb17951e9e20493810f4e161c42581c4b093187423f80012ad755ac2285237803a006c008941c9cc7398c218921ca283227c8a294889cc746fc8a082130422081c91b8e6303e243e2b06c59f02ae5832aedc0cf2bb55b3e25185132d9d611e0278027020601c2c22c6190c7e120436d8656b0871874c158836b0831404bff508dad86304a757d08d1d5d60fe3bc930110960f3a0bdc5970ace05ec24256538242029c04a954f0045476eb2990d723be0d348ed5653aca643bc19d91faaca70ce4b29583d833e15ec2c085c49a5b34ac69685c4b077176ca514da3af46368a26cc84926d21362c1cc39d264160de1d29296b06b07bc1714f9989da13c423980f49d6716ac3b442cbab661cca0f8c03d03d1014e02982cb03e100ce0198f991cea00d47594f99805a00c47cc50e1a17e4384109909c9f2b3e541a590e4a11b60d4846828105063c4a846d8351dde0a348465835851e0a441428ee49d5f60d47578ea905264232757c2891d5d60d68648eb9050e43aac19c76f12c90dbe39c836ea707143c9c15463a4e6035c18694629117) (ReplayFast.packedGroup 6 0x2a74117823f0c463a6c7448e9108fe01440be956b00e5628ec518e931d1609f474e58b79fce3fe413e8feeaa8b55147bc5731b16e0a3cb9858b7a04609d483558b5834e3de2c59ce1304fe3812c58c7650e821cec19b58afb15e3f9c146901ab15f09ec13b8feeb15b182c399461784d6494430b863504d62a7401380472536081411798ab04fe422c83d98a5201e18fcba4d7490cb162ae8119021203a4004c14847f0c7e2a02c54c3572031629e11f8766b14b422c23f907ab147628c811827b20d5628e149827f20356286c508e8b04da3a1ac50c28304e23f9ac4fc27120356276749826f1d15626eba385f48a9f4944a7487330596153ca9358979a3609b4688588b86ae40aac43d887051609fc80a5887a04609c481b58019d1a3a741398e8aafe302349c757d58d2e5812bd0c3072f415c9e17a8e06ae3b4a24a0d57178b225a2ab6bc3f12f912e163fe88af0ff2213406d8b8497a3169c3a083ab17a11afe35f81c6aca711a496d409d8b360272af2d46f012e00e40d555e39f0a1622a0ad60f0fba50529c7c5ab271d55569e3854aaa1b1e1c9f4d3230f294b6e35892da952716d4549538f8766067a9c0c73d271d4caeaaa9800a11b0bd420f407580ea06aa809c1550b3e4caa7e1c1ef2025319e0df8017003a03e2631c3bb3075317e02a80392ca531663a0838698a31cf49c04c47a79205fa609c73d29092f6e33a9884974f15a437041b987f206e25aac50727d12bb6177841894f30e6c21049b387b241c24d8d6d714f2622c6238c1318c6626c439883513620e341ec908d084526c6b6b8a793116311c6098c63313621cc41a8b55136207041f2908d2fe126c65ed96d714f2622c6098c63313621a432d8b552bca2e9c4d889b30aea161c0b38aed18b201ac628867525d254343b68727089e1eecba9840918be154c0224c59b116311c1ce8e0a97b75b5c53c988b188e304c631989b10d64e4c5aa806717b605740b38aed0b2a0e740c34bdbadae29e4c458c471826318cc4d8873106a2d540e083e52dde5b945ed481f8b96163c40f4c1396aa5b5c53c988b188e26c44d98c1307c25aa406381af016a0104af18f8507ca10247e1908d01ae5fc441887e3023613dca224c13b12e5b5c53c988b188e31641f78c1298b31dcc5ed83db2ea2107c41593690f2a1a94af38c590d62304a5aad6d714f2622c6238b552dca2f6cba883db2e2e318c2d1981f0bda319c27b851107e25f5462c5717adae29e4c458c47313621cc41a97272ddd5b5eb6b886f18c55b5eb6b8aed3116311c2ca96cd10e620d41ec839d0846582c5ed82e918255b5ea368c5f2bca2e9c2d5941702924edc4218c62abcb622c623988714f25794576946d18be5b5c631925b10e620d41ec839b313a1072b6bd88714f257948698aecabcb621c53c988b188e0e84b8e8b551826627c0e1840918ce5c5c62c95e518c61654b6b93b8b13f621c53c971d16aa622c62389b1136603bc0738c592e2e319c0f2815d1f0a507cc1c8c5eae2f622c6238c1307421dcc1f78fc92e2e22bab8ed88b188e5c9cc438a7910de5c74633988b188e0e8463185c929a64ee4609571d82be622c62383a1303e318c2ca92912e3a1082c43d88b188e0f64c43589db116311c1f2989cb10f622c6238307313e318cc438aed074201a4211882d105e196c9c9817f029262840ee8c5eb1430814080988b188e0c1c57683a12bc20ca41da8809217e46840eb83e117b5621ec458c472fae4c5c633839b0ee6108c4169335310e1e142e58c5f12bf05544af8e2cb10f1c9c3969886b13f622c6238307313621cc41a841f08460f941d08aed313b4bdcb938b54b1371724b66925b10fe165462f8c51278a2bb2c4bd81f18cd624e2b096ccb117622cb808a78b117622c98a8c66b117622cc488b5531262bb42ca96cd10ce583c6095891936626c41fe83df312e6242c4cd1d310d1625e0228a45035d62560a497bab127615cc48cc5f2666318ca9093b6b11f16ac06180cb311a01e45c3933d26f705949bd588da606067ac45d33318c5622606794130355621eaf58c5eb10b169c24e588389c61b22c40c1d3039e0e02c13c61d304d61fe3bc8409079d3996c3f90a1042e3992c3fc1d504463992c33c6a930ce558ac3ec457098561ee919917d05aa44eac3cd2fb2b3e1daac3bc741075a16ac97c87690c565fd2c3ad7a3249e1c8c2e2484582d221129b9d37327fd61ce2c79774b0e30cec8f7586f87c20c9ac36c015003603e2c35c1d303a20f4ac0cc1990496066aac3c16b0712067c0cd80592b0d603e253933caeeb0524b7f508daeea4232440c5bf01650bfe440808905fe2ec41828a4285ff0bf417f8a84ae0740ac19f9028adb702bc07c56a79d1a040c703564588fe2232ad7c5d92b5d550e0b4932ea8ff51fc7f454f184fe42a2a5dc5f92e0551fe80a82771d194ef60b293bca7571c441934bf98d521ac45fc4bcb979e2f2a9cec3c7251948162cb94e2979f17bc6fe8bcd0b46607c3dc85ed10862f3cc0c8088a3a7196c0ee50eb8f6a55ca857d33301113f1e7e394f329e2453a7e3d0c121d609cc85748918dee2242444cfc7111259128d1c35b219d43e61a291da9fab3f5419f835521a13f5686d834923a52a7612192a892cb01e4047818f12c92a6e2819744953316ac1d98bd0951700a430d847f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x40b411f9298806b00d402f8e9724ea4a6202fc66d257a18ec93b4035806a3fa47438ff300be12f47fa405f85a6017cab58e0080bf1b6c16984310c3212040728f2f0c2e017c7f282351ff60b6419342358c7a195c43c92b505aa20da02fc23500bd185e102821700be3f92072c06701ae0294027810b01c90b4e30c8101025a048c0988e011e5e3fd4052804f0db603961698ffb05b6133c931861701c90b4e7008f2f09020b4c7f2823508620c8c16cc6fb1ffd0b4e31f82170cae2194169403585b23a1c01a8ff68c2f20a43ed40359fd210c412680cf006a0caa16cc83f2062223c746402580a609fc13987bd04d6185c01282d90ca620fc7468655206920fe11f8a9d257a3a6a329cfe91fee10c4126803506450b6601287bd05b204fc7fb8653089e3dd419e8feb107e21f61ab8ffc907f18ac36ec71f0595194e3de82d900a609fc74381a70c2d0b66012861700a609fc16c8e9b034e09ac02194e9211e416c1ab8f8685b3014c13f869504d601cc54e980080e709ac32a40358e1a3ffa012c61700a609fc13987bd04d600d423f847b05b200940398653257a4a6c01e8de08ca708fc1228e0680e73fa47438e01086201cc73942d985b2069c74342d985b2069c74642d994ce069c6f042d78b3e1bd2012c03508fe185c02982730f7a00947ba8df714ce3dea012c7bd00a6009401a861708f611fc13f8e871fea09ac1398fe900e640847ff4025806a11fc30b805304e61a5401282d731160b5c53383571c150b5e81d8a671c2d01ce09681311c1d00d630b805304fe09cc3de803500e63fa495e8e8c80e700d430b805300e609fc13582d7257a4a6c53392b7000e37842fc81ff0c423a2216bc44f04fe1a5413592bd05ae132c74a8427064214b419142d785a20b6416b8e891d3e55d4737417d907e21f4329407380a61ef41358617006a09fc74380cf064210d47ff405f814e048cb7483210802562a01ac61700a609fc3de805f005600d4964807304fe09cc12086dc80e709fc13990171c0d017e30b805304fe09cc3de826b203a18fc02f8fe91d1a400c02182311c09017e80e863f0c2e014c13f826b1eee1ef4029827304fe185c80e805f0c7e380c02782050c463a1c7f28235027e114442087cf00e605f494e405f8c7a18fc10286232aa2380c8088e871e5e3f947fd812300be545c2718ff50db6626c87750118c7e09ac7bbc23f045e401c744804329d240440d383571eed554631f826b1fd23a3479a9003039a010c053805f046253a4815903b06ae0cfc3368f7b205217fc0a18022a5a7069c7bd52c99d0e4a760d38f74a04310d49d54e03a042380c1178e00a04308dc1208fe4a03b08143119748a02f09ac7f48e8d007a0914702d4e92056069c81d83571ef51b761358e011c0e378411f80431c1653a40d38e1706ae37da30bc62300a609cc13e87bd0d2a62dc8168617040a0904121822f1c1a41a48048625805611fc31f8a81304d188623f802b3085185e34a87bd0c4262da2fac043046709ac94d40538f7a1a541358fe70bea406402998a32036010c144929d2029014e2fa90190c2e407402987bd1fce1a5413580250c4a091411f8e05310e08ccc5a98008c4b4094311847725364adc0058047007a17f43178f791c0a40847998839256a18922fac7bd1fce1a5413585f5004a409494d804706ae3de2310c26b2aa2628a2fac7bd1fce1a5401285f50c42406a2fac2050c2e407431187bd1fce1a5413585f5004a2a74533822f204a408470290010c7e62ac54598b51d1517d63de8fe70c2e4074311805308ee081434a826b310e4054c00804329d24094336862f20421b742fa887b107662d4799c03525a5185e3de8fe708c309ac34540538f7a3f9c13580530d164072029c6950f7a3f9c02984611e6608fc30b901b20320094310c3512049185e702844f004a40943108617034e3a2a799c4610f7a3f9c1358f33153a4082799c7bd1fce09acb8d80531c0a1ef47f3826b253240747bc95511d1660a441c92b52536002c95c92b7204a17f431086258696405c19b836506e640040f9c0510c7e085c0f94621b1523de2230c7bd1fce1a5413598873002010c94d8695310e600480a82892036069c13587bd1fce1a54c4398010086014c7028f7904664074230971e846709ac3de8fe70d2a621cc008043202a53a48128621046620fc43e862531511956317866c8c4b081411882472002408431f847f0dba195a119c02904d61ef47f38695310e600402194e9204a1884969847f25924082029c7bd1fce1a54135803d2b3a408430c98a5310e4054c0086dd0512406ca7490253172081411990010c7e195443c887b256a20ec0298f330242015404b95eb034e5c7c7bc8625203962e613598b3807a4a6ac52c7bd1fce55fe1359492aad710c4739c24b06411ef613c82911d161a54b988e730f7a62d23f9c2390fe539ce13c8e72aa8b04c41934e739ce640943ac90269ce709e434a973105223a2c0d3835f2a891ef60ea8353027f3fb413c9018804b09ac95c94eb0c7253a43368205004a012c01e8e73310e62cc54e822f047e55ac8118f8920f662948459649201e072c05184430c7e014403987c9256a1ef4abf813f06ca07ac825556b84fe3de480e90212032400423f982902fa014442087cf00e539ce102826b1ce6600474e8e971bc2) (ReplayFast.packedGroup 6 0x3e527b1c449089a57227a8cf631ece0d9c7a84811ab7e2042960d2c1218642c41388eb098cf059c63351a3a3b64fec8d18fd4a7f7476c1a88fd4a7c3024c33a95c6a79b1edc5f253c986a640fa9d3c7af0f6a283a9d1c72d26914e661ca830908354db60b393109f9b169c9d749ef941626dc0b9852893d7112422684c293cb0e84b6049e1873a26fe9cc96cc87c70f8c87289ee92171de446ec5d5294514a63a088dc87c714a44f0877307c626fc7e6896d1215268e06a97aa92db164449ac3d92d1514a64f283e3137e112422695d30e4e0f6449a87830d2a5eac26180d50a5225b4b7589ea926b27942cc8fcd12160f8c4df889511424da441a953f13461d049d19815126949762ce87412be1279687289ef07c626fc7e6890b13ca1654b66886726d254fc4d18873106a21a432d81dd302a278449a859d275d43963bc85d9294541e639e948526021eb4a924fcd9f9a268c83c89ef07c65f144df4fcd9f9a27942ea95b0a0f33f3498b89e49f9b112471689e107c626fc29e844b0b563f344f793112b5e059c4d1925d12693f362248e2d13c20f8c4df8e438ee64a7a5f1d5371c860cf41a390e491bb17542d195f087c72f8c4d188dd13c218442ff87330e5a0f8cbdb8d392b610f8e5f189a307c61fd448541f1849207c21f1c5ff0c22237439989e10e5a003c0a68fcd1f3e4ab41f195589f9b2f8c4d183a711ba278439685ff0c221ccc0a68fcd069a0f7c7e84be397c64ccc4f24be391ba27845f194ad12152f8e83c89ef11ba18442ff873317c541e646e89e10b1a4e9c485872d26da41e449a814926594e9e4f0858d26a305340b08393297d2636b9898b6929f0fd4a8448dd889238b4010861111ba0cdc4d1933313ca11241ef890b07261654aeb95b30292584c49a83fd035e0f2c9a8829b28e9237698a89ef0b3a1d049d18935274e1124716859d0e824e8c49a933313ca112498a89ef0b92242c2ca815f2a26219cad980fd029253541cf894f07462634a4c88dca75f1d049d153a787f226329d1c5db02e657c29cac1490fe94c6e2e085bd0b114b262c993e0a5834b04141827722a14b06773826d1da54a765518b8101b6328293dcead1d9e09e4782527787be0f2a610cc790d56308293ac2a92571498e95993189e67186c23f8f32a34f49ec2d493faa27b18e4bfa51218d021a8c2fc863327221b1a805c3e5146d401e0a48fc382c252aa6f0c1051bc13b8e7718ead04da3b3a731d1452ffd10fe39694ce87335b342af86e084c70ff4131839912b203ac00394ff087d3816a6c82690c160cda21fc3df283606ba131c1e306ca07bc1fe82632016078c1fe836504c60e440f7843f200d25e63908336887f10fc3d8843f086e0fd40f183fd06ca098c0f781c301de1edc5fd8c071c0a1b241799120887f078c1fe836504c63f0a1ccc1e3276223e41cc801b039e074c4bc843f12ae07bc89983fd0862536221fc1e312f24e8c2c381cf03c652141fe950f12ae25fc21f83d507ea398a4bcc60f039e18243db87b112f225fc1fe89570d8a44f2892c219224916ce1cb85b2a34b0bdc739512fa73a0f42847c421279228fa83fcb8d1581416e18683eb1f064eba22dc49d0932116c96a5039a69a4dfc04a50318412469a810c39d30b140763a0867107561db23a2c745066a0e1203ac075076649e280bc3072fb940461d2945686df058c413836e97d7140c5f54f878abe4f327c1d36910921a9c281979e9d2f583c5e14e9581264e3a529c89714a52fc6aa0904297d70fc43538f8694a73a5c98b957326665f5c5f987b5011213dc5f88f8314a614445f586a71d2a2cc41f88f87970a036cc184e958bba3a5c98b8bf326660224beb84f72ae61ed45f88f8314a614445f58e9510560c3497b83e507b2106c1c78b9317a53a5674a8bc49f07434c74b4f7785ea2f2a74bc8971d2e37f45f84e97912e2b1c999808910de294c7bb8b31303e2fcc2d185ed09ee144474b8bea9eef225c7bb8f8317d53dde7bb85112bce17c42f6879f0aea07027c1cf7710de13342ea81e50ef210242bd81710b8a5b6c0e14f77a666022444b886f14a60c3436785dd0b464cec2f6851117d62f2cabb83271c0a40e274bc15f01b60fc45c281ba9d2b03745e54e7397161e52737c3f9179538162668bf90d56301a701c39d281137de2cb93a69acf102cb2147f781b613f4234815f0fee28fa447d52729d121e61c7976890cb4b04c1941a183420f4a41fc387047a359a32ac5cb0ca920a606d952b2fce5cf23f0c7e1234a44b410390de8fc31f84862820f21411f86104821922351f6e2eb85888fb300acc1347bd8b3a1db2375d12f043a445a36dc39d263519562c7854a8ca70fccc2f46178cb6533a16dc5410a76532a16cc03b02b501d60b381bf00ea0662169c59502c25e02131d58b038508d65618163154905f607d8f5a827f01ac3f08a3e81cb4e54a71405f8c521bac35140538c3a11ec36b817d08a100d634086f12879009634a87bd00be62dc029827f1d0e00947f98d131a2200d41df92d8806b1ef402f8695316e014c13f8e87006a04fc0d38f75067a3faa052c0a505b6133c3ec826280bf00d4012805304fe017c2308e9720ae09ac02194e920fe069c1ab8f8280bf0094029827d0d2a09acc51888f20c900d6012805304fe09cc13e87bd0d2a09ac01a98b720ca)) (q (ReplayFast.packedGroup 6 0x113430685ff0986131406a86a281a31b3c30685ff2ba20344aa848dda74e2e446fe8a0e8a5323740da843d07c61dcc1f8852902ba50a46fe899691bb0fc40da843d0a5205741f18beb11ba1dcca1488c8887b06d42d183e3001e008400e8017087a37f4b12868f136e2fac42188d091bb21bc0da443d87d2058c20781b50b9e0f8c00e843d0d1e266c20688dd0ee254fc48488ad11fe4c4c1cb81bb26ae597406d83d5065a2324b0594d892131124716898f0f33172c484468f921606d221ec3e301c60fa420781b51216005c3038203003a173c07f81b507c61834366840d2a563dcc7a78e1b059a0b540f788dd141e3d747ab895506261a3a0dac1b5087a4394505443d8f3218343c68607087a1b0c48b81b50b9e24f41f1801d002e264c07f80e312391e660da8773121e271c2e7893d07c60fec4c9978d135d10f648b81b5121e271c3b985cf127a0f8c21e83e507f6264c4d780e302c61ce4a1a8798887b06d448789c70f6e245c1ef878d0b9e24f41f1860d003a181c00b843d01ee239c06d89930d9a24761fc8f72922f06d41f186b11325243e0da85cf127a0f8c1f8844907b2243c4fb8e2d2b66244c0a4815f073a6054afc882f0abe5cd2487c7730b961cb442b889526d23f244c9490987b24e8a32ec5031709173e0da95410cba173c63389129207009481b45cf8b9e06d4aa0865d11ce0f8c481934f14161dcc48489af0e720e5c6e049098bb64ebc0b9925d0b1624d44fb4903836a19742e7954111ce103c1f1860d0c0e281c281907914161eec36186a71052490c4d78fcd0a691dfe48d934f122d19762e79541036a19743bf8903303e27bc633891b072e05841ec830d084620bc9c98a3f112e277a481c77f0b464e9c99d477f8f1a19742d193af07c618343038c670efe1b3c361800f002e225c04b86a7061a140c224907d1c2a243c481890907d611fc7c193e2921f01ac4d08829872e416a3bfc78d081e37f4498465d8b464ebc1f188d12efe23cc32e8dfd11d91976a9f88ab110e1a9cb7285ed118a13dcb6345cfaa82173c9998dfd0b464ebc1f188d7133e272c28188dd0ee21de44e795750d4e22ac443878b2dca02222e7c1b5138e0ff4aa0801d002e3cba26cc4d92f71126e2d3849a8a3b038c35883f92a5a60c20dac1b52a82147445e83e311925e5c32e451daa8211242e788b70b2a147446b96cd10d2196c0ee830f0b3a1bd4ad993af29b625f228ec5cf116e1654b66886710d24da432d851d11a254fc32ed0e511e514762ed817324ba077428e45cf8bb64db49d895b111e6235cbe288d086d30f74bdd41b5836a005caa0801d0b9e03dc1f185010bba003c01086070cba33ec79e95b104063cc43bf85871052243c49381ef123a0ecc9f08f370a6a0da49e6981d081a3cea487c3e31052197400b9541003a03dc303860d121e439436694f9136d243e28083f328a520a632e8925130a20a4872899a905314041fb982f10521a9c4c5956b132d1dfe1f185cf0cba005caa0801d01ee181c67d95b104063cc42d5860d26221b34af88f411c361dfc28086b105be251450788292ad6277a3bfc925130a14047a187531e6e0da4a29465d81b6543a2e7d54118cd06d60da83e30a02439448d85cf121e5224434933521ca246c487800f0042056c39696a92eb20f7447d45cf8892167437a87270b921dcc2f28869266a5d643c083dd0d2a268c47d41b587c61404aa08449001e008400b8595036a1dfc04b90e530761dc42e7859d0dea56cc9d792e3029225f42f388670cba4da44ef89a126ce26ea4bec3df07fa573ca3a465d80d6008497187270ee2112c434886b266a4e4c6fb817f02ba4c6c3a685c90f0a0ce472745cf836a550400b83e3003a25f4a9383e308d2173c32e89d52fc919760da83e30a0219724eac873106a43942ca80211f2a27546bc89b712ba267cb7783ef130935e6435939310ce058451f8d79072e14dc4e14d7982c20e5c42f8739139d27561ef94ca92fb14044ea9899291124c64d88a0f2f8a272a3bfc1b50b4e4ebcab5800f0c1a1844010801d0c0e17fc87296e50d861a8cbd58931034e4ab419b877f12fa09a44c6477f8bfe003c956906d1ff60d04826465d8bfe1834b7286a32f56181c87286c31262069c0a4983b1af225f44b8906d21221dfc32e4d79aa82007400b8d7907fa3cbe07c81c29af317fc30686a30bba1eec84a8025078e0f24a3a4931b07643942ee84490c2217fca2a95b3035a1eec1df87331f1a41441a59096836b005caa0801d01ee0f8c28085dd001e43940da80972dca24c429a8d792aed24c6280893101b637cc03589df2f2e262a498c931124201ac7078e190f6e1c4449683011c0d06d630690e52ad6005caa0801d01ee0f8c007844d0a7a17fcb72957701b606d4ac9897d0b8a1a8c79f802507823ce414792ad1e5d55de280894512822484353888b0f1555d635387390f2155ae29294bc8373038c0dc55518892113429584c4aa8318342ff95d92b9a5b943515537873a57eaa95c6b107ea3dca0dac15f01b61404a9681b4aa4f03e495340d181a21a8aa92d17722aa0a04859550f81ba24927b1c0cf1ec537066e08992a97f44347948277232552ae99197a6a90b09c47515231a2fa46e41399230a8135784a7595d29f2b112422680d52fd93d9e200989097c72f8ca9b833f0692) (q (ReplayFast.packedGroup 6 0x82c05d47d1805a0a7468b80a3001a2f9c68a80511a5634447ea8d2f0416120405dc0bb2d26214a130cfd51a2a00b405180bb0fa2203c1308d349fab344413b82911a2e0a7469842618cfe0b541304fd1842e0b544024f9f9f3e16227e6c123199d3e7e09581230b7e13127cac5890256048c2df84c70e0e34ea402c02710093d8ebf987649ebb009474e902304ee3fe27abc59d0b113d3e8c48f2104ee43fa15ac635056a49427a1d80313553d06873833d21b13cf60fb838893ab112c06889d513121af427a462b8aea18ac9df47a9a93e21aa2c1c5830f5118ae315876c9e772e1c0cc4f318b220d82444c76b03e22222797d6af303a5d42789d3f11c493b8eae086e09adb35b46b1820b19912c6e5d083f7163515166868dd90a8a373a683c253042a078a016c02f005a341a37cc4e30df2554a75cc57b0ada067a32bc61f041a18fc32b412f826604bc15e4be78c862f9a16cc53b0a82064416c4be78a7e14f43148be68d031bc434086c6901716fc29d94228d6715b4b20450d82161432320c6412af2202c3594ea784de3c4a741ce831d4e3b2c13e8ee49d4f0a4c13f914e9d073bbc8ac827b236539feb7c95b704e245ba73ed6f92351386670c8283051609c485b4e1999f63ae41368eda99f709cc1428ea6970b0a0c1458d5893df0d54c38499b87b24d124cbc6fb0f75264e31897f2931f17e42fd86c4931714ec2e24989802e007407a4985b01a219a3d0c5830f4213b2273c5d70aee139c2e2494b88424c2c3ca48899112252cab78f9706aa3f424acc9591faa476a4acd0f92345252e444956f069a0d447cf49358e821cf42064925878e1712429c027022201c2286ccfb08fa20f4429850c923b3b8c48e90bf04e242b248ec28304ee453247fd8a128fd10567f88fe9082a3fb2476c2b1064d23261f8986685a71af4ad5411b81a2046c28982d31326046c47694bd1316141c48e88c891db046c4f7899b05a6264c476898901a2112c22684ef01ae175c3b994bd131655744339369301a54fc492898502e656c492e88ff12da263a476c8ed123b576408d48ed823623b4a5e898a91db232416989930236141c3db908885a7046c08ed86901a1046e08d981f05a5046e169811b2666262208dc99b01a20b4c225844d0c1a181c36284ed0a2e262c5c288c9002e00745c780f5001e046c3ee9369023a23fc04b806b307638643b885e926ce4ebc4c2411d82361f749b482d3170a266c00b801d171e03d406885d702ce1694af8873525ee60ec1f287710f25046e1698b85132e39f4068844b089a183430386c509da145c4c584f71192005c00e8b8f01ea035c08d811d016a01ac47f81af18c64bda169d54111da252c4cb899311920b4c4c5893510da221c43993d30a16247406b83fd2b9e4bdc4ac88ff060a5cfa48ec99701a2113422584f50d4a1e2c48e494b91da007400b80f5262a2e3a169c99711920b4c18289592b9e23b248ed5cf12b10b4e46488ed132e007400b891d05a603d248ed27301a10b4e2d389930a16112422583fd0802070c97b898501ae23fc92b886b10e64e4c9e982d3023a5fe44a548ed923a263c4cb8993119239fc4c5893510e64f4c47684491c5a3a0c47f80d72e7d24764cb89931192262473f898b126a21cc9e988ed0a16007400b85c7123a3a0e8728b8e9cff264c4648989132e142c06897ff10e621b49e9888728c5247606b80f5023a2474b9f8067129623fc0b3938e91db23b44e5898905f2235a476ce7d132e0bd44764e7d85ee0c34464445388fe114a73dc1d7177938c61f894d29c371024c1f4e15805661226e0c5972805071e01b81c687c7165c1f14d7987fa544267dc62321dd0c6e3db831a80fb3d8c03e44558c4e1152633c2a3258d017e340805e97d70484b334939889a24e25c7ce3101a12e16ae580d0940f0aacad242b7856e39fa4f7d5b501a12756adc80d093474fe406849a185ea0bac044497da576180c97241f9b10207e24aac50324a9137e20384de92831654a6a493d82c6597249cd77b01a124d62c99720926316549ef4455806e11523dec7bd0e652476995887e922f0c345c784210b6220cc8a294c48ef71dec96641c78c4e54140e3455182861544024815a921f0a141458e868dd70d1c1a59110844f089c37590c5042643f2375c20d040e470a113d143223608748504215844e243c870820f042a431a113c2270dd60864110911c844f427484d82272145243e103820d2061242e2fd98ac9213551c7d048dd815a070a445ce7d1d060cfc73d46d9a092222c36a86d92115222e81b86d120691b0e2d4808b03311a3e1a393c88bd707942c393008b9f03bc0e1452987de17aa27ec4ff11165f3221ec3f928510f8e27e9330836b1ac41f7879681a306d499981b50b46210c06885cf036a0f8c3068dfd0d1e181c3618945128224b435388bd0a0610f429483db2dca2482294d6e5128218342ff89210d461a5cbd581a7245d10f622495e12d5224e449085cb07b61a5cb6380f7ad8a5e9a068c1b501a203dc21e890b139d03de3c680d1036a173c1f1860d003a181c00b843d0a521ed44e586c30d4e21bc07b88d701b63d02294c5ef036910f699981b481a314a40da85d5087a56c42e783e3003a005c46e86cf0d1e034407b88f301b623cc48d800f002e242429189df012e01ac6f949098892) (ReplayFast.packedGroup 6 0x135e3728883110a212499a93d709ad1a4e85b8588895312a4349513f83de44fa8eec169033d476e1cf94c0a3871d9c39d8732a35758b498251a3ad8a1e2a8c4d06320e210bc816517f8a164dba8bcc3ad0e823aca8adc79f20d943be87794c493ff27fc4fe8022a2a3043c815442585ca10928a7c3d9101d08261048214a29b038ca23514b8a4a024c5ed514387ce07bc1ca97a1105620cc4119145278e4ffa87fc3eb21fd449631786390ed53c5e78b82a71ae1447627a80d0a2371cf43d55111929e306a87fc3ef181d43e61f58595083a43e49ab50fd87f21aa4be450f98b5e5172877c30d2bf943a61ce84228b53023c2d4473787ca31420d2c0fd0347219cb66402982be0fc43b998150e521cac1ce882b105a20bc9ac894901fa5b5c99a93930abe1cdc0d181a52ef25e9c9a593df0cf6013c01480048733583c43383992d9a22b42b093132931438e9b3839727e543863558ae0a1b71dcc39c816307ee4d6c45388a9266a20943c087872f52541a863c3f901c64b6a862d47b07be0ff4b874be78b4a2f9a85bc0610aee171427396daa153579cb6d85c48d7f1afc22a5059808200ec09b4fd1839a074c1ae4e5184fe394255bcfd1073a0e3c55b4fd197460e4c55c4fb39f6646ac1a591989d5716549b9464d8c9a45bc93d827721c53a9e07796270b0a128c82c4ded81a2175ca514965aa4a259413a8dec92cb3a9c8744195832a25924f7cfd11d560a144f74fd186760cfcaa447d38fa6477486c835523e53f1e1af919c9d573aac85e828b21a93eae84b835f1f191f4e3e990e70692484a768d5352a653b1eac5958302691fbe793834b1df1089673f8faa8433014431f94fc841f11fc7e84209841e0864ac88209235a081c899420984124492107d0e7219a08941078e2b2b22429a10cc7ef1ca6086472447ef843e1fba753d52504de43126f6d17704da46ba6f1cde31bda09d414090149bdb3fa41378fe69bc73fbc80d826d205935c6b198d712d1246e26b8d39b04de4332276c44b089a13b40684d6f9f8e35bc6b8826f051242da6b8d0c904fa42a26b7cfc729e60a3caf94ce799ce436c8b2826d2341339e673914d050242b2673c27504de42fa33fc64b1a0d029633f80a48427339c10982111bd9339e6f182291d8d33766f38ec1042e3bb266cccd91afa337413d8d6e99b3339c6b8828719b1339e138826f19cd3a0e7418ed1218e09c475350c79da245e41438eda9da30a2414582731da141368268f90a1635cbc81e4ef5a1763bd486650598a4213ba7e6d0591f99428e8cc90cf050a4762823c02520b93f367e690bea06740cc82350a1804a408c8509036a047009481150a184da3fe270cce19121e3fe41418e9c9c333fa4b918e8c90a73864429509d807a5674a7487669f5b09c47d88fb7067e3eca7d4c28b22953e9e7d38fa922e20d2c8af4fa79f4e3eb419e91629f4f0d5c19f8fa6a1130cfc83e4fab9f563e941458e76a0fb456c76e828b232139fe73f827104fe3ed273fce7904e63a0273ece7f1cf941e644786f49deb09b4139910c9d9709b41418ede9d533bd4866485390a63aa414894f09d533aa413c8ecaa08f411c8615059ab7a416282dcebb04e242e282cd0ad04e6438a826cf9f04e63e727a0d8551e823e82824c0930cea096a7dfcfbf20923ecc1a39198a0930d4c19d8fb09f7f42fc7df8f909deb457413b8ef49dcf473c1488ef49d633ac47735047a37609e48a84d47867e351a75ecebd219a09c485d4fe38516438a7e7cfe31f9e0d541ab8fa09f9f3f3c1af90e6a06740cc879826d22fd40ce139950aa06318e43364fd584f23ed27e6d5bb22993e7e7d58fa5050a3e3a7cac27104e63a14a728fe09d633c641428eb09e530b9491c828505063ca27c0d08b20f611ec8424e99a4ce52626f9d52f2ae6056a6b6c6010c261cca697c8830dc934ae1e592e1079d34561ac90531fde0d4c7c043599a2a3fb41ac8f7e9a2b0d341a78f7499934e84664835b06a23fb2664d05f069a3ff2663cff520b20cec82347a58e7a1e9258dc34120a120064008b1b172902160428196821b037496d40bb821a02ea2d4c5a9286132c6a0f80ea995f1724bc44be782ce0662576c77907a5214e70c90c922b209dc777480f883e20ac419880ba6d245141cc47d386760cfc88847d1b10e60023e5c7cb0fa242c413f8eb08fa30a4413c8ed28f973c64879827722fd193693d827f052242b2311d61904d1127624e8623233a0cec865462386aa0cfc85e461f9dc20cfc779449da35642fc1a4919889070e6c57640758b5601d2158c59727da4e4ca478482853b10245f042618c4600c4228410d84c2043408a8df284c3381c0858f34817740cc707810f1d3102de1da9370805b00b41f783f1168100b661583ed16d900062c48fcd1f3e3e542c4812b0246049c2df853b098e0a7468b80b7005a01244058477093a4eec0bc819f00020ac40d74001a4de049c08080bb1992028c01380010f961f4c05c40019ada000205dc24d0c9900b629d812b024e048c2df84c7005a02de15692ab2532090c24e402d824604ac2df84c7053a345c0938101017649bc130802d014634bc6888277016e187c111924c84c332d4657835f1326331a05dc127196200b4091812b0b7e131c14e8d170146040413087d1101611dc68a8051025604046958d111faa)))) (q (q (ReplayFast.packedGroup 6 0x2a12524ca492a922ec23ffc15f30711ef653794ad14351dd62ed95e28c4f3e140e240c18c4e3ce205cc0a1017102f602180d52535000e05e80030181043e63e94ad15f104260138070820b04246f581051be90426084810f1ce119ee3b3935f0e7a1dd43de46578cf60b82313c1091c1911464d8839315f100de313803708a25d1c32b40bf8d1a0a6a05cc027020602e2017c02f0ffe55b2017c02f017d0a6e14d94a88f8309ac02f40b9aaf21f0405c55e185424b9aaecc5f903fd55ee368957a911b044444655d384d649b2ae8c6192c890bbe20782eeaadf1904ab755cfae0a2d62ae6cc45183a07bc5d755cb8ee639ca995c39d2655380e2c88e02a9f300a4982938930292e761cb816126410bce5ce8baf19020bcc60e52e5a5ca53e4640830b175d4b9654f92e515055626135832a993f613c9164c2d993e1aa46164c9f993e1aac61d5355a8864d5255cca1b15e201b455c4b3f967e562406c80e314fd2cfe5188b5b01ba2cfaae4c08f24d5571eae984bb25254bce2fe92f2a09b409481d82711d413f5601290909f3f41347cf826d1fa957060128f889bef01ac2cb93ed272637daadfc865070d56f6012906aab770a0c7f75475a0d651d47f755b984d60c9aadbc53b04d63864adad709256556963b99716842308448534c2d8d4e30b27f1c2831fc5564ec59929b008e065a991d12524a1223e9918e2485fb075c17e8fe885af167c345888f05ad56461fa8e24a87f0fe40dc86b1287d537e7438ea11eba0d241de8e8ea8fb537c8294c31898e04dc2538b8697570fdcbc5483f876205ac3a0901130ee20fc97c495581b230c232ec65d0d4e2cbc4aa8569109a22aca3e406f9756290c0378a7c975701ac0348baa9833564435486a718315646b9c8c76ab07128cc3e54b1893e52c2a32c8a9104a224a80ec7b7203937dea328df68edf14ec3b7442d885a10bc8d055778e5a31f279ecb2b05ee2ce23a5c74b1e7955be51682f7147551feb3b947f16fd5556393877a9eb739040818f5a94830ba41808a4097d309ac13682711fde2fa4749555185d20c04534554985ea2e7aaa3c30106062a8aa9ad3f915460bd461e54b5a96a107a177c2ef309952ce17b94b307de4fc2a64c2e92ed152c6a6683ce86df0fdc1b750c5a7624312062c0c52a691436015850c99f70a2c67d44538c3a114a9fdc38d27f54f6e10b9844a6631de4998462b8b0e18aa0abc59f02ad4f5e013982a8be718142f95381a7ae5ed2249c7ad270108f611e849294eb0f8453a53bd8b024ef2988c5092961153e31c854e9ccb019c73248658baa225cb6a88649bc35324b5381091bc119061869310899f4f6c59d42e1899e0b8432054098d1650225c5c0dd0d620fbc17a9463171639cc41585650b6a59d279dd4331e7554d629692a0aa6713842c4552f87723d72731ce6310653cee0b3935d1e754476225844d2239509e97a9426aa5b115c26553e187ce4f84a9f53f9861a4fe2a95c48b0131549e9a680968343127c0d0861492c702444b15043a0ea3fc41a49042aa4b0e74498551187de2d1aa87d02920760d247f4550b87de28b2a83c3a1168554161f38b44a9fb0e5c48bc3e9122d1bce3a094fd0b3a1dec3b5865f0de61bfc24f861504ce5feaa7ec59d0e625faa167c2cf30192d260af839d12912cf659e83eb07ce2d22a4fc66f293d4f3ebe289b082af055c231526187da5b62871c3eb21c540e629d90389c7f612c71f44958b46498429184570aaa1cbc3aa849529e51a4e2ed869287430fbc9e7418780d20e840c354f9861a5ada349c7410d251dbe3b794f38a764ca4a78c49f30c952f629294bc82eb1cfc9be849f02e9536697a877d093e4df4b9b54d5855e0c9aa69c7410b3a0eacc3c54c58ee64f2e9ac841d0ad2157c9e554c187425a025dec9b1187207bc5de54bd8cde5b82959d2b30d45528e1f682e93025527e04785333109523e1dc83bd070951fe1f783f1168951ee1f783eb14bd51d61488e92a8d30f9c846546387de42325c5cb8b036951761748a68a8a7266408d8022a88f4fd453d5435a86a0bd4b50543594ba0ba4536543198ca2efc0f78c3aa85315d42c38764a84719c41d5825a95270fbc35881b515263f229e4d3c914322b4c9e7c2f5101d1a4e34992a6882f105c81f42cf859e5b5a985c1ef222f35dcb2c911694431d045105255a79e4c2c92a540582d201e40cf50f99f0a06fa7c1c39721f134be28186a71f0634baa01c511289501962c4876f00c94fe617b8a6ca7eb0f9c53653e38eb241ba9f0d30b09054f5e0e781cd04a14f36415882d1046196caaa53c987de0fac56953c781fa4da477153bba80a152a9d3c2f730252cf65ab83ef1679469635483ef0ee646929d1c6a907de46929d0d37707ce2b829cdd69110610e5617d8394a6e70f9cc09514d89f645329b8c51128594dbe1cb96ed29c54d6ec4b8d16a66f4c04204858703894cc620483d2825f04bc0cc40538c7a014a995c38f15d5275622689d4a6374cdcb6646c78c0a1b1a1cac39508314c4617a8b46a5cb0c341848a46a5c30524bcc52cd8676350a723ce47042e448a3fdc3e90ff54b1e17b96c282f737dc284817aa53313e458146c78c161b1a93dc3e7187149be324864b0b121d8c1c4525da8d22b0a92ac2f707ce107a079cb1901e6008a926c569147d484e417856927e9) (q (ReplayFast.packedGroup 6 0x1ac70587591c2d04fe1818697027e2c141ce8aac827f2e4c51a838f2c0a0f941f381c10386057406b8ae1027e511a257c53b0baa4ca49599409081e511427b87272bae12f4257898b07820eec0e081c302ba035ca418ad114ba294c1ce830d027d28d653d95e715dd1ba651a90d3146a5f5c27b8a51262e16944a588bf07aa5b5429183e1158a2cec51e8b7b16da1a5cbde872d113e227442d88870caa1ba40a48651032e0ecc5944ac5a4d6159c3968ac5071a0e3c0cb8a7b17ba314c62d81492f7a163c06d8895090e5bfa562caad1589159e18797db1802326c2b396ee958b2f3c52e96cb17b928d64378a34955f1a5c81b4aadad3e4e24b754a9b9536220a474c1dd061d159e06d8503105620b447480fd090e4cd42b395fd165d28d62d187af129622fca2288972daa28d45598a27160a2c2c23484f707c22b4447496ab2ddd23a606d882b105a2124243933511d2592a51ac7b5141f0e742d196d5112e1ebca2283e1141e297459d8a530fee2fea507c39d06061a5cb4f8a0f105a20bc25f84bb0cb64cd49c981ab03ba5bac0a4872702fe575c187806b1925283e1f0840f073a40dc82e832b047e1d647fc909306920d7c8258f89077a39424a5c8bf0f6a252c2d293172fae49ac5288a0f141a329c3968a351702059c9f392f70f122b149c787590ec22a8c5e092d7060e472cac58e46946b49ac4d8838f2fae13dc98b85a507aa0fa486996d515464d54650494b929622fc3da87af07c2301a4a5c86f117e1ed41ea894b13620e3c44b87af15462c5c64c830102c25bb451f494b917e2e4c4b587b5112e1ebc5518b171702511494e8c9906020e740af84f7027d22fe2d18843117d24ce1f895f2917f0f843da83d5117e2e4c20785a31186059c5f393e725ee1e24528938f02921d841f283272e360bfcac59325304221c45d248e98b5a5e22461c8c317261774be291a51796297c46191a52f8a2e4c4b58ad3061a4694be28b93073a108c418888712f63032461cb93279d22fe4a5926b11d222e61f085a30ee617541ea8933117e284445e88b9145625b41ce83030d2e5b5451a830f08461a9c415882d105e20c49b493352726221c24a87912dd65b1c3718a330ad2157c240934a917f0fc44b38a15118622fcaf9496787e21dccb92882b105a03f49b493352bfa3b8a499c3e10ee617541ea830d12ce0fc44b580d112662a9448f8b3312da0e743538b3508461254415882f16624da49c9924c92671dcc4998aad0d4e140c4bd8883110a21249b493350f22468cbc4493381a20c343b985d512da0e74211882d105e20c499a9393110e5bac393897b12662dbcb528495029253ec5b2497b8d4e140c3c5496b8b465b524b3c30d0ee6107c739882b105a20bc35380fd26d24cd49c986e10ad2157c4bd8967155a2ccc4b693532dd5259e3b98ee30b625e24564896b12ce53e24bdc30d083e20ac9b486e10abe15a44179393105a4cd43b98e730d4a17544bd8aaf12422a9448f896d073a2cd4847849516612abe18685d52f7a5bac393877b26a623d455788f729e611c4a0153538e4e0e740c1934b211e052403496a516464bac5b3497b861a4d4a474c3e10f6a168c1ea96d511d125de9a9830112f62b3c4bb95f2a6a74d4c20f86a5105603f49b486e10ad206ec06b975691d323a41f8951091d303443b985d511d2584c558893f167225b41ce830116f24d6424a8569211e2daab09d3e910566054b778acea7d303f49b486e11dc615a42d881bb01b627a44f394f9161123a651288eb11d257cc51d51a38aca5ca24a5c3e10f6a0f549e7894b14a22d3c92a982106062f3a5a7d7d709ee14449f4830d169e0fc4b094b4f969e2cb45a886a723465ef2b09c773083e39cc41686a7266a2f54bde8c54a7d31dcc5278a73145e0c3c35383f127d25ef24a5c3d50f6a0f849e785a32daa252a573d7c5149e286446788cb145e0c0ca7c83f10b625daa4a5c7732f8a252c1868ae707e22d3c5538b2d0d4e140c1ce969f2c121e2a573d7c50ee6107c739882b105a1a9c07e9335169e2b9c5ea93f72bfb16c4bc4494b94e628645178a4f0d4e0e741f8830312954936926879094a357ac0aa8a50a64b172c99255f3a9f216c45a454438a06510a5e2c503178957c6116811eabcf01ac70955e38aee512aa41c32710a54eee44a97c0a64b1dcc99245d18ba21ce4a41953ea75b30046498301275938de2e593ba9bd338dc6f44e51834e3d7271bce511c6d57660e085750bd95746b07882b28c5489e0128e1294cb29a45358a6309fe49cc5324e399c72489a229c02b08a552e6090985ca44f489c72c847f243d004600894b8ab4f353c6bd828319c955b6338866f01315526006801f02b5104e3188412a4e3032499e81ac992b32749388c949dcb09ac1344105820a3b92a6bc06b1c190306060902ca65f11fcc4d87d8a5db015c99752c3807a58e2084c051021145ee95b929b0bf6535a876c77525d9434619180cd0651397631d804b25860c4c9564e5ba1da09e48bd4e57800e576271cce392442120472b4e3988f611f472d4e219c42397413c8e389f2f3ef4868833d1f2d3ef619d83531f79079e0fe81fb0bf2001c0f351198b560ed27adc1fb03fa0044ad34f578a763d5a050c0a102065742772cf5b1dc9390688c82171c812926396830e85df2924177984d05e2) (ReplayFast.packedGroup 6 0x511427b87e3147622e4573497787e25f142438ac311722b3a418d7c51061121e1ce848691870fc43b996ef10564da43c98569128e25dc9f44831954e22e455847e3873a0c04afd882f10624e4c3f195f102fd14be1f0804507aa294429788c280af015c02d8e2894a3294400b95e494a357940088007002a015487c4883aa7e0ba49f8478b8ee20f4a243d3eb090d12f63b997c2895f1ed457c4487883a484c9ac44518a064c7a09fc03b29c10116437804480c7018c5b18c7918fe036c28197bd2e2e121c44a40638f16140c870404587c2168cb6a8897266601141c6813f0f6a0f540318a8518de31dc2578b61097a2e4c22844af8f5e32145578a5128122be403583e306a63802031d3330f6a04fc02287af288a13dc2d196d5071a175425784bd17261e440318a1b072629ba3c8caf315f5018e044869707aa018c3c544afa66604fc3d7944509ee168cb6a8897095e28c45438a7d14fe1dcc23490c714c112be09f804526661ebc2d196d50112511427b83d5071a2ec454d88970d2e1e443c58c71095e2d8a3c8d3330f6a04fc04485a30baa018a3c5c7730d2e2b143c58883110a21249b493350f225e9c2b285ad0b96134c6394af38726312254dca1b15f62aa4579897b0d4e2a6a5d8d6d5112e501ca2b8bb1032e054c0a49457033e501c0688bc5139a31c463f93030b1e129cb7f877130792f163b98b4b18e6207c6344b4b8ee625ec4419369178a55d406d8b4a97631a5c61045e99d321efa25ec5a527cd01163d7804480c739441939514808b21bc25e813f26661ed40318c851392272c2ea83d50b4617a40d38be715f2569463e80450db30eec3e344bd8f6a018c09f933316c21b64a2281a70b4632141ea8aaf097a155a557cc7d2aee172cad2930515f222549359369275226c236cc13f26661ed40318c8516c21dcc2d185e90a6217b463784f70a3e31dc23490c7183d17a699987b530de4ccc3da8063027e0f842f480890b4632142ea83d503561b6457c95a518fa5024adb46d98eb2022452883b32aee2ec417f971b03ae432a2f4c063027e1ed499991511509018e43787b52666018c2f48759027e1b64a6a81a72d4a2f9ca2284bf07aa30241f08089060a2aba631cf8503811b663da933307c20c9c36c4c198b961cb479846d98bd2018c0d59333183204fc3da87610eb20f5436c95c712d63024a73942f01f23782562c6a723451b661f0808903562b141dc885324a2263c36c4ac5958a511260cc06307c217a43da9333288a1d4c2d1813f0baa4bdc3c4816707660eec37c832705fe42dc2c4896b1832363a562cac503852eae1be904f06be3faa5c2c3272065018e1f085e926661d645c281a72d4a018c09f83d517560eb40678c08984328c45438a6f061e4ea42e594aa970b0f845c24c19983230825c2c7b52666511403185e90eb2168c09f83d517560eb41d58b852b8e14ac6044b858356022434b8b8510860caa5c2d71b011217544298a751b162e1467a4bab827e4ccc03180890d2e168c4218a31150e29bc3b990db0b622eaa604cc09150d018e1f08062963f381c81a82231fd12b16c4186d880c74ccc3da813f00c6511425f8ac489af56945ae4063827e4ccc2f487b50ec21d643a9944501120c1408085a30baa2b1434a94bb2b8e225c28881ab2a72018c26b8b6315f631c4257c4af18f1018e080926b07660cacb538b1f10e25c2c67f8062963f2c7c5d18bad1c8e2eca562c089060a04041938aae8bd32b1464d85e9266604fc3da83e10b464f9ca2283e507aa02247098c63034e21bc50d86972c91384e2d185d50d2a39444378511150e0c3c53f87730b961a9ca864c63835602242d1944518c60ee473e864d1c260c9c0e680470b0e4d7409590f89d23382c74881031e6d326e99987b50b4604fc1f080890bd20eec1dc83d5288a2b1464d89351c2639ccaa28fcc9ce744943364e1383564c8c3264c9ba88a1754728852b09622a1cc1e8c098ee6384a562c7b5266604fc1f08c9b011117a6999813f0f6a175460495d9038217a42bd858707c202247398ac4a2a3382c8a88e90993704041938c9aa3472bcc870d5a518e5434e518830f2d92286a604d445181214ac99987b530dd135e1ea87731c26434c3b984f707aa135cb8b8c73095e31aa26bcaf515e6172c35380db09ad434e5ae9717155139ce931944f2565391e2e590da98134ccc09f87b50baa0f8404485a31812326cb7986971ca22a1c72392009ca314ecada4e47ad2e28c2604c3e1011241546048c7f16c65ef444f885b03ba2bec93596989813168c42183e101120f543b98c091936384e1879717143530261f080891812326c5184c09a4d6302264dc30520552f062f5840926622cbe42581c2958b1a5c82e4a3587da251a4a5d563261a5dca4a3c69706065c9499388bf8b62251a374c1a70fa112be03583e31c26052425f81aa827f21bc374894b117e1ed41ea87af0b4604fc9358a5102ce2f9c9f392f70f124e3c1c6876107ca4b5c9fc958b08360f84416971b266a21c40f197bd177504fe1f087b50dd21ebca2284f70b46252c45f8b932daa148c09f84af146a2b445ce8bdc946b1cb4b75889f113a216c44381dd2d8e438458544af881e2c441878327275904fe37487b5117e252c3d794450a4613dc2ea83d50a764ca495984af027e2b4452e8a53073a))) (q (ReplayFast.packedGroup 6 0x16540af97b12a253b2e26182a709893af67f5833d1fd93aa614591ae8dcf16543d044858a160c2c03686510dce55842424ea586165282178c2f126153a6604991a69ad300746b4442d885a47f2723c3551ee938fe2f981fe85f30c2c17c4e31880a5c3a709c6a926d503c62d5866f298e022c040802301e212aca304c9b81ba326a444c727029222240ce42f985f22e5a702c50118ed371e3b088708dcf177c28286510dcd36368c190509aff562c0df4cf58e7e50aa56ac3f515a9337629d92f492f338fc4bc4c9b8a021ac426c45838b060e22610c6750769302660484ff25313026584850515f92fe63ac8fd297cf38146954b2f85ce60d2446c5eb165e61fa23ec47d11192f3e0229052978b0ecc8244bb1869a3ef25a5c6192af510b6214842c94830bec5204ae7819e5a8a562c04503592ace2eb94d88d2705cc34941758af205d2097c167025d00a61ec8028892b175424a4aaf8e7e49ba4f7c2e513dd086610b82188be71cfc2f94aa987b24f82553c57d216d084e1098cdc900b085c4024315a9da416a131c3150632098a432c3f110c92a6e13f8ea494430fd44474a0f91262b02243c28b090d25ee7948ee7247125de40597a692bf10d483b49559d523b2c75e48c38b1a0c3a405c8951016227a45cc2e9101d220676f829121751b8e34b82ed0dc521964158e3101fa4da42d885af2b8520c62c687a08fcb0fb487747e387da4e9a3ebc58d0fad1ed60e981d126611e862e4931a8b0714ec2ce8064847b128c11e454b88164bda29bc3013025135eaf58c7a847b1af411e87a1305912be0129094847b1af42c19486845b58a460b411982324f42022c0450bdd062e3a0816b075a0e1a08cd30d300d015ea46946a808b21bc3d7804500ae036e4af97d680c7016c941404587aa1ee411e87b500c6015cbeb85230a2212bc27b804500ce0f84044818b09ae2a1c6388c7f18f20c142c785cb0e5a5ef406d889f0fca216c08c822d0a95135ebeb851109ad062ebeb851101a2018c0d987b50fea03ec0c544d78d2e06cc6108b4b18e6391c62044af990a31bc63e8c770ee6163c40f853708d205244b080f78fea26c202bc7b900ae08f4257806303660f844b58a9b0111018e02b823d0f72011403197d712be0f543dc823d0f6a011402b80632fae148c26b851107c2022407b823d0f720f8404497d70a22034429187b5008a0f5497b807511020f941dc81a7154e0c9c1828e1310a5135e6428c6f18fa2d843b9881f0963052403a406389622aa202bc86f02f201142ea85a300c614ec9bf9329112e025c00a801702ea015a031c7af008a05e425887b5047a1ee41ea8c0909ae018c63e44d787aa1ee411e84d702be1f8c022406387aa1ee411e817907c225ac031808889af135c5b147e380ce502a07bcb6116c628c45ae8b5b0d2e172c07b897a847b21bc3d7823c8a5f175429745678b324dfc02b809688a3069c3fa423d8fc65f5c4af889707c21ed44b5883109ee08f402283d512ee114451e8a5d152e2a4418797bd112a21248a68a6c88a30f54022823d0f6a1f8cbeb84f707c220c44b5897700ce0c342288bcf167657d41f688b888a30f54022823d0fc65f5c27b87b510620f844b5889712ee257c0338a0f08a225544614451847a1f8c3da8831112e5f5c4af83d5008a13dc1f0896b12ee283c068806707ca0fa4228816b0fea0eb407d886488a30c342b38c5b2f7a51642284a0f96f62db4bde872d113e2ab442d838f0caa4e545ab497780ce2a8c6038b81253a551cb9588b890631ee43da83e10fc65f5c11e804525ee1e241dd80550df254d49d5883091031ee4beb83e127564bdc3c486f9008a01541dd83b70baa25ac44b90a9297201d46ba82d9154e4b346bb48318baa346c85447e3808a019c11e87b510620f84a2284f70fc60f544b58a0f144e2acc585830d01b65aac45c47e3962e2a8c3f18c0690630114258c89714a108f6437823c890f0a44861423d890e08f42d296d4847b121c44b80d10f721e343da88312fae17541ea83e112be1b249d580fb12ee2b9c0d3818b081a2ec41ea8aaf1589062e0d3804503160644beb895f07c2225c2d285d50e825fa443283b707760e1cadf823d0b7e12c42644865b0061d040d388970b4a2884ac3838925620ef4432888126792b9e1ea848710621ed43dc878d112e0f84beb895f12ee03ec9d586c90fea10345738bb1979e2fe47b991bd1b1a55ba573c7b5090e1fd4beb895f07aa2b9c56249778ee61e341f883ef12ee00b45a198730fe912c697984b12f5a17142bc876a954f00ec0e698b3154e01fcc074b4f99b609dc6a14aaf86062abc6bf84b1056a17141e092c095cf1a5c18183e12fae16943dc85d5035612cc25f8ae7077617142bd8d8b30320caa573d7d7035612cc022869707c21ee42ea8aaf1b8e0caca49824b0b8a43cc90083bf0676478a562c9b10f326084180830e955f0c0c34b91ba954f1a2c93684c892ef0fac5a789b092cf05ac1d4819a91870c3445cd39b083d20c624397d725ee1ee42ea83d507c22e4c1dc83bb27565f143da89b1234a4b1c5e789031a364e1a297c5232dbd121e022806707aa0f8429787b50ee6121c4bb83e1167222e4be28b2c890f1ed41f0804500ce0f5441888c3090e259c512448787e21dcc24348318f6a14bc41887b507c214bc022806707aa) (q (ReplayFast.packedGroup 6 0xd6c602934f0e7a300c18694ad07b2147c211853b0b3a20bc9c98a3f17de527443b87be86b705e4044820d166e2e4c1ad420d841a103c0d983e317b1083610685d9159a057c0d9897312ea5ad41ce979b1806252cc1c83d912da147c0f1853b0b3a4c7498486890ab21dec37a882f029218549c9817f08ba5bea106c40f03660834602496d959a2cdc0af839d081e25cc4ba820d07c660e46028bd90a3e176439e83ab080e5ad4bcd859d2562300c3df8559263a252e3608bcb12962fda3dfc7790bb2262c322c4a72bed0f8e5668b3702be02241cb83e926420f6428f841d12921674416882f0b6216e499a93930f0a1c9c2ac81490aaa48145f7420d811208341add7c517b108363b98b3701122b344b6820d0a3d047e9d2811e86a30d44106851f2b4a2b321a8c3d5041a0e9c566851f07f610ec3db8c0317963ca43df420d959a0f8c1ec8089074e0fec1a8835b03c60e7c0f1873107aa16743458bcb07f236ac86e86450b060d043aa91d523fe0dfc106912a86b7057c1d18fbd14b2300c2f48bca86a30f8c1ec808907f61674345835b069a0d4473790f686b716741f183d901120e9c1fd868b1cde43741ad9202919323245e543e38b3a2b340af83e301120fc41ce8949083a16c42dc882d27964cd40a4865d8ab2143e393885687c72b341ef89712b66575c39383e32aae143c2eb95d70e6256cc0ac859d0a7625cc4ba8e512e022accbaf80c902dd143e2eb859d2936394428743e382922fdc1f1949b18061a9cb808a590cba140cba293ba87c72fdc5f783e32e0229624b8c45707be25c4aab8c0292e32b345f7970114b201ac2849415179525be27f8e63084520662e4962285c7036435487bf115622b440c931305c63dcca4c45adaefa499cc1840e18a020fbc64d85af0b5a04342b280e09047117c96a92ce8fbb4a24a0e451f8a3e208c5628bfc8a3f25bc5658bc923a6208c5fe8e07166a37f4a228bff14a6057c6008773087a43f45fa87dd0a3e4c44187496f9c0e2cd44118bfd23c6474c600804512e225bc1ec8dfd17fe2f2492a95d117ae0c3c9d9926a9c0f208c5fe91d318021dcc022897112de294c0d681af008229141f2944509ee381c3c48167029e035c0798bc92ca62fd2703c82317fa478c6fe8bff008a06bc4b8896f081e5114092830f061a168c99d8a5308ee2b2c528806b2756381a8f1c823215e2ff28e9c823303e2ff2695c4091119208e695808910462cd45c98bd723a63004a0085eb08121de40f28acb038653fc2ba859510960f4cb6692e310e65e7441a8bff0b662f228e9c823166a2e4c5eb8d2b234f5f140444d2b90462cd45f6c3fd07be100446ed5011a5623745f34823904630048d38bd724d22b2c8e9808907be0ec41fb897112de54242c98bed2e22477693881aea3a7208c60091a72f8a2f5a8e5cfff0eb23fb28d3d1cb1596057c2ca882318025b3443380fd23a602241d391a7061e52645e451d3a3962b2c2ca96cd10e620d441198151801472e4118c010bba17248e1808910ca0fc44058089075a16ac3a083d910ae1074393839b22f21dacacf81e2a3870eb40b585ab0e8240441fd88df071208dc2f94823904646f698a8088904746f45eb85c907d2058c4b8896f07b20e3ca61841d129259f42c5855f105620b441985b90d2a208c99a914506da1e14bff832d0e4e124c5ff891709fe0c3c5738bf4a37b5e6c5ff85c907b22f241f682f721de604c18785950b262b2cae48beca34f100459a83fb07be58bc21d8bc917fe5e443dc8bfca34b0ec4c4751a388d213e42c9815f254a5572247d23104de0a248c9448b8916123c2c4423d8a2608f285dd3ef2346443413e90baa34709d41479192a3070744a6642a5854a52a2732ce651c1d35ce6b98d649bb735946ed8cf8a2a321941f8841d1fe20d5483a513fa27e0a3c1468e9ca27f3a1c1498ff89c8f391c7bf50e1a90a409a242c0d70909240e481826f2045431e1a48feca187430c140828f206d430e7f482891ff142de68a92e1199142a67468e9305023a1a418c72d106141e61759188a0ef02b4452505b8bb23942345c68b20f141267ff909505223a8a604d49d18113e4e2ca85c91dbe1fc41a783570f413506397877a8f5319442ef85050f51198e58380e315b909663318258976359ac5d8834f06723e4a67ac0d91a8115c62b88cf4a06b13dca7b41e183c2077cb10450f8a1e560a7afc6c91ebd40762d28e1126793ef62ce901c91d316744744f7383da05741c34a95873e5e122f9c7410b5605acc1b926b071217ccac2465394d2194c54a4e138a16384a7b1d895061d39a61c995210305392633197be9c67470c3b64083810658fa708c07f23b928b639686548ae315c451683f51c2133d653d8a3d07e629b258fc5252a591cfe2d38cf4843f441c906821f1cd107c60f885728ae30fdc708421b8ae216140cf4211963e086c70082291fed081e1038e4930a608420fec1fd2b4259642fc873f1ec5081e7248e2b040e38ca724ce4930a643320fdc1fd03f618149684f3781aa5564962804705713cc6b0889309e53474c45349bf829226fa30bce250e5a185c4534ee787e644fa708ca5f07f228ba10ec16328ca4ea210dcb1f043a086c7084b1ba0e22e3c7ff924f16352e3e838962b1f1926264c48b8e8b071d042c147f18b2a057c3f895129dbf) (ReplayFast.packedGroup 6 0x2f0c45283a3074e348c69248c587be052424483a303c62b0454a80c08a3b1be40e981d1123e23141f883e512ad069628e81a492af49dc044451d81da147c0aa86f908d214744a5cb2b07de0d8228ec0c107e249a41fc808917860e9c1ef93b5261d11a637c94af15490696076851f02a205640aa80c1118a11a40d288fb158203a4564851d09f216be03e8ac6834b0694234c0ed0a3e05640a880d70df203044908b2b01d22ccc358807d166211a427c92db0b5e13620d2c0c10b2a035c0d29778918b03b428f815502921be406088f9123e49a4b9d893112b60e343a093d48df303b428f80c10df24a243b988c50b2a5b34433936912962574b13935d03820344afb83e512ae3f244b4495d81da147c4a581510292030437c88c50b2a5b34435939302ba05cc0c0818300ce25b40e183e52a12256c4ae839d2e3a1f740448427026925b60b9928901de039c06895f70726256a4a5c0c1118a16543b980ed0a3e06b41ea88dd8f4223263939786918b1be4a1c80ed0a3e1be43df9289283e04040d9815502a223ec47c802326ba05cc56185f310ef0f7c04447bf8cc206bc0d688fb11f20544b8e46f990ee1efc04486f90182618450a8ac107de26848a748778df2176c076851f10ee2314561859f02aa1b6433048c58f7e469a43bc7bf01121be497b881baf8a2b0a3dfc6f901da147c80988fb21891be65f68089018216542e496cd10d24cd428780c10b2a5b3443988350b9203b428f859d01121e342ee855902921be4a6981e307364ee4755806914991be606085952d9a219c9b4953f10e620d452783d928c62f0a322c0ed0a3e2e4ca368a2a8be703b428f853b01821724a9f88a7266a17cc47d88f9154a28542ed941f25121f7442b80eb07761c9c2e2859d0c8a15622f9c0c10b9203b428f850f2bd503b607680891c860302241c58d0b8e4ffc4398835061a0ffc877447783c65abc53c43ffafde10821b6c58d0b8e4ffc43593931c05098e1d3930e838f0ff45f340eda8aa5f8c060c0ed215e03b443780ed038e03041f8826306da5f5c50a8f77179603641b7436d81da071c0608dfd14a60ffc52d8bcb0a5222ac426914d06d90ffe07680c11bfa06cc2078f7717960c9c06c8f350a2203ea1b6c51114a9098e0768dfd04c6296c06081c7073a2322131c1c7018240845e5420da5b206c2060c3d901da01140d6820d01da294c23b81c70ee601142ea80c1154a168c4378a2b26ae349ca6b8b2d28de1d049a640c181da21bc0e38bcb07de03b402281af14a611dc528826306da0ffc2078045142a168c6fe9285267617b4aa28acf01821aa437c91b487ff0fbc529804529ae37f41ce8a5b0a520bdc9f8436d948a395447d806b1189098e47c94d7118108361ec81c701da294c06d851f0b1e1dcc02297750359071e20780ed038e083456890eb04c60c9c6038bcb05ee01141ec902c84c721bc076420d81da071c2d1897f130201141068b3b1726294c0d781ad0bda2f74522812502c20e5c1f28a5d286a423a106c0ed038e08344378a5c841b071c3ff851f073a03b41ec815f041a2fcc3fb8a3f17f64e4c41796ad30d2301a106c0ed038e25fc4c08494838f607c076c1c701da29641318b37041a0d86b80808884c72e4c0768a5917b2098ca0f851f06c230143cc8bed01110d861b681c7159a03b452c8263283e147c0a6859117b20e4c2e5872d06c210241ea888c86db03b452c8263283e147c5ec81c7159a0cb45e581dd10aa4da4ac88bc11809098e0e38acd17b20e4c0b080ed14b24a244b9897501d60f94131935d00460ffc60287391c4a229c454865b104a07741b6851f065a0544a1943ff83ca098e4ba80ed14b225cc0758bd904c610241f281c7159a0e4c6028e25115e2fb441a80892d0a0f6420d42638af615d40e38acd17b20e4c2ed80ed14b20ffc131831d01122f2c0f183b52cb207bc89987ad155230121ffc0ed14b225cc4ba80eb037a576a0e3c0ed14b225cc4ba98890be62f641ff83d5166e03b452c946d0a3e5c04a1c808902920fa41c787990b961cb46028bcb038e60740f181ef279a120a0e3cbcb0e5a172c1c783e901da296460196852c0a106c34a882b105a4f3457388491036196c0f78bf7229a0d8c0e3854c8be725cc4ba80ed14b205aca36926b011e1fd403c933d0b560eb43a097e907fe069c253945b0252523c05943ff87fe06ba2b1cdc7040d0ffe07680cf14b10d468ad907081db03b456683510ac62f642f983ff1796301439c93b1166e0f7c4b98975275222a42d583b1104a23843df81e28be74ec459b98570a3e0f7c4b98975262a16ac1d88c050be61efe70891dc8be74ea4453933507ee078c2e595930e5a0e44982893d068243722b1c0ed159a470c1a8445d82d60e943a0926b0be6024cb0f435ba0aa418c83a834d20623fc21a8c08906a22cdc0768acd06b62f2c4d083d9271a107c2d885b9105a4cd43c287270e5a57ac28f436f87b2107c2b1882a86b70d4459b808907da2f2a1a8c0ed159a2f2c4d09401180a4bdc1f2986117b202241a1c38f07b23c4a076c35b01da4c5460240ed87be05e45f68b3702be0d445ec83f7072651dc49e836f28fa1fa40f68343068a28fc076817f23b62e0c5f7858b00ce078c28f83af0cea1a2c12b43e387fa23721adc17912e625d4044820d166e2e4c5ec932b02c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100e9e2949d08ae23ec47c96dc86b7030492d8873106a100c1ad807b154a0eb40b585ab0182103c1a68101303a2ce479e83270906142c6bd83e5235e1d2c26f96b525025942201c0c1069a100c1c690b7276e1cb40a4906f206206a2201c0c124b621cc41a85c7083a606c1f6979b17990d6ebf081e2869b03041a683598a3e5f8c0d6434d80d201ec3308ad0822f4f145f9407b86b621ac9c9835b084a0d3403d808900d2030459d93632a4901ee03d92a701ae0d64212834d0806147c03480c110e64f4c21e8149035202d4a4e8bf300d6141c08b443d80f60d34044839d06b21094201851f00d225fc4c0810102fe01ac5f9859b0bb605cc29d96b9254e1d047ab948b093e2a9a201c08900d203042e3925b10d64e4c1ce814d1d561fac8ed806b0e4e078c9758bf2869b03042018069084a01ec2008b3b06b203042ca9455035e052421e856f0bae34a43458bfb1a2614041a696f6887b01a4a2a814908022cec4bf89810182172476f806b17e61d04064966c884b01ec20396b52ca21a34212853b0c4510960608403a38e147a1acc07b00d203043f388c114ba13cc98a8a2b06b202221d7d8390a3d0e0e20187b1074e10ea1bfd3770a3d0d6ebbb80c081db4c742ac40918f5a41c203dc0ed012201ec04480c11a562cb41acc39d26c65e1218cd3dd165906c60e981d10ef20f42076c07b01120e5c0b080c10b2a26fc0d6409180f60224060859500d22f7404880cf2d9a03042ca886b2726538c0a481b0812301a404483970182058452e8dc117e61654b66886b2726538c0a4949d018216549a8851e80f703042ca807b2d9a21ac9c9816101821654734407b80d24c545ee4069818203b428f80910b3a1a2c03487270ab2052418c835900f633241c69784863303b428f859d00d21c9c18c868b074e0f7c6644069863203b428f806906fe60dc1d383df035e0fec234835a86ff01a41ac807b8632024437c807b071a0ec41d78ac3046a078c4138a0e80f701ec076851f0b3a1a2c04886f91a2a055456182350e721dcca388ac086b30f7c18c407b863203b428f807b30ae2852034c319012201ec060859524d201a452783a70ee61e841ea81af07f652dc1ad406980d2024406092690b2a5b3474b886680d303042ca831901da147c2ce868b01220e9c3b98f932d9a1e84033806910ce21ac1ea835903c6583c9c98cc902921cbc9ef834d0672344c7ff8feb0eaa074c12b811b06fe1dba18cc09101820224432981501120c6404883f10182219403d80ed0a3e1e342ee8a1508ee0e0c39394d310350e0e044809107e2266c06043418e4e266a18cc09101da147c06095eb02aa1c9ca1b9346859f21941f8841c81d361447ff409181da147c37c8091154a05543fa8b2d2f8a615c044409181220524167409181821be403d8a2b01d22cc4bf28869266a03b428f859d0b920242167c6f90182165403d8a2b01d22cc403597e510d64e4ca2f8b2d0a0e05e4076851f0a7637dc8ed844f0d7e575cad9859d0e8253ac0ac8e011a26549a074c0c10b2a1be403d8a2b123e2484076851f0b36117c2aa8457293a1c9c0a481510ee65b343d0886b07aa4e4c0d791db0192078c01186752c990246076851f0ab21c9c42b9455011101ee06080910b2a03a4044807b01da147c1ec877311b9024607480890df202440808aa50c8a17cc59640e980f65152048c07b01da147c060945501120fc42e4880b0b3a197203dc7e701da147c0aa86f9059e2a94a5783df0df203b428f8155059e2a9447c8341070623ec0d383d500f616040ae815102b20304044886507360e3c20f81e315860b940b7809101d202bc5648ac113161dc421e4091811203b428f878d0182177409d813509ee0244563955d10d2534c99a85c90a1d0b3e060859500f605740a483df13c202220d2d39310d65b3203dc14901820694462807b06320f540d382cf0b2a057cb9d92910302019c09a82e5083e257c04442cf8632069c1ea807b118a0694076851f02aa0d041c183df01820224432839b083e078c17281350276024427b8ac72aba219c1678ac087070f54060906120aa10a4044836190ca10721a0c3d50df20e341b0823515861ce4afc8876863301ec46280ed0a3e055418c8341071a0d84561893d065a167434594d10eb21cbc58d4361871a03041d3808910ca4e5a1a0c0ed0a3e14740aa831911f6507403d836120a60d0456190611a4a03b428f81550a7616743a0868b269a11bc6648e0b158e154c3aa85f6868303b428f893d068216743458fec86c303b428f815506320e0c561838f06c10e0e46280ed0a3e03042ce868b19921c9c2e4880b10ae5d64044834d07f63fc218cc07b118a0524060859502be2504b9d818100ce0e34076851f073a0e7c04481e3063211041c1859d0d150e0ebc18cc880f7231428e80ed0a3e055437c80c1154a24842ca8383283a10949ff886710d64da49c9877301821be4076851f02aa2a942ca81490f2615a439c859d03062cb4345838d073a0e7c04481e3063201ea212c5c901810e0e076851f0df2055455288c5034a052406081a70b9203042ca93ff10d64e4c212839d073e02240f18319026a0e0c0339410884b03042ca93ff10e620d41ea8eab083a019c04484250269231637c894b07ca0fc41fb83f9011203b428f81550a760f7c91b88c51582) (ReplayFast.packedGroup 6 0x1124716805f0b5603442eb95b10a7a112c0b3936d0382162408d83e501ea1cd419c835906fe0e0e4d789f70f32271a1bfc35b1386172c2c688191c26141c4e5956b13750d6e1ec83a086b3003c010801d002e273c4db89ff14160d361c783d926ed0ce602281ae84d3183400e826900f50afe74182bf00050c663dd84ae858342f4865834b1f210a86247923122ba09f48e740f5861e23cc468879911ad03060608417208103060609053068a417a060c339067e41ba02fc01701a2175c226853d0896007402f80c126da03d43cd84f483c70a8415983ca8183112402f844b0b5603442eb853d041a059c2c4874d0ea24e0c3a9861101a2175cad88021066e003c2ff80d500ea4ab40d3895880bf03442eb800f0c1a14f4225801d0c0e17fc0f1820d0582017c36297412e860354452807500064ab40d38d6e80bf034428989eb01a2144c276956b03c608342d585d72b62112430885ff0d3e017ca728e2d00ea1ccc719819101810b06306829b089603440f1820d001e181c2ff82c10d8a5d0c06a92f700060c9c956842721750b06068851309da1bc44f5420d81a22624289893883c74db40688017003a03d4225844d09ea112c06894870bae14f43038779284d045e1f0835c81831844010833702ce06640d394d081130094835901b17d240b203dc2c11022000a034c5d92d1d000e03d88770182078c28f93b7029250e400185ab0182078c28f93b70292496c43988350b8e045c0448069041a2f745278f2f000601ec1ea80c10846604c1c692790631083600180c103c6147c9ca93b683c7045c04480c12d9a21cc41a800300f60b5c20783d5041a078c1f2840717864234a368a4e841b000c0aa80690fea2f7208bc089081e000c03480c10b1a164c28f85c9022e000c716844900f60b5c0aa80c10bb21de439e898b03c6102420383b712b62f4c596954f28da5af422f8023149e12ac5ef8bd483c71cf43bc85d91c5a11240aa87a5271661ac3d6820d28da0c9a044c0c1071e02242c585610b1a164c28f80032bd61c9c0aa807b07aa03042e4823503c6176c36c92f6846b0fa4be541e380064f145984089818201ec1ea97cf071e000cb668873106a10741f283e725ee2caa001c07b00d20f7c044800303c608d452e8ad116760e74b4e423583c6000c060807b0b920f7c04483d5046a28ac5528595073a5b34c0d8873167220d43d68737083908d639e87790bb2000c060807b07be172404483d5046a28545ef8ac92dc62b3c3f28ac0846b03041ce815f2f0a60e40a4851f0b3a1f1a0f1c1e30006030403d85c907be02241ea934f046a2854567981b071e4c1c561423588121cf49c58c510ef201ec06085952d9a21cc41a886b272621a432d986b0bb60f7c04483d5073a0774211851f05ca16746f6868b041a05240e0815d0305078e00180c100f60f7c04483d500d22b442ca839d2d9a21cc41a94350845000e00181e300f603042ca96cd10e620d4434865b07be02241ea8069073a077420e851f07ca08d44c0897f19622cea11ac07b01821654b6688690cb6077428f859d0d160f541ef808910e620d41ce842305ca10741f285d90ef21cf46288ded30d64e2c3d6820d02b203ac79e420d8b3a156407687590eaa19fa0f1c00300f60f7c04483d500d2030456888fb11f22a94983840915822b0c075838f07ce507c1bf4003800608d40f18b9100f60f7c04483d501821cf41068ac32f9e162c2c987690eca3084563423580d2083456841e38006078c106c0c100f61724a89886b2726057c1ef80893072549428f81492f0d078e03d83df0182172404483d511f21eb41a6872d0a3e2b04b0383ed3026164c2d740038e4e083400181e3046a1eb41a6cacf018201ec2e483df01120f54560960707da52d493042359bda1c9c03d80c107aa16543d08d5b07ca61ac393807b07aa03041ef80890b2a1e846ad83ed07ca057c39e87570eb21d543d6938b075e17641ef808907aa0304398872f0d164c7406f864b179a2f1c683839d05ca25ba0f1c72700f60f7c06081b301120f5403481e2841b01ec1ea806901821dc43bc87a10b2a2b42001c72700f60f7c06081b301120f54034800303c72b442ca87a1099e356a001cb910e4e040462883e503c6147c2ce868b019e3a8ca1c8fff0006154c3ea9081107a11520f1c07b07aa03042c687a10b72356c92e407b841a147c330807b041a147c0f18a150f7e2a9429d834d01820d64561823507064c54196808907b20e3c1f497cf1f0e10721acc20d0a3e0d3429d85d92d6a101c34486232ca108360f1807b041a1f9c50a420d8182496c434865b06b20834060858d069a078ca008a2b01821fd498a8a4f08060222106c0c124b621a432d85432a820834300861306b21ccc7e84359908e0302106c72d01821fac0a481a90196505c8d2988f01124a6c1ec93e3171d078e03d80690182078c568866106b1078e695835b03c601ec1068aa5158608d41c7907e884b0f64c0d420d869a0304106835888070f64be743838ef217648978be0841b176429d8e2d02aa1de4106435ba37a0d320f1c34d03c60e0c1ec808883c70d340f180890f6241c20f1c34d00f60d6c28f859d0d16078c10283ab199234547f785530d7e41920f1c0c10b921cf42ec81e32d5e0e6c211981b10664514bf298412ffe13dc20194952d69)) (q (ReplayFast.packedGroup 6 0x3d0439387330aa64d1c716841911e910ae0e681d3084b3ffc8288349212d10660e781d3120205cc62c440b8e82387a1a1d80313690b160e881d32662283206ac2c503a6074406a834308164cc449d440b87b210940e881d30ef232e41e9840707c20f944c889ab0006058c1748b8d0836238c415882d102e4cd420587ad128e280a205c0030c1e073430081d30816280c35196eb0d2e47c41a4910c88171cf43d186a5132206cc00d80152dc6278c07f80e31ec22cbc18e895086b71d240e781d3081605cc1c542e3839a074c171434388062714162d81f01ab0d0c162835b0856035420c42e3884e59aa06ac40301aa168c2168dfd11a624ac022970f05ca074c4e48987081a24d419483ab05c5035600f8ac5001a37cc22683390806115494980d5275511a61ee844181aa000a1a1c2c506b610ac20c846905ca007c006801b002a110423788f530060d0c493446f9bfa24fc1ce82e507b2106c41593690a52248a220c41908560d6c02282c505ca11041ce81cd03a610841d7814906ba2fe4b354441858a0d6c20c8045039a074c22085a3085a22cc1ec95d111f911a62268455003e00345628df3029211a40228403039e074c33092930e2211bc480839d07b25312237c33902e61d0486883ab070d11a6022838f05ca32e43b893f326cd115600f800d158a37cc02281cd03a635b4a6589592fae4bdc38883b325ad113619c81230262421a20cc35b0806273420c89b5071e007c20189cd158a00346f9804507b207340e994d10eb2414a220c6611ada5342216c0450bda04c40d7441988062734215835b058a0b9400f800d003600545c9894328a60f64c018919073a057c990841913fe20ac07e97732ef227b406c968d11dd10ae1ad804503a2074c226435b88062714504845514120b141728403138a10941ec8773083620ac9b493671e8624449e5814906b510961c7842513550d6e3b98403138a0f64309860108360d6c41593690dc215a47a1844112221ccca4e89d7211e50e447142c588060b141c6842b138a28241ec8773085a0d6c4d5943911c62e4c49d95d113210d6e22a9367115e20d420d81ab287203541ad88e288ab0fc41f5893b172626aa226c3e5079510b60e681d1085a069c15d860f0c025b4435181cd03a210b40d382bb080610ac4e283d90d3e0224001442d885a017c0e881cd11fd112e3758908889307440e681d3002d11067a189112e2e5e1c4f9443d9fa61d641ae442b83a2073402282bb085a01143098601085616942cc87332a923f42215c4bf0bd90b161628045039a074415d81d308562562213c1cd03a62ec47cb4425873a600c48842c5880627140e682c500061094213839b03ae0bec85f442583a207342128d70858b100c4e28613039a18040e9843d0fa63d04399815512220e740e881cf22e644cc8d682c5132110f60e881cd039e074c21387bb042a1bfc3aa82bb057a069c5f1442d83a20734b2a94ef000510ae19c8d6d097e4a4a15dc2bb1ade000a213c1cd039e254420b87ba884b07440e681d312aa069c7a044178ce2094a201c3df2e1e5b94001860f03a2073430084171ade1a8c3db96e50806000a20bd6e5000610bc201c3dd2dca000c0e881cd03a643c48f0917d1ae20cec136842b0859031e0638002819b033400143af905e4e4c415936901fa4fdca3c93de86ff17e4a91435b8602000a18cc82b106603f48a298930375071e8d6917304e6484208ed5312536010c15f411b801e623c0d540d18596156a02fc3e10005007639e938a802f3e7ca9d834b2309003eaa080d1001e005c02f801d038e0d6cab5809706320dfc08e89d9138e01ac28989eb09da046c3789726823b04740e3437f8632071c068986911cd0c661ad801d0b2a0ebc18c88d706fe5b3445e886710d24da432d953f11a223a49d74319838e55ac00e83191376141c1ad806b00be003c00b809701a2144c707431986320ebe00e83af038e55ac1ad80d1089a112c4ef88f3139e01ac283955d10e64f4c201966901ae5bc408d4403875e23cc0e3956b13be141c1ad806b00be003c00b809701a2144c73343af838e0b4c068437f8b2a0fc4bc78d5b115a1e5435284ed223a13dc06b89850bcd0d6e02f835b11ee22dc00e890701a2071cc34891306fe246c1f888652dde0e0eb67800286ff071c4ea835b80be03440e3986912261b3c3bf805f003a241c45b831986b6046a0e3d6e5038d09a6439839d07b24f02131c5c9073a1092106c77321c5071e30685ff0d4600746b490e513460c640014021851e433200ed6e5001e17fc95696e50042067c30685ff038e1a8c6f683df0006007410694dd1319083601096e5033e0c940e3c0d10892112c36586f12e85067e1ef81ae81eb240cade402184c60f7cb728021003a071c07a87b1041903d698a8d790419017e2ff80f52dca003c02f92ad089238b41d885ab0c1a005c0cf82691c6655b41bf4269adca18342ff87b70d4609a20cfc5ff0c22112471687332dca003c95683b10b5618340cf8573277e1dac3db837fa63209a61ef826881eb439407a43598b961cb411a40f58bfe18442248e2d0e6603d406885d72b62003c010801d002e0dfc4e78945136e27fc1ec83e90e5a0d64022906e86ff112471680f501a2175cad8837f30d226221bfc38306fe24b46ab899e86ff390cbe289a681eb) (q (ReplayFast.packedGroup 6 0x100c00f806d076616ac006809901a21d843ad83430e5a52744e040d18806035400f85ab076601b40068099139225340e681cf01a216a44de84ff0a4e3992068c40301aa007c2d583b300da003404c832b293a184c0e6860103a61ccc08b409993920b944a685c90bba07340e786090c0226e433b85930a0a19442ef95dd1cca21ac43986950d2e4fb49e980030132234c29a8ea50946121204cc2e503a2073409785151256261c0a589bc801b0354201801f139201b41d9894d001a1824300801501a2063c4dc867701325e1c282865102662704396923e831f063c4e483b3129a16ac0e681cf03a6023c469850b08561d4c3b09005201a0df4682848d1a061622068c0d50806007c4e4806d0766184c30087590eb61ccca4e894d001a00544dc80990a0a1944099924080db007c20183b3129a03542e48613039a073c300806d1392158c0338191031e03443a7875b0e662c747ab8467293a26e42c987a881a3073c0e683b3129a158c0c889c90b92034410382278e5a57ac4e04207876625340e681cf03a60d0c3b08871011e234c185919d21960d1c7db40d193920ecc4a681cd001a073c3048601002a26e433b85050ca2177c438822710d6019c04c93ed259214544de406d803e100c1d9894d01aa07340e781d3082e1d843ad806d139a081c91a877303220f540689787138101b600f8403082e19bc4dc875b0ec20ecc06a85c900360054036814902aa270421f865b0f6a21a443f88d3047a03fcaed406d803e100cbc389c10e5a50e44dc894d039a00340e9801511a602640368df91c99105e20180d5003e602c0e781cd07662534438819106ba24ac85885c9039a074c3d68759087a273486d869508910d76201801f3016035430981cd0c02074c03a92f713821ccc1f2872d06ba0f541a187ad139a102e4479758858b0ecc20b4253871a4bea00fc01f084e0f5416280d504a6069c205846f0ee6115447a85950f420f8439384cf000511560e881cd07e21152237c40b084e007c0d382c503a2073430083e1000611bc7ae84cf11fe0e341ce8703006a1c1c33d891888df109c00f81a707aa0b140e8800308de133c01284230e4e580a237c1d1039a6282129c01f029203542e4842707aa07440e681d32662094c1c7840b034e0f84001846f12321654c50936e88df07440e683eb2a7e229c4579335106a5e9c67d841a8817007c26f842684a7074c0e89331003e052421383d501aa006c00a840b04a661842c6872d1c6e57ba205c1d303a24cc400f842707aa0b1406a81a707c22e4c0018901136a16543b987a10e4e133a129c17902aa094c4d24343839a074cb374253b0062432068c72d2f761bac8f9401f884e0f5406a801f001a006c00a80d10686094c1f2846f2f8a11dc205892725ee2402205d80311ea05cc20544778ee617241ea8595073a4ffc3d0886910e61c9c99a88352f4e108c34a82e50893112402f446f8b92250c97b89190b2a4ffc434865b03ba27f446481d103a61e2c3d04253868603542e4842707aa07340e9944904a6157c237858d08ee27f2237c773133611bc9ac4477868603444a180751231094e2e483d5039a073c0e993ff302621cc1728835083a0e341cd8be31e821c9c3aa934504a6254a1a1c0d501a20d0c2e4842707aa007c006801b002a1ed41f084b70006101c491892705d20e3cc0993770b2a164c49b88f5278a24ba1a1c3e5096d034621383d5058a0354309860101a21ccc23b8342896f07440e98aec868707340e984ed096e0d0a276c1d103a60f941f889fd0f164a7a068c1d301aa109c1ea81d101a20f941f883e909da26d41e987710b3a600c2ac89190e4e1b9a276c2c50f5a3142068c1d3039a035421383d5096e03441a144b790ca4d1c20e846f8e4e0e345f1434388de0e741c78343123103463bc85d9131612dc309860101a1137e1f08003058a184c30081a702aa1ccc267c1d1039a3d7447f87070855123e8138fff04ee3a8a03ac1670bb614ec2cf95eb1c5a49e40cc80750e9e122a23bc7ad0855109e06a84272e1e0f940e881cd07b211da213ccb90ee206c4b8783e5084e250c71889b5071e0f6494f841d13fa20cc33091452eee2462213c3d908de4a7c1c6839d084e27f40aa8918890709b47d0447790161724bd3880f0d2a0b9415d4455901617241ea83e12f4e203c0018273050a3f9a1b0d6e500050b1620180d507b21774162836108aa1eec23b83ed07e2266223bc3d908325aec00144198b92106222ac5c903a2074c0d88aed07c20f940018419928e0c0c2b0981286c3035416283d90b9207440e9899507da0d840d88aed07c2101c00189b1071e058c012967c86c326541f680d508060f642ee87bb141a10641b042c5880603541ec85dd0c1e07440e7860903a6115449f899526620b143dd86c508320fbcc3d83e11726000c44189b088ab100c06a81d103a61154491933113325f145c9898288ab0f642ee860f03a2073c304860105ee11543dd86c530f60f8400186a30d2e464c8a482d5249111561ec85c903a2007c006801b03a6005499881b115da0f841f284070006604c49386970b1a16541c784552c0911be2e4801f001a006c00a841d26ee20b4419926513fe4cd4bc785b90f0a585448c445591ea585449b444d83ae443220cc3d901aa184c0e6860103a60e341ce838f0fa6) (ReplayFast.packedGroup 6 0xce40a9814f014e1c2c01194b927ce4e3c3ac875306520bbc0c997a31af635d41a28d908f5300342b58ac50f751e8e02a87888f37345c3cd826f04da353a3cdcd7b04ea350a164c2c90c411e2e74682891d390d6e1ad90ab21720cfc856443d84ee10f23bfc0a9114904768bd811c8e27430c8358fef050a40b211dc87504761c4a034c74102de0e22007c00f00d11dd60078cb081db003c0764771801e40723b7c00f0fb9078600781e08eaf003c8c14737801e3cea385c00f2a5103c600780f08a5f003c29746f9801e43b2379c00f24e11bc600787748dd7003c87c4627801e189a373c00f29611b660078c308d97003ca7841a1801e068235fc00f0de51256007849482eb003c0ba46bb801e53ca35bc00f156503ce00780f28d1f003c9be467f801e546233dc00f311919be00798888ccb003c7c24651801e623a249c00f0925191600788908c2f003c9de4615801e4312309c00f18bd1846007941a8c1f003c35d4459801e1162306c00f1711182600786b68c0f003c4514601801e59ea2ffc00f270117de0078a448be7003cafb416f801e05ba2d7c00f1bf503ae00780ea8b37003c3324125801e04922b5c00f2825037e00780de8ac7003c5c3453d801e4cf2294c00f2639127e007849e8a3f003c93f451d801e1852011c00f0045143ea5f975d04f22202115d7a325e9088630096fc843f087c11582210446394a115c22b21cd13d6b7294a889e7493c7e744ed808a1eea26fcab707220e6c1cf8ae2899f5b944c6800280bb003c2c0857b00ba4a2c01141f9801e1814301815902861de4203898b094e07e225bd73318da31d427d8c8086fb000c260837c893b14ec25a4485890a12741a9887c893b417c1af8fec891b12343478ebc891b3df47bf833b1ee912167238f8a88ef18c4bfa446faeb6608c541445588aa352c6d783491b2d115622a8d471abd115619d83551b3d0d762d5876a829741347d3814b06b91126a7f8b93066e4cc221ec43d1e0e0d2477b443d86760d5477d44338192034c201442b9b02503468444279aca33e41418d94882f438481e4403801e318a1bed7091ca21a8c3438d7286d73c9488382772319052e1ab834b02950d767d6888a86b70d6c8b8833b22c50d6e1aa834922bd0d3e01695ce868753fc1db9432865710cc1da43159f1e09c473a42e3a27e51d2169ce7d058a09cc13f861e85970d2c82f42c59f523b3210ec21d1cf9089e30582ca8413082411391d90696483a113c20906ae0cf48f7421d843a0cfc8e68f2704e2464210ed19b1df209c48b0420b867a3be2104cfdf1f820cfc7e54207a1e63ac414191ba83a70d5c8c241cf839e3e3a0c7c18f2171073e7ce827f1ce9063e885827f1d75060e0d38e1882f72f8c24e81a713de428c7f18f0706923ab20a5d54d233104be889828b1d7d045e8a98ed481ab447c8e08621239103468b9921104fe3c2204cc31529ea432a036c0d3292e132a00fc02521090056007928926ba57da006c403003e005449580d5001a24142ca85c9039a074c04c96cd00da21a40a69335138216742ac87270f6a273498283d5069e10f47dd4099803e100c00a892b01aa0034482814900db1654b66886710d64da49c9806d1f862672036c1cf03a61d041ad8173139a0e1c70f838d07ca2e9c0c14015801e007c201800d120a03542e486130c1e07340e780150292544cbc28edf10d221ac1c68393073e019c99a93ed272626744a698812702095c1f2864f0ce219d46ad89c9137232bc0bd80030622234a00dc1a707c2000c47f86f11eb90056036815f264227042ce85590e4e16542e4801b133a529c4e684b703620f941ea801480371724a898869266a1c9c0e681d300361d647e98b9107aa5d644e6401b8b2a07340e98fbb003501b62ca81cd03a60e341c982e317c626741ea8727003762041f280159ab61e82006c403003e026400a800d0b56602c06a85c9039a074c00d892b00da0b8c7a083d50f5a46ac4e6406d8806007c04c8015001a035430981cd0c02074c0a4815513821ccc2c689590fa60f543d68e371399006e97b92790f6a0f940a48155139a185c4e04015801a100c00f85ab01aa272400a806d11a624ac285801b24f10266393822680db100c00f80d51392602c2e4801511a645fc4c34015802a183c30096e50d462b9a00ac403003e035400689bd002a272427f85dd0c26073430081d300362f8c7cd87332872546a00dc14900d900560068403003e16ac06a8613039a18040e9801524f205240aa89c10e661cb421f895910b20f5444d9759139a1eb43e14015803e100c4de800d0b56602c06a860f0036073c30481d31256005404c894d303a19c418e89cd109e261cb318b3f0d9a1ac47a8409982c60e4404c9419139a08744c34099839a073c0e9864f0e1e19bc4dc859309f2437c8eb8dad225a082c1b5856a802b100c00f800d300603540e681cf058a253410a866f137213e43f0870b04110036201801f30160ecc4a6809901a2005404c835d0019034604c800d003e100c1d9894d071a0d74495980b130e087416989cc802b26f449581cd0036073c0e98015130e03fc0f780e31e8a3d2c1a38f2c8133052400f8403076625341c680d502aa2704396843f10ba2084b72800307ba58da006c01f08060354006814902aa4edc4e0406d82aa60244e0400d81aa)))) (q (q (ReplayFast.packedGroup 6 0x10ea0a2c2cd01e65b9400183dd04ca2a7c61c82eb064e05145be4327859a0d9407996e507c50b361ef80f284cb5c04079414587e64622079c375136232042148ca9028a07945be816301e616ac2ce8b133072328a079c429195232041ec837513620e3c0a280f300060f840f28b7d18722804502845d08d20c9c1328c9d01c63d947b687610eb21abc3568f6b1ede1cb439587291946218caf582050769099623484291952176464083d906ea26c41c7873d028a03cc00183e104ca15dc3bc8a0308e6547416683d11946262c2ac84ab0be50c9e23484291952176464083d906ea26c41c7873d028a03cc00183e104ca1de421c879f0c9259448fa92810eb2139490d898b064d11a62148ca90bb232041ec837513620e3c39e814501e6000c1f082650aee1de4c168649284d11762148ca90bb232041ec837513620e3c39e814501e6000c1f082650aee0184a8e845d20e20b36640837513620e3c2148ca907b210e40a280f300060f840f28b7d02c630e45c68a9f0eb247d4894879f177a47e418882cd234111762148ca90bb232041ec837513620e3c39e814501e6000c1f082650aee0184a8e877914060f44651898b0ab202bc2f943d199020dd44d8838f085232a41ec8439028a03cc00183e103ca2df40b18c39171a2a7c39685d322722c4cbf88bbc84cb3d5c2c48ca31b8a369c39687591b85051664083d901e6000c1f0907101e6000c1f0842919521de40ae8c3919020dd44d8838f07b2280c0a284090f3e2df45c68a9f08ba2c4ca36816502d2328cab4872d031a14f48fd826525c60f4222ecc8106ea26c41c7815d171a2a7c2148ca90ef215d421c83d914062d24c1c85b1083a08d4651882b105e1c9c2ac80fd272605240ac81512ee6481402e8c94828b03cc00183e1085232a43bc857b0e7a0dd42ec8be12716051419b8605284d0dd664083d9085232a407980030ef2101c1f083cd187211745be83ed08d205ac1ba8b13073a47d2234c0f300060f842148ca9080e32041ec8c39172211745be83ed1b661de4b5a85d9155e509a22ec429260e32a221cd27b190110a63c687bb190226cc079805e87ff00a43c2417d87ae601a079c26b02fa03cc1b7c0cf15ce145425183ff0d065c1a079cc39190205f40798b9316fa0fb41359685193a038c214836f195110a63a080cf04d617645c88779080e5ad489086c708524a34a138aed0f962abc321854f0aea0dd43b544298bb215b42bd85771b26000468040f382fa32041ed826b2d0a30e44d8838f07ce10e43bc80f316fa10a41ffcae70a2a4bd489095e2864f1cb465140f3990230e44d883e701e505f664083db04d65a1461c8a9f064e05f41ff845d19520fbcae891bf16fa0edc202919f13620e3421c445d99020f6c135968518722e444d883e702322df43d384091e3504661f3811887ff05f4135832719020f6cb4287bb0ef20ffc2b6853b0a7e16fc651872d1b225fcc3ac854f132618dc6bb8d4309920e741c78e7b034e2c4c4b389b087ff1cf42ec8c8114ea4bd41ff840926024cc44bc942702e62aba1ffcc9d153e30e45be80fb07da5dbc43c8407136105f61358327153e32041ed9685187241c46be8d7b0f761de497a928d193a61fc06e817c81e73204135968507ae26c41c783ff162632040d980f31362304c21ccca91e2632021ffcc81071e09acb428c390bb60f5c501817907fe328c29d859d0d16394420d882b26d25644654877908124a343ba8b84885321e464e43ff973a2c4a07bc58d0b8e0ffa04fc19f06b232041a287bb01ee2a14a36819f068a0d6464087bb01ee2a1439e85d9001a16ac63e9439019e1cb40a4814f087e196c42c886911361f9ca4483d509ee1e0c34a942d098e1b64b9985bf015e027c29e40f78e7a10a407b85c90ef22f7c63b8c1f27a203f4433925b19ba31f2214c14902aa4edc63e4359833e00341a28045262e036c1ac8c8518fa1cb421c89b107ee389445381ad0cb6052432a842888734c5c642877301b631f402287f5029206bc234881f0853225c637435981b601142ea85ab06b226c43a0926b035e0f6469395430de50d6698b83d9071e058cbe28359194d067e0cf9454840f3ac42438206869b4b8c19b85fd0c0a1cec33b835c833f0d340cf800d07625c04b7285ab034e117421c83251c2214f40548488869b10a421781af001a05540a983b12dca000c2d588df01921bcc33d807f2b260d3415392f319ce493cbd693fa869b5b9400184cf1a8a13d49ce83c30bf65fcc22a4345823e4ec4177c11f05de50043dd42ef823e0d1498b82ee868b00343c493070fea49ac3dd87a902a6053c02a83390e16545a08fc0f316c2047c9998b7c823f03cc5b087b101e62d845c0811f30ae2de208fc7732dca000c1ee95212f7503ce0799401262e2df408f87f5029205549db8b78823f03cca00931716fa17244d88345023e50e451d411f968e0f9c3209143164e0ecc0cb806701262dac2c985072aba604c43983d527a6047a1a2cb4707ce4c5c5be8155069a2de2079c345081e2e0450681670f121eec562833902a6053c07994b924d60bba1a2c345168e0fbc3da83ad0fea1dcc1ec92970292605c5bc43ffa4b621ccc09883507fd1ed61a2878d081e26c43dd80450f3219845bc43458f1a103cc3082ef801a1ea43c481670bb61eec2d58045158a) (q (ReplayFast.packedGroup 6 0x2a6c852448b8c6e5fa4bf9848a8f67003430747978d2e017a38dc20503de0c8c88b8d8b06f6447a35ec7ad0d7a359a34cc5cb260919be0aa87c68c8f1c9c2494609aeee4dd44f245eb82b214ec2f986eb00c21bc224ec53b00be1de453a849d0d16160eadc88528a4314ec2e4805f0bb60f54bbb8869266a1e1c53a802489c35854187446382b2118a115c4090455131e18183e70d56106cb0496c688cf18bc34d866d057d0ff68dd911f05a245621d3c635104d0c7e230896304650c5e83e91cd04fe3bca10fc45d0995086623084c281cf187423d863d2e9502ce30e847f04310126944800d0bb6033ca1c80490be6039c25380b30782262a024d439001a19bc067852d1d4e176ca738049027a00ec075815b0cca150410f84cb0bc618b425287150e361e7c36685f90c8e122c232421fa8720034337852d019e012409e803b29ce0e94ae9818911fd049e3968c7280930034337943929ce033c367831f062e0c7435183fd074e06243818b93076a049c01d8049043d049e006866f17260ed4a1c86a329ce033c2ed80eb02b61bac1dd8541024e12d410fc36b043e10cc9978df11c5609dc71e4433a30e3c7c13b90fa874f0c5c18e83a687fb0c5c18e8707074f178c32494390d46033c7ae41c58a4200342518ae70d321a743044015802a0d8207bc6651045005600a8b1701ee2ac420481c50bd608ae0e1847301de2bb43908448838b005458b80f715620e9c20485d9045629d42bd8579038a11cc980422b802a2c5c07b8ab108121de457683fd045625e21fec0f717262ac21d3c0f71562005458b840901ee2ac400a8811162d094e21981ae81ef03dc57c8145144a094c1ed84c684a7094c0798145144a0e9c58783c7afc650e21d3c145144a131c07b8af9028a289412980f3122a01f458185930b92212a1d0d25b0e5a57fa129c015303e2c5a0a2c015162e051407987b315be2be49428015162e051407983d9023226c43d78b90828b03dc57c83d915be03661f680d90632423207bc015262a2c5a00ac14515f24f3c00a814515f203dc558878d07b2390c12940f78f1a03dc0db8101028a2be4b738adf172626c41f59591115e20d4c3140f7828a2be407b8b9313620fac56f9591115e20d41c783d908360ba426340f7828a2be456f96e707de03dc1d089b081ef03dc00a43a1828a2be451280e116120fbc39c838f084220ac4199369228a1e5cbf286a52e822c0a1b4c541309613843784145828a0d8448a877307462ac41d0945507ee05244d8836900290e8e1ef81af07fa10ca1d0d701144a0f7c0a285c90ee60d84bfe880b16120b6c1ee92f520c61e1c1e3802484a70e840db40158f1a00540798145059a2be448a8b0f036e1d041ec825315620e86ae88ade84a72b1419c8173037e05440ac80a71c5201840114015802a2c3c129986116f1094e2d58253033e20fa129c5dd0f1a31f43dd83d92f2a45e200ac01502aa1fd200ac5dd0f1a24543b983a1144a0e8c57c87bb07b21d041298ab10bb605ccb1381c1037e3d5c5848adf002a0f9406b846718124b6a129d34710ca0fc4393825308390e8e1d08a2506c20f742008ab115be0fe448a83fb07460f7c0d78db50c020e9c2c143a187420d8420083dd15620f7c56f83f920f10e8657c83d907422b7a425d4a315bd211e20e937710ca329a1b7c0a70a79000eb38800284d709ac1b7477f84d61dfa08ec26b023908ee135823a907b09ac695482784d64b2a1bec26b06f90886135822083c7078c001482184d641da0f0c1e100051d5e3ab8002903f09ac82d468b84d61a2a40dcf370005205eb1e8002902309ac446480384d639ca3f2c26b29751f861358e508fbb09ac8bd41e784d6079a3eac26b1eb51f0e13592f285af09ac16b46e78dce000a35fc6bf00051efe13594348f6b09ac959418984d606223d4c26b2f651e9e13590308e5709ac84e462384d6188a394c26b26311abe135897c85ff09ac17f46ad84d64482351c26b2e351a8613592a88d3f09acc08403584d600d234dc26b15391a4613592b88cdb09ac336467784d64eaa32ec26b1c351956135967e8c9309ac348464184d653a22e9c26b2879153e13597708a2b5aa400144f5aad2000a272c26b2519133e1359538898f582c00144ab84d6200a244c26b2b39121eaac800288e709ac425446984d64a5222ec26b2a6110ee13594ea887309ac928442984d64b9a0f5c26b03d50fce34d800287c709ac92942ad855a000a0efc1df00050f8613592ac85530aa400142b38566000a155c2ab00050abe157800285470a8c001429f853e000a133c26700050f4613592b6864309ac190432384d60c8a192c26b06490c5e18b800286270c4c00143a58d3e000a161c2c300050af615e800286eb1a8400142b98572000a1acc26b0d450c9e13588a486230c4400142eb82e65ae20dbc14501e621bc0db40298052215a0dbc2cd154606dc4d897c5150906de5428a25073a168c5c98a3b07e2057c175882b105a0ebc07e9335029205340db830f0b621972175ca851726605451d42cd86b255ca092c1250671051699980f381e65c04079814513620bac1668f6716fa5b9400183fb172232a41ee961b24390bae16680f3028a3d9c54f8b7d2dca000c1938ca918720bac1fc83dd23110c9e3d880f284cb03cc1ef80f3028a26c41fd83a5033e) (ReplayFast.packedGroup 6 0x69ca6f8f5d05220ee47f84029827a051401d840f008a0f5457589ad13524cac0bb8b49083a16c4416810b266a00a46324177808a59e209ec145007601141ea80f3027a2bac0af805f2cf2251a09ec045028a03cc29d840f001a017c0bb86970b3a1a2c0ca85d92d6a101c40f813d0e5e1cc406f8add0cc629d41f68f7120661f2c09195b8827b103c09e419580be01140a281770b3a1a2c0798697081e2c543dd83f1032a1c9caeb94d306fa113455e419586060f54b0096ea82ef017c022814501e60e74b4f882d266a103c02f804501e604f439396ea827b017c2ce868b008a1564aeb81a7027a1eec1be9048827b017c345853b0bb2207c09e414587aa05141ce80b7059e0fb4bbb8873106a05dc0ca839d00be5a7c61e419582ee05141ea977710e620d487482e510d24cd41ce85c90fe2019cbc28149059e00ec0ca859d00be156434594c10e4e2ea43c1867104b61a5414282550eb208ec77a419582ee05141ea977710e620d487482e5073a17243f88067016e0fb4167805f298216743459423174105de0a280b707ca1de43d2814507aa5ddc439883521d20e742e487f100ce5e1405b83ed07ca00ec00e817713620c0c02f417785ca05245c8859d0bb20e7400683d500be026c2ac94c12d3e1a2c325875904a22e7a0a2c59d00760f5402f868b028a1c9c9a3817715de06543c1802507720ef40fc8abf03ae0e6c8e541f987565aac5f8419587aa1c9c9a388a1106a06520f3c3d52fbd0656b55976715c105de0a287310e5e1c9c02f853b0076103c00683d50bb21de4085801514ea1064b758aad07ca0fb444f838d003a0f4c56991450a52037cbff81f9181105162ce805f0d1600ec20783d50ab2069c0a2819502ee17643bc810b0fc2262c3248f5c82ef155402f85c9081e00340228aef160a05dca698607157e005417d95dc832b17241f8897682ef1724207804507aa2bbc5858b0529a6557c55f887307365a0a0a2c5550b3a15640d3805f0d1600341ea86950d2e009470c904929be00541dc87110f5a0a4430391512ec23fd209eca751eb9042e3d6979b021502de1ea859502be0e74977403b80be02dc09e946d028a1de401d838f02c60fa41ea97cf129210749bb85930b6220ac41980fd228a5c542f280d709ee05dc612894729923244b7197d282ef023c0678136828b02dc09e946d07aa0e3c01d816307d225242d889472cfa211c34a80250c92178a09ec3d500765e4c09e83d5071e00ec16780b702c60fa4be793770b92251cb3e85931622005434a8b05019e2c7a09ec13d00760e3c0b183e906ca103c1ea97cf0b92251c11a858b002a1c9cbce413d80760f54bc9410b8b3a00342ec877926be5e7435c8528816f0f540b1838f016e042c09e87790ff616c400685ab028a1e941db8647046905161ea803b016e0fa40be882b01fa5c5406b87fb0b62051487781192fce20cc8a2887f185e49cc6144145827a1de4085803b016e0f543fd85b1071e17641f4981326ee162c337830e827b042c01d83d5016e1fec2dc85b102c60e3c09e8235253e138209ec10b00760fa405b817d105603f4b8a80d7106645141ea87fb0b7216c443281192fce21fc09e8c8d253e601209ed2731855042e01d83e9016e05f441580fd2e2a20cc8a2882f27260f543fd85b110ca051409e811902162b820a2c03b07d202dc0be882b01fa5c544199145105e4e4c1ea87fb0b6205dc87781192fce06540a2810b8b2a4bfc085945e832b1de4b71977715b105de3bc803b07d202dc0be882b01fa5c541ea81772f265b8c50f417780760fa41ea8163128e0f54bc98a24816f00ec18080b705d20f54bc98a16827b0e3c1ea9793059e289a05bc0b706020bec17283d500760e3c1f497cf059e4ddc2c98a4b061e2a4416b8bc4816f0c0c18082e914d66074520403b816e1de401d816307d201141ea894701e65b8c09e80fd10565544c03413dae2a33d432940b7807601141ea97c515420c0408c8c3a807700ec0ca813d081e0e3c1f483650366011420697c518760ba482a83b5063a40ba01dc0cf0075026e2ce80ec8077103c0ca87792dc656ac09e8365036600ec2ce81ab285e539c07f852d2bb6416409b831d013500ee35c87792dc61eb439e85d92f3a50e40068529285e539c0bb80ff016e056c82c803b0dfa04d205bc5410b12576c23a831d016d06560b183e9008a0f544a380f2827b0fa400685ab03ce17643bc813d07665fc4a0b94050af6185a09ec5d9081e51b42d5838f06ca01141ea813d176e075c17d819501e61a5c9cc882d10260a5c05a8c3306463b1c0f7871b08ba426a0cac045001a51b45db81d70ef217642d583650f5a1e94ad5823d03fa30cc1db83b90d7207bc2498691213642643408195102104f63bc804507aa1cb432a97d501e61eb43d295ab047a0edc1dc800d0b56124c34886b90e7a1de42ec813d0c8a1bf4a0c8195287206340c88137000215dc03086178b8a129c29e4195801a069c09680cb0c2e066209ec779019e1764429891d13261bbc0ca813c83cf16ac207838f07d20d940d988230f321cb43288045177e075c1b281b3081a30eca18883f0d22079c773483f9aa63554b2c909e8ca300341d99417081a36ac3288da91dfe480c53a843b22ce09dc86e4823a8da0fa40228ca5275222bc41a96b330c51e963d687a49023))) (q (ReplayFast.packedGroup 6 0x6bc0a78610824315ac0b381c10e6e06fc0cc8121076e06a2427d57d284d212e1ed89468dcf5c3c37341758afe05d22d6c0e30d6216b2161c3f12a15029675782c2803f00947ea9023003e029479f4847893e4bf428e483f87b224ca411c00d0f12539c3754673ab2229821d7c3f1075d112e68b844b04de09f46c5444b9af609cc6df40578946015a041c6730106115c225949c875f60541ce83ae903f19cc1208e5d0931087e40485f5043d0e9622083a5099501be0378ab8902320446a18d590512353a408c81105020a3c6c548119b7e0a146bd428d851a42a414395ba851b42a4816828d1fd1203e79082891dd51ffe4d883930029082e1058e80844f190400482268ff7011400d8b511c862d4a3f0cc4900362d5a3d2c393073a2bccad28c4285930a2c6758cd719de0b246794787995632b42e2471b997a32ec2e246ef9b0e36242e246b99d464254145903c844f118421d8639044e3b92355cdd7199638546e9468194321e64513467b8f4e10ec0d5411784e604bc08b8ed31db20b246f2466f848a62e2331c74106b904ee382869f0275197e32f851c8cab1a7c09c46518ca23faa329c65306aa0cec6d046539ac20cfc6a4464b8ca2192c7fe865186aa0cec827464b867e3faa04bcdb106923532031c3c10b89015e0318057012d018e02a80628c8f4b8ca6d937a8c8b344c692833b1a41185e6c690608c170ecc1ae45b78ece44643b240318062014a2c8c205042a21c40c883b489d713ac378455589f603ec6f042eb8bb60baa29bd0450676415a27dc4fb14510b0616085371f620d247db4537868e3f1a294c75909f907ee1b981fa89fb2eacad68f8a896f12dc6d144fb8036290a276c56d13261d9225bcd6306923772249c5ab24f111d682f90c7207d11360a9853d2a8619ea225d45b0be50ffe6d28d650692377a1bcc37907690df622590d906fa47ca1e3cfab1ffd0e1e8818fd9068e47a21bec35f1f890c6623783192e820db616b8e0515090c66079974105ad0bee0228b2500362eba16bc2d718ea140c54142d78a1613fc53f42af808a12dc00d82af01e62dac27c8b72855f011416b82af09f62da216bc50509fe2d92157c04516e2006c63a41a1855e00940f392bd034109960228a3900362a0a0f3c2af004a079c11f81a1877a09441e083b9001a0abc14d86490bf6180c305898b03421ccc6888d0306be34da128cd131a0a0d1c69041e7855e00940f382af047b19b42fd82a48477006c59e41f985a218820f3c2af004a0ef4246417784f209fc75b4145a2da482c13f8f0281db344c68e828319a101961ab95c080531bfc276401b803600a40768064827b069c24240ed85ca03b2032c05f0052006c0b5840f0e820eb4032948f027a05140bb4195af5e0e1a0bbc7f524d6069c5338f5c828b1c1c38192f8827b006c01480ed80be1d040b583ad291e0eb43a085ab0fea49ac0d388ff016f00f489283e080cb011401d87bb00be05ac81e83232fe256e201dc74102d60eb42d5805f0bb21de420396b50712192c01d97f12b72346ca13403b8646346c032401b807600a400d804500be03b463296870ee600ec09e804507aa02dc20f82e9182104f602287270e5a57ac62e40ed8076011400d805f00520f543bc80ed2dc63044b3c82650d2e09ac53b96ef117e4e32076c045003659e401d80450036315c02f802907aa3044174813d2b56099435580ec827b00ec022801b18ae304402f82e907aa1a94076c0e3083e577c41585b701fa2124b1d97728037017c01485ab007600341ea813d0bb21de40a289b12b5660743d696e30f4a1ae41f283b70772124c348801b01da3d041c6841d26ee0c6460780e318a9051609e873d0ef2017c014803b001a0f5434b841907420f941f687ab0d4a13f460685d90d82303c0aa809a827b00ecb8c85c90076017c014800d07aa10644d8813d028a29ecbfe853718b616343038c60828b51b41e38c60827b00ec1ea8e43268e203c39382e92bd6303a085c3d5202d02de415882d01fa4da499a93431dc500a601d83d50052042c02f813d028a0e7405b82cf07ca05dc63097770ef221cc3d288352d3e26c20bbc10b028a02dc1f683d5073a0b3c09e805f186e5ddc5c888730f5a20d4b4f8c34828b04f402f810b00760f54574814516220fc440782e915b505165c887ad002a10641f68ada827b017c085803b07aa16342e3836d29462b4c085805f07aa16342e394a324b6390c434933506da2b843bc84070f4a5ef400a410b807601141ea810b15d631749958c1102be05342c8805f05d24f92085c045021603cc1ea805f027a057c1ce969f105e4e4c7018a35186504f6022810b01e6017c18183d5161a2b74bde83ed2c01042ebcd810b03660114a3f83d5027a2c3456e95d10e5a172c3b98a23260a22549b4977d038a2c1a09ec04507aa0e745a4841d0b6216e441683af266a05344fa89f107fd042e0228b150ffe3292014c045028a04f4014810b2f3659da085c177008a051409e80292f362c5402f810b0b6206549e3882a832b01141ea8194821701140a2813d00525e6c58a877300be0f5408587270f0a228441a8195883e0ba456e410b808a2c543b9859d00be103c1ea810b29a61e1c55e88a1106a079a0bbc59d07aa0e7420e882d266a2d242dc85b102be59f43c2872702171a5402f85590d16) (q (ReplayFast.packedGroup 6 0x68e15481a311aa006c0dd88b5073a06b40a4894107da231a0d1c1a3262a23c20d1c8b5118e0e8c46d82a9037616542e68539088a0fe4bc8978f1ab622b43ca86a507e60e0c0d143f391d6035ca5243a3855210dc0dd82a90b2a173429c8445088e468c46c83a310920e0c26d43a38552057c0dd859511621fa4433925b0bce40d4187438382be03f442f878f2ef10aa60dd8539088a22ec15488db070623541f988f1074622d42ca97770ba2219c467884926d24a9c06b8a93118d0e8e1f988f10552236c45d8445088e4bdc3c4986107ca035c1d143f391760fcca0088b487e70aa446d88bb03761114223977710ce21241f988eb09fe134c26a86a501ae4cda1f9d34f11750e8e4678739156a1ac44634383917622c41d142a9917622c415488d5118e4c544788383116a4cb43c48153029e1c2a1c1c1bb0802233c29c84450b2a05842e6873907ea218471242a991760aa40dd9401116a165446396cd10e620d41c188cf0d7a23ac17b83c521d10e0e0dd85952d9a21cc41a85b3269e23aa154c8f111760aa41f788c6855306ec15488b52eee219c9b488f10ee61e5446386a9070623aa154c1bb11620fcc1e282a8870723c40dd838307b622e446343f382e621143fa8b190a790dd6af58a48837722c4472842f11d606ec45d8339158a17dcc0f944507ca23c427b877308ea144446d41bb8856235421a88f10ee60fc40dd88db0b5a231a0ddc42b11aa10d447883f10ee610bc47588e511621324beb88b502be212c220942d07e60dd425185d510c6183406b84710376512c3fe86a51aa1132628888e488eb111422386a70f8a134a21bc0e3118d10d6c0f88e4885f37f4472442ba666239211ac163078a0e3c11a88e5085622d4a5697c5061e23c43d785f109ee1cf42ea84470ef2262c43888c709ba520446d442b81b64c5c187879911e108d61f481630b924ddc11a9793061e1c9caf588b4878b0f741b042a9919e172430a88d5055222d4a0088f10f3213849a442a98b9251241f388c683f314ec2a0964e807b07e401e82ab0af215b4401403d807a14ec95582a9066f16fc264430b84860c8a154c2ad03f215e42b689930d361daa100d4e5035507e60fc82ab047e17d20fcc23f0a7600f4955804b035e0aa493a8a670d461a8418582010b8216fc29f85410aee15e42bd856d19da0f143c38cf1077a0edc19b83731a2e33a40fc8cd4861714ec01e92ab0a7e15046e78385198a15146ea833706e611fc6b58217176908060d7823f055208cc00482010bf609fc7728d1680971174156403d807a118428a803d009618ec185853b0a82056c1d9965e861700f4185880887971184154430b8a7600f431d853f0af21ccc974430787960c1c1858c7c87972eb41868bb8878b333467b834b19bd0e166868dd906963672151cdd11a160d2c6cd403d839a15042b682a3007a010c2fa866d0c5e593412b43818a8a09cc215403d854616fc2bb856d0992574c22e803d2fed09be68b838119ca09bc66d438184f609c46bd42a3839a16fc22084c900be0a8c1f982ad090e011c243853f0a7615042bb856d1036056c2cd925e864b194486742819d423a1c1a48e8e84a7192c23a421985d20bb454241f5aba608620cfc06907be02241b0416f878a4b72044c281011101a6b80816f00d222fc1c0842f086e10d41b0970f07960f3cb2894550e46170c3be80410bee050c0cf81f504a658c412bc0c90045094e388898f104e26320fac4ef09e211c437d86c4833f029c5f596e9033e1bec3888f98833f0c942d7825682df0d8445f80690bae10d4153838101ba1dfa034c7b100d222fc1c0843506c203244c68cc3064e03766988d11051e349a034c7b9117e0e042178437086a0d8438382a7044212fc192825300d2067c06480d301ba1d040b792b111ba0e1206ec7ff07ba414a034c1c30d920d840348c2d20da235c06e8a392c6a29a206eccf5168a03745b8406986c2032406988bd02de01a452b81f511bb06b40a18022917b1b2446f88bd2456237490c48df8d92237c45ec8bd0a1613fc2828a650d522a5a46fc8df04ea462c46e918091bf43d488088dd8a1615c246bcf4704ea3d62129c0fb30da094a468c53d0b563842460d4ff0e16070a45fc435035d10e68fb827f1df90e06a2a88c1045e0904217843706c210ec023843907024a8c0a1901108c21bd40ad4439917e10bc21a836108720f2a462d2a308f1230621a8361035208ca45fc43506c206bc14d85fb0cd922f680f906704ea3fd204ad2ed012906a60238043035122de351869123bd2296b8886f29147387413e8e26912f009484546f38de606ba448d18f245e09d4884488f8bee2b12446c6491249220e343856a9103539426781a8850303d44408287050209bc7f394e51d15220680a827b04ea3a34a728fe890ff08cc1e8800b25bd17f6209868e887310e42fe924e90fb062400498248dbb18c426086dc81cb1654072977690f341c484a828f1ffd21de0548ee490eb1cc4af5474b880a1d2c37348718f5e4d7a431c5a325064dc42c2857706ea1ada36bc40903851086623842081cf1b5c07340b78cde02da017c277005d01a6c40806888931024224411b801a046a42ed6b1143d02ce01580b290a7023cb7a472b8cde1caa15ec85305791cde2e9805e8ad73b941b042b9a9de0ae203cc079035a) (ReplayFast.packedGroup 6 0xe7c52194d30cea154c24d846d0afa211c96a436981ae2a0c16b82070b2a0864187859d150e15643938773286e1e8216bc219061e097c330421981ae2a0c92d8869266a2a1c12f93b7046a05241ee848681af37f44b58a7f043210045438a850d4e13343b98a8305ae17242f284d927fa219c06b84d110924da4aba951f14de0f941fd93791461086612f8a87150a1a9c1d38a87150a1a9c46983fb1462102c5628339080217dca22836907ca13dc5378e251156221c9a0821914c1102e5438a850d4e133454187bb05ae172453086c92876490c5378bd10a6910062208338874f0f74542869714860bfcac481d7236646d41d390c087f72a1c3b9814114c10fd60ac81ac86d32a140b985db0e822a1c4698ac50b460ce453081bf0bda010435480a731060da469a802300c21be20a0c3f90b59017602e814103c901763bc840903ca01740e142d1808a0f546328c5d2b4a2baa147c1d705a109d671088a3051e09d471d43f38b561a8cc5c81988797396c4484177a16a05dc88243c59ff2069c0d043838b1a171c9ff88690cb60f5439683a1087e5d4c0a4844f0663068426542d1a20e429c10b8e2a84bf0614543425d96c608d45ae41f3830a28f20e5c01b147a2decb89810a839301140c28aa0828b061452540d1a21e465413b8f2a814342cc13f8eb4800b19340a28e7d039600146f48a6701423b3c13e8efc814309fc1499164800b072c12f8e7d0c9a0014068827f222a08bc1e885f9257602847a940d19d8608bc1e88e57046500160e5825f0056110c30c81c90c7e014431081eb03e60344767827d0cfa0b4412e8efd1dfe0edc0028ef681a3072c12f8051042e11fc0158e7d04fe09841c4884127b61f3c8b5807101a20404197c0690ced097e73e864d04be09fc14991690796459212fce7d0c9a3c0476783cb04fa10e20f5c383100d072e73e864d22de3c1413d80a323ee299c1e58de9240e11fc01384430c3a0f149079275045e44c49eb80510c7e072c0f9883706ca097c0f591d9000b0cbc1988004878b09ec8fb83cb240e187439383c50d460f441198fcb041217e40038f3310fe20e41b292b503e607fc89843c588fe081411791310c7e0e8e32c838990f60e0e41d87d886eb187430d861924750c6e103815f02c228ba176c84d09b50b0e4478338846b1cb434c4207840e286c1ec8235144e081c50d81bb144637f400a96e7142e1aa41f795ca840f081c9998a22840f08d45138a170c2a28441fc820705da0b0c44a83fb26d24ea450c42ed840e08d45138a170c2a28441fc82c307f6286411a8a270c2a28449d488a9104a1ce41b08773030a285c65788e1002a0c6c50942c386c206141ee921c840f08d45138773142e185450885c906c2061403487b7002a1aa41769365040e22ac4568887228a4d0437185df09ee193c50e85a7267249cc154cbeb035d08d611a8a17262a286cbbf934f14465b9c154830f0b1a0b0c9838a18858717241ec9372855308d4bbf8a230b921cf4980931514364d3cb7380150ef2176450b88b30a7616744c5869314320f9cc318833228a177c50e8463109e129c332873e846b0d8450b823505d20aa211ac23505522844207801b07b60244adc4235846a0aa698a8a1a846b284450b83ed07b6006c8dc87af0f5a288c20c8014840f03ec42e8f5e837706ec10383410586266a103c1bb0ee6103c2ee81850f1a22cc50883f110ca0f64be18e43133610748388a19061e1c9c1c687bb0d7e534c45b8cc883772e4c0dd97c5143106ee3b981850cc24a7c1874185846a06141ef81bb1436006c5c98a10837706145c981bb0b2a017c1ef83d5040e28c4b6687732b4a21a4439830f0b3a0aa499a8835034e5d94874868b121d081e0dd818507be01142ca83d50f1a1dccad296cd0f420c3c435872705524e4ca69814912620e7c27d418587be08d40dd8375030a29bc50c8e430ee614841874185846a081c50d8773055208d450d83d503765694187805f0ee60e4c0b0800d029219cc2e48595114e22a44569335272645146578185150a019c30394bd14fe557c53e4207837608d41ea878d1f060fac02f86810ee61724a9f9349061e167445388af0e4e4cd441a85590d165d94c3181a70d2a0b9467d83b9040d0dd61ba823503760f545188a2f1f0628421bac2350376006c50d926914dd08d61ba81bb07aa0d0411a986105864d1211ac1bb07aa0d04bac88a1106a22549b4884906ea17249a4823500be003451785ab02ce4bdc3c483e501ae297c1748a93083629cc1c68845163214f493c4375846a0f7c0dd83d51462618497b834114de0f94205423587be06ec1ea801b06825d6444a823526d24ea453743418e4e0dd211ac1bb07aa1dcc11a42a983760f542ca95a50f4223241874235875a1fd494b8f628377017c02283df150609945c98a7707d654fc457883528ba618a0d1c34111aa068c0dd9857061d06ee1a088d5034606ec2a1858d076208d447882a90a7211144b088cf0cd201a49874341837608d447882a90036068c2218341061e171c2c68383294e233a1a0c2a9046a23c41f881bb03460d04af543838e820eb40b585ab0b8e163492d88690cb65d4c4448548846b4c5446a81bb0b921de439e82a90036068c4588235078a233c0b583ad080e5ad4bcd874507120f3c47592af01be231c43a88c30fc5))))) (q (q (q (ReplayFast.packedGroup 6 0x45e1d6866281ab0d94230866f06e2069406a811703d609fc8a9812f22ae38d410b815083d73b041098eed1dd2379c0a8c05103d64e7a08bc28b022d035623080d502a20b9c76d8f231e3a37bc76482c70c4107be112821d03de05443f7421d844a087413f827305a5087683e834b0589085610a821c81ab39141fe80d485af0f8c77242d39dc23bcc1a58e78839f073c0ae421585a6001410a833f05160c5a166c0ff09ce1f6a165cd211a0a0d2c69c4277a07e0b2c7bf42198cee02820fbccdf069233da0e9c08d01ae182a0c7c18f03a647bc1a38fde83a70d7c1a48fc0831f442c7ce834b21a901960329092810b054c042417b89fa069c14040298052017a0a5c0452ebd00a63aa802900e6069c0c7876117c500a60c7802903c61a6c33d87a903ee052c10c828b04121bfc633402987be063c006817b005218a437f87c30fca17643b0875508aa1b2a0bdc17b07be063ca9e82bd0e1a1d540ae833f03a619320bdc3df031e01140bd870d04ee1d5422a80970f761de427242778e1a0f7c0e9c24d064505ee3b0818f0eaa05ea0c7c3df03a505760c7815d04ee0a448c841cf86aa073a0e9c05f05ae1d843a8875f0eaa0ef41db801d0f820b340e987a91006062a166c7550ec20b5c3d683b7003a1a6c3a883230cd619d41668484839f0d5c0e742d7808a0b5c0148755008a0ef402f87bb0ec2199c33883d103a50b9e3ef8f1904e63b4a16bc70d0f75074e15e81a703a63f3212cc20903ee0a2c10cc2591f65062e33d8e7d031608620e9c1d31f3d07de0fb888a812f194c04b8d98859b0ef43d481a70f820af42ec83df0c864afc3f9824f059a493cc3a86c709ba13a409b95b8859b00343bd81950a3a15ec344407582aa01d2160c3bd21410aa61aa833f0649096612c8357067a467212ccfb7067e3ec210cc31706ae39fc7d242159cfa087430f827321120b120fbc1f71df60cf478341f786ae0d2c77b41efa39a3ed41a5919a8317118433d8151031639fc13987ef1e3a3c9c1db83571e3239f4163866f1bde069476486211e46078e12386a0834b0dcc118887e831719ec0a884611db641f473b834b06ae3b3473e83b70cde062c350887f06e6045a0c5c2470462045a0a8c2712045047631e811c813302641608ed106920d2c18a40a19e9e054414880a08303081423f83a282bb3b7413c8f2682a33ad479082791dad05360a68206823b11fc30e8a8108a503ee09a8de104be006c0f940db9a2e2d3c136827119a502f6ad28c7a8103069c0f340598b560ecc7244013817a37f4ab997d7262e011400680db059a03ec0c5807903020694009807f01020164943815d0e821d4449a8151069a085408e81e3035d057698b8dfd001a0b340c58181008a01e403781a500fe0be4ab997d7250e03ec0ae85a50baa4bb467f96d5167d06960068339019214f4562418b801a02f4ab985a50baa035c0cb8eb9089a032419c4181808a003403c80fb017a55ccbeb85a5262e17545628339019214f43b88059250e104420689350316113422084bf0786112a0aec045055103ee05e85a5158a0ce49f387890f460dba05ecdfd2ae65f5c2d29317008a0ecc1d687610eb20034af582cd01f602f40ae81a507b2060439681ef024a1e24943958b1c8246c20f7c40d03de5f6c59e41ef808a17546d992171caa0dec10b9134834b4c5c1d983ad2ae61d64af58dfd059a02f40ae95eb262e0f640c0872d174a2e6c92a8bba8303169402291b7085a0ca20aec30905ee2e545d08799173502f698b8dfd059a55cc3ac95eb075a0ecc05e815197662eb45d1815d14422e5a05ec0fb262e169405e884300dd03ee0228191035902f6ab997d7076604049438761008a08440d783b30179035e3a98572813701bcc0f8a6f00de176454185c901ae081c1c9809b1462434c2ce87791e6205243e3409b81ae026c3de830e813701bc9a78a850e7a4c042048a8301ae081c2ca8a6f0bb2234cb66886910d64cd49c98fc302925e1c04d87270d825bac4bc805f0539035e06b8661061e03ec542815110d24cd40aed7bd06c105465428a830cc20c3c2e488d30bbe522453e8319114a0d8435283b3074d03ee03794010ef229bcb71981d2b56298459f80fb1486563486b40d780be16ac03783411506500406b8a852dd6227c8a2885b02a205240aa843f061d054603794010ef22a0c2ec87c7061e16342f3975309ee11bc1b6844f2bda11ac93940d780de1de42d58a6f0bb21eb4b71981d14c207f459f80fb09f60c840f782e71e9101be06b8a8305ae081c2ca8369029201bc53781a51f8501be06b8a8305ae081c2ca8219061e1674543825f11a61dcc2e496cd10ce21a49b4933500de534c39387310e5e1e843c083dd0d2a0544033815d093e1474373875707ca1014530879514625df435284a914fd05761d581f71c92096418987ba82a3035c54182d7040e165410c830f0b9201bca698727150e1dcc3d083dd0e5e1cc41d596cd10d64e4c1b4814904be3e4c0c08a3102ba1d2a037c15106d2052416b820701ae2a0c521806f073e3aaa0a8c219061e0b5c10380d7150616541b481492d9a21ac9c98fc314de522c2ce853b11a6054451882eb093e1a4a0a8c219061e0b5c10380d7150616541b481492d9a21ac9c98fc314de35045438773291605640a8859d0a76234c7c9978500ce) (ReplayFast.packedGroup 6 0x5db402f40f180360f5402f84c71685035e28284ff16ce027e2d48b6e81170e6c1c78b2312522d4201dc01b00aa0bbc02287bb07aa022c1878b77061a1724c0d838f00762d42045c0450f76006c177801b008a022c132830d013e0e3c01d8b52813f57ac393809e811757ac39381eb0116027e556805e811738b42ec85ab00360e3c5178451093901562d5800d0052022c04f85db25ee059c3c4807500be0edc1dd80d709264f9c0d380550a7a02bc2e285790a7e1dacbd6848b066d035e187830107661d641f983212a1d031602f801b0e0e2cf42068dc914ea1f2a04fc08b00361eb40f9804507aa027c1d6929716f6541c5bb409f8116006c3d681f300be0c042d5809f2bd6055434581ab0eb2191c7df87070642079c078409f80360f545bd84bd16a1022e3d685ab00360034014804507aa0484a368b7716f617243b9805f02d22d441f59367269222bc393883503a60e545914085801a022ca3685ab024200a4022805f010a03143dd809f0bb21de406b8b5d2872053c0a9826b18e6049c429857725aa129c2e2412789fe1f5c63585e710ce21248a68c1a81af1cb4bde889f10b604ba062c085001a022ca3685ab07aa1eb40b481270e5a055c3c18695019e50e429685e3018a053c2df85bb0a7a158c36c940501ae064a093c5c9001a04841ea8c7f16ba310c3b993a921b6229c4568695266a45143c280cf28725d3c0a7812702a2557c6354169a8da16ac0b583ad0e8224a40ca94051c7d055e44f885b27b104bea2694ce810b0034045946d0b56048402283d516be31ec0428c83046a22549b493a903ca3112042c16900be00342d5808b024200a402283d50f5a03ccb75889b103a021497881d3071a0bec0eb944d06c502160b4804501e65bac44f885b0d2e022ca368c7b0b9600a43ac890b010a1cdc32080f1029228b42a68c6d089e023cae240f18fea191cab3408b808a022c0ab85d901e231ec3bc812e81e3022c0ab87ad005203c40cd87590e7a16ac2a1890b0e6e095c228816b24d602de02f948f016e160a12bc029011603c40ab87ad0336150c4858737008a1d640798a8300be0c1434b86472b7246a433d919b067643220cdc04501e61cf40b4860b05f64b9402f83290d2e075c8e6845d219505a602287270e5a135a0abc08b008a320c0788b5f001a0f540cd816b02d2059462293a9114e4cd411a8c7b02aa055c12b81aa8337022c0228c8301e22d7c2d583d503ca31149d488a7266a08d463d95eb02aa1d640cd41e5808a320c3b983d5075a1fd494b814918f65bfc11a855f112a4da4b3986e081e3022c02283d525ee01d41f28c7b0e5a172c0788c83260a22549b48e2517263112078c0450116059c0788e95175e01d463d872d0bb62a0c2d587ad0a960bcc62295cd183a0ca46bf839122461d6417840f182ce0794022807518f631b42c7872d07aa320c2588e36811700a41ea808b01e24bdc03a83e5058a1eb412f82d317264bdc1f280750b920b1c1738c71267e30fa173c5072aba21a432d84b1299d0b1e3eb85c9058d0b4e3eb85c90e4e1cb408b82c798fe310c63587730e722d52162c0f104bb059c112c04503ca1eea078c08b0b9200a407887ad0e7a027c11287270e5a0d04af5860b060e31ac5d687972bb908962e4808b01e21eb404f975b034a1792078c08b0b9201141ea87bb04be097407895eb0e4e08945ac8b630a0e5754aae422584be172400683d5044a312463881632fa2181c63c42258ee608943d08593187d03c612f85c90fae03c4162872d1886529c63f42c584be5b3443493350cb6219c1ea87a12eb25d3463f8c792ea6113c3d9425d811600a41ea816b022e0eb43a08727252e1f5c3d0877318fe017ca478025074103c61ea8b5904ba141c3bb955c811716ac014804507aa022c0788a31058a0b4c3dd42c58f5a0bbc28582c5278a2d72078d40100ea03c402283d50f76097c1639861188631248a08234858f0034280986108b23102078c08b0b9216ac0068029008a0f541b2809b058e1eec17392f702ce01d41f28e9505d6140417c87731c4a229c99a8785024e03c40a7834285f3003422c8c7885d74bdc1f2878902ce00341ea82eb05f2219c43493690cb6389463f872d299e1e0c0a4869500be0edc1dc81990d8608cc190861305790be62e494890bc231fc5d685611c4a0e4445488251126306a175c895113e4da48a28e25291231fa173c3d505a74f145ae825d0e5a227c8a2885b29125d4c280844f0a322d6a163c3650136022c2ec87ad05de142c1628779025e50045ae42c5a912084e43493350439022e04583650426026a10ed7bd00bd084e01493c504261eb4292800d07aa116410e822518fe31e41d088510d2a1a941c18714844b172498283f710150876396812728ce31fa109d3c50b92027c8bf81eb0e5a306a0f5c50b2ffe069643493352dd6017a045c1a5113e451492d808b278a310a045c02908a205ac08b83ad24d6022c04996390e82017ca47832111fd069601483d5034a05ac08b83ad0e8249ac393808b01261e0cb1c869500be523c19090a0834b0f549e28c43046a31243d6805f2f7a027a0a8c52d001a00a4047950308b61c1c062409983320ecc3ac800d00be0edc1dc866f0642184c04c405b82d614ec0aa8e2d252e167ca3695af2c1a0ea40cc805b2a5504be0aa859f0f8d)) (q (ReplayFast.packedGroup 6 0xb545694047a24e0cf419f8fa30876451a01dd52f08c21c442654023877200a444b4017808a1e7c4cb4001800215dc03085c5015e0b32008c01b007602145c983b50eb20124080805f00da0edc1dc80110e0e092c11f80170116020a00bc1a703ce063a008c05f00da0eec1dc83b700920044042801b17260ed410287590ec61d4c01d87ad0bb600340148047034e50cc0478017008619bc33684610bf217ec064860f0046199437586cd00c21c542c484b31a2e0e041c282a304e61bbc6c7811d0e35023ea7284fc808f011c0d582b511fd011e080800d057a19bc0f794e7008e07e46f08aa70de101b6a7f81c30022006c006806d02b6100c05381aa80db07040b8858503860124080803b001203e4047806d0dda512a047c03b038607040b880490202002428980f88093017c008803b010a0e345c987ad00920f54187809b030a07243df95a28023006c5c9803b0f5a0f54024805f0022026c10381850392165453d87bf14da17249b94011810a006c5c9876300761d64bc3800d0ea617ac02f868b0a76176c53a81a72bae01241da801101061c1c47f408384320af2008c05f0d1614ec00884b51eb9004627b805f0d1600341df808b01060042045c2810222382470083491c2d021e85080d503dd02165c980850076006c047808b0132312404394ad18fd021e01d8087013d026600d803b010a021c047808b0132027e2ce853b0bb6017c3458a751fda411c80c870704da40aa04cc04507aa02f41ea95a518861654888408b808a0f5457b8afb0ee6026457d804904be2b8c39c804515ee027c28385930116206204fc04515ee0f5404f8ad51015027ebac87272ab5023e04380850076006c014808f013e2bbc05b8b110092081c02f8045162a0034afd8833228a181cc208b0a816f011458a83d52741027e0228029013e31940b085db00be02dc29d8049039257ec180882f272628fc64b949d0292069c0bf902b00ce1c1c7488821000902de0228c65295a329204fc3d50b921654bbb944910d221ac439865b272620d40ee90e905ca027ca2f83e700ce017cafd94c1186e1674024868b04b6051204fc04914f60bd460a408f87aa023c3b99717016e17242ca94490f421c9c04f90fe816f5f141688049030a003402283d50c0e315c5c58c10811f011404797c515d5023e3b983d5016e22549b49367011d02de1ea9759046a1c9c04f97c515d1027e3b983d50b3a1dac2c3873528824d62043c045010a00ec00d802907aa2e4c043839d071e4cac577808f80924f22043c04507aa1e443b9808715ee023c04cc83115e9023e3c8808715c61ce40228af70ee60f542ce808b0f26229c99a97590e4e1dac37a97870e76493c154846100bd022e56a8ae2810f1dcc02283d50f4a0e4c2ce8c450b2a1e84393876b0b0e1cd480581c0810b1eb401d407781360e74103403b808a1eec01d86d680ab02d40bd403b844a06f40b881730aea01143dd873d0036003401480550eea03bc07587790f5600ec3a3837f0d8e04ac09487330ed60ed412a822b03bd015602287bb0ef208940de8173008a1eec02f873d0f56003423980771182138c02a407792f24cc202ac4490f8601b201dc00d01d61dd439e87ab0e8e1b1c1bf87330ed60ed4043822b0621006e042801b0052011401d805501161eec17780770426496a03bc5cb0e5a02dc2a1801b008a087444f88a110b620d403b8b690b1e151c227808f16a60314a1c8a38811f01142288117075a242c39b811b2ebd01de00d804500ee2d4c1d68099013e28e203bc01b008a031451c808f00ee214a062c01b008a0c3406b4099a4fa026205bc543003601140a481a70e5a4edc10e889f1136228442d881d145a2da4062883504ca0c3400d80c50e7a16ac02280d716a605ac08b83ad24d6242c39b80b681af5414c3140c587aa027c1c683b306c60bec0eb805e8117006c01d805500521eb404580d7029203140f983d50e5a172c078858d299e38dc32d8b6d10d20714aaf8b7481e31cb402283d501e1031600d804507aa031408b87270fd603c65b4858f1c6e2dfa06bc01b287207cc3fa80c5803601140628b7f16da1f84bf2838f10e620d4afd805e818b150c3cc87fa81171eb400d803b00aa00a404580c5113207ca062c1010a86006c02280c516fe072c59483b30126420c8a540c5803601141ea8e430f3208d45a988a124fa20d404cc10b05f5022e0a987ad003600ec02a8029008a0f5402f80c503e6022c04c86952ba62f1417e83a11649031602f8153034e1eb402a949f0a66540c0b4831f0aee031204cc05f034e0034014808b01321a8c70c40998766234429292a081171c4419083b31d3101562d5800d0bb64bdc0b387890242097404581a702a60154006805f2ba61a7c38380db07762a9c2c4869d02e9022e00685ab02421e240b392f70132124a02ad2f7005201540d3805f076e0ee415e843b0d460ecc10a4055834e00342d581210f12059c97b85db0052017c1db83b907760c841d9938f11a20014abf80af2a7a171419d8d171ab209fc669403b808a01543dd94010036015417780450f7600a401d946d16ee035c04587270eb2027c5b381a52ab9027e047821b10a5022e014801b28da01145bb80d70b56022c2e4873d022e074c5a88b230612049c2ef8b6701e2027a093c87310da20d4443986307ca) (q (ReplayFast.packedGroup 6 0x2552026c0050a1d00060008136809300142124047800a0f1a018c0051d6607c43b3402f8b5600141d9802f00621d9c9df819d04923f3a018c02f076600c40cb4045af5a143a018c00500be1cac01783b30b56259c3238f40805f0ecc0068005034e054c0aa88d1005e4e3c2b9862b277e2f9454c8465008900be018800d076623440aa81a7000a16ac049802f17ca1da4bf48044805f1cec2bf85790126023400280590766003401780470b8a02c425685fd057900bebe3802e808f1cec00680470ce218b42d786830295011e3a09616806305540a98047012600141d9824f0ece503c0d3800d11a216ac01884130155011e00683b311a200149c785730c564efc5f28a9902a6055423281a7008b242c39b80aa80630014719402f876600147598767049215ca014cd4510220c9a011c2871bdd006e14482931bcd005e8aa827d235d001e00b819f015201a41b0800511061c4c02180070ad5006600c801b050e09ec80a401bb13e40b200cd89d1d19005e00281ae801300248359037050e3a72004c00905261e2a004d02d05163a4a003c5fb07c100161ef8007000a002402f867b002e0ef401281ab29ca0194823401784ee005c7c5833d209d005e19f83571ef9002600380050402001c004824504620014102802900be19ec00b823d0355005e23095c1004a225c913900f212641ec31f8a8a800b001c00282b5002e0ef40224017802e001c21d805e802f001c00d81f9056a002400280230462005c00c8031005e0a7a018c007000a0ad40224023800e006c0fc82b5001200140148031048a008c022c6e900bd008e15a829f0c920ee423081a700c634740118d328063001c00d81f9056a001400b801900be00be0d387d105160f0466884e480470b246594019a096424c19f905c8023175ca99400780be001400c80110a52001400c8011000e344468983bd05820efc96e88fe802300440174007803214a4011826d00320ef43ac8006804700640028fe91ef60d4c1af902b0eb240ea00cc005034e23fc1de80192a1e3fa48148759067640aa00cc005034e03b4022803103061eec376870511fe0f04014802305063fdc68880191fe9008e00281a701da00c447f83c1077a060c6678281096a1d640114031800a069c47f83c103061a1c00d85d909ca552c772402f891a0ef447f4023800a386447f83bd008a1eec3828cc70dda00a401181d9050614dc74d80531d3d008e02287bb000a386438288ff077a331c1dc8e87082a04ec089825e80333fec25a80311fe50026004805e802f5c0c81d40098012001400b801900461f7422e86a30315008e47f801f877a025c0174019800a002400b867b00320ef43248e190c8a264c03140198cf623fa00bc1a70bea0046242848d0dba0b02004c005003600a43ac832b0ea6017c00c800903da00448508d1911fe02d40bd83bf26b64b72008c3bd07721924008838b0b02018a004c029000a006c3ac832b00be00640049003002e3f9200cc5f50fba11743518086802f0a14141826d201e3a2415390008013017c00d875906f207ec00880091a720b2c69086a30692344a008c5c11a6e347c1e983490fba3442004c76306f5001e812835f1ef1001602f801b0052005c00487070032007c0038011008e069c0118fed20ba00141488ce08047069c00d84df0e9a008c7ae4047803200ea011c023291d00167f6905d000a0a446718a74807750e419040118052006c00b80090e0e006400f80070e225664017813d002100be1e083bd0c9211542e240118022006c01480a1000a05743e5864b09be073c1aa87ad0e82203423c8177069e16742a8848108f604fc71140078bea1f7493a823307a2001400385f909be07fc462401f80320024388821f0036002438386fb0e2200641958759003e1d4c19080171eba537c1de84fd00460e2c357813705b229d4acd8d32804715ec2c08a74803f0c84080800d016a069c0918601028e1844026817b077a007a00cc0090e221c1c00b801100360c7400c802304961d64017803b034e079c1e28f8906be424a01dcf5d07820ef432490430d6634b4045979d0ae100be00d80090e0e00641d5802380463d741e083bd0c92123412986451316242ca738ee48047069c0f383c520ba0d4c7c4401980121c4437d8707002e006c01484612afe08bc11f881f0032069c2654019866242448398f81201e592416f8ad6801356e400480cf0045002602287bb002e0074adc87790bb2006c2348649001200644c5815b2871008e1918205008a1eec00b801d2b721ab40148f5d112e0094230957f045e41ec913900f0c3a189200bc3b7002e069c011802f0342559c3ac818e805f17d43d3823f03ce0822011c0170e0e033c4764017802e0eec1dc83b70022006c006804500461c1cacb87c30fca1eec35d96b50f3a06aca1794e72f5a56e4191826b056a080c325820501fe00ec1258137270e345c01780471a7d00be0ed802f03ed011e6698cfd1aba02e465a403ba5d211541ad82af270e10f486f4023802e0ee41db82e5003600a4022952f08c255fc011803b0f765ad4adc8323020208fc11780050ffe1a5c023863f0092018419f9247232239ac793820f2475018623083751c9606048f240498d2e11840ea83d50e4e10ecb7596470416227440a8295009247b4725820f23c9012619e83671fba) (ReplayFast.packedGroup 6 0x3c3a04cc293101d025e8e282871e41024e34b806080430a2401040918002419a047c001057212fc15d408d80025342044c0010111022e37d9552810f000478b408580020242041c59f01390206000900880db000483840698812189a032c0011079018e009801480c30004835405f80021f9a02cc0010a7e1e6c0e886870a39015600090688087000402183e10bf621dc0444053800203d2026c0011bc5012e00082a08093000443c404780020b8a022c001217500d6000898c80670004389402587b6106200fc3e702f9002e0a6830e800b11fc8c64001803e001402f800b0002069c2474001800a00047c6400b8016000402f8045003e0014230869b004a3ebc6ff8fd71fb618740198e85257a53940408fe08067343c01e827f01463f8423e86351fb21c243da402580be007c00282b5095d002e02f800b004a069c15a8048804b002c000805f003e00147d78f951f71002e000805f003e001402681a71f5e120c7dc400180be0034002814900a6009448580010cf6015402684772f5a18c425c96610c0a1832000c053004a017c1ef8001064208140058461227a1a6c11f8033006a011c367932f008a0014729833d1c9d011e02f83df2b7100d60029209067a479a019c005241a0cf48f5400b87be017c0008321040a014c012890b0292007c002804b08ee5eb44c985d3006a598438e9387096a1c0c96e8387086600cc1b580e701a1000602980250292000402f83df003e001402c86910016011c26f8f4121ce45cc23b827920b9016602980251216017c00f8005063a174c257402580b2017c00f8005082e012c0a4805f000a0f1c002802508b901660a48005009653941e340538292017c00280530ab611841e3405382921fb402983bf2b6614ec002804b1a7a12d2025c04b00bd014e002805f0f4e03a2025c005003e12ba022c045034e0014029804b2ac9014e022804b003e00141598a6729ca071c02282b329ca299c3d3805306ae018402c804514ce4b4a030c0450566539453387a700a60d5c00281a71fc1016602282b329ca299c3d3805306ae007c0028273034e3eba029c01f000a465c925827323a1012e02296d300960d84218805280ab007c850404b808a012c09696d3019a014e00f8005204e01547ff404b808a00140008053009634ec69e803900b20ddc1d5875d0129016602280052da600047ff801f204e0ed4125805f00ab09b481e404b808a0014b69804b01d1014e002804b008a5b4c1e34045808a0014751404d803e00144aa805e8097011400281a71d45011e00083b4808b011405a801f000a123c02f4045803e00148138a67000a40f4138805e803f017c1ef804500961a1c1e0801f13261cdc381870909ca0a9c324856f0afe15f4262800500021db402383b504962f6cad481aa8097012c113864907820014026898b12160a94824404d877a01340d38250809b00146ed40458096014c022899307821392022c04b0cf601340224053809a0014025867b084d01361ef801f034e19ec1de805280970f7c00fc01f000a012c02f83bd06fa069c82440478756002a00fc687000a012c02f8001077a007c31995d71dca539c1be401f8d0e007c02f83c1001a0014347876509da4a3c2b78326803f017c1de83c10e4a003400f804d0d0e18a432f8728803f012c02f801f0096011c126800a809b012c1de80550096011402f404b80be0ef4002887d009a009402582470f5201cc12c404b800a012ca1483b9038101363ee805e80970ee402f80050e56314411e87dd004a03ec0568ee507c606aa024c0050d71011e02f83c1077a001425b83ff09c900fe18582ac80774ccc0094031818e17cc0d6402f8d0e0d62012c243314d002e02f83df0646017c002800b0fba012c257400b80be0014018802f001600943248d3b00c500be002805f00621d04017870309da069c53a848e8063001469e402f80be0f7c01d400b800a4252000c001000a002cc3b816b075a4be43a0802f24d651b47168491007e58740ca400b806200bc0008005076e314402385ab00920f7c02f832125c6002cb1c83bd29b600144aa86dd214101261ef805f25c6002cb1c8165076e0ef4a6d871f000a51b4bd68199009a04b4819823b2b2a075c77a404780020edc97b4001806200bc024805f005e011c1d88001064200c43ad874f000a014c0c881a700c20164276897a80c3176c2eb958f0aa9016602383b100a6069c01780010642001453a895480a700140744045800a25ea000d4390062011c0d3800d0b5604840c8802f2e1a04043ad83ad076205e4002805f000210340298323008a15f42de949f07a656a43ea8cb70d55011602383b1075a00c4206805f02aa069c017970d0eb616ac00281fd00b229d41e9871d008901660c8970d000a0a3c20680051002372a029c40d000a3b1c09a8591100237346e588211e35000602f81a7001a16ac090818d032200c4017970d0e9e0ec400285d918a21de4c1683b90002508415e80db270d000619186fd0001012631c83d100bd011e02480050ae655c4023802f0d42017a024c031005e4b0c023c0050c2d00c60188361005e00141d887670d423acc39d917909e60d8400287670d421f4a018c00522f200bc02f80470d4600c433781e3284a16da023c05f000a45e42d58047034e053c024924f077a62c402687c30e06)))) (q (q (ReplayFast.packedGroup 6 0x18e05594450672017405381f900c5029e053805d02d6276c4ee883f2f8a2dac5c989b082d702ac096c339288a07e402e40ab800e029c3c687bb01460172053c05d1bfa06d409680a701560172096c05d07b204642e48f8328920fbc6054093888212fc0494125861a0bdc53140b584d25dda053d7c515c9018e0038dfd00c5017600381250232017463880b51372047408d81490bee0f949db8c6b00ea16745788595146e542439a8c3f0bd605cc05381be80bb001c05a89b902360474020805c816b001c0928119025a02d42e4877900be29f45ac96e3023607a43bc97fd17be0f943a48743249e044a05ac00700be29f45ac812502325d6cbff887327a60d8408e80b5045904b60038c7100be29f45ac81250232305c1a78398824b607c003812516b2004c578886f14fa37f4637815f18e217a460b4125800e26e419c888f07ca049453e8dfd18de607c2d18c7106c25b5418286971a5e07a2092c00713720492055c1191c8602ac03a9861025902ae0c980ab025b5f1462640ab800e2d9c1f889d30f1a04640da816b075a1eec09683d9133661dc19f80aa836b003408c81b5075a05acc30874107b21dcc94f812d0736074c9a387272bd60d743388bb483a72d9c303802c825b0f642d581d3059e04b443a86b7005906d60428119036a2e4c1ec81fe83a71dcc1ec929f059e2d9a0dac085036a2e4c55541b5800e0f643b98119268e0b3c94f872707362bfca698aba8253528c6154119800e31b408c8c9703fa2da40948c4f036a2c0403a8799191d06d600381b507b231b20dac00713ae31b408c81fd16d2080c54681d3191e04a46278397192e1ce461394b301e606d442a81dc836b001c1018a8d0232325c0948c4f0e7231b461381fd16d24da40da8ea703d1080e0038129189e31b408c8c97184e0bd41064129800e31b408c81fd17262da208cc007184e1de4636808507b203cc17b805f151a080c5b483ed0232107c627882b080e510c0948209a5ea07a2101c007010a017c6368c2701e60bdc1ec87790812071497b8b01073a108c416865b03ba323c29d859d19ba1a4c4bc42018292046a0fecc9703fa017c54641fd87b2574461341fb800e56e2016c02d16d2607c5b68dfd0ee62dac1ec93a3168101e63dd806c805b00b45b581fb169a0f6403c80e1875a0eac5558609164101e60fd8b4d005a0f64070892f00f22aac1ce80da80f301e493540e183d22dac27f85dd0a6a0242016c1fb03d203840428b4d03fa2aacbbb886726d22db43b98b6d168200b47e441ff800e17241a7944883fb51b40428b670fea2db42c683d90e5a052471b40e183d228cc0428b6d01c22d020fdc05f146607a40fe81fb16d107f60038013303e2aac5b688291bfa2daa0fdd84110e620d41ec9469168107a600381e9191231a46fe8c8b067251140fcc4bf08820f6c04941e9800e07a45b289d118d207e403a81d315fa2a241ec977710e620d487482f5184507e6be996cd000e321c0f48b6518d2219c434887326d2196c41a81f9189654fc6468409269e4bdc6458c230b662bf20fcd86103ba2bf20f4c1f903d232320fcc00718d20fc4432805f06c25bbc54441e9800e31a40428c8b03d20096012836083d3001c63483ed184506a60d481e8828b0f74036408586c20f7404240038622000c13385fe824b0494a22413b800e0c8a051c3d900d902861ec96be81331f345a540978132025c0304087ab7204ea010c08701460084050814480430084b2b40a3814600848e741f7856e014a000c0011c7100a60008028802f000400b401980020062004c001001100c6000803083e700041fa41f1800209ba0f7c001079507b600086b483d7000466c41e780020a3206ec00101b907960008274835300040d44079800201e20f1c0011101000e000800283bf000437941db8002119a0ecc001193d031e00080c6836300040d840c1800203020ebc00106a1074e000876e83a3000440b41cf8002569a082c0010209072e00095bc8393000431141c780020afa0e2c0010539070e0008964837b000416d41af800262ba0d6c0010cb9029600080a4834f00042a741a5800210420d0c0012e1d067e0009618833b0004a65419b800248a20ccc0011985065e00082b8832b00049b04193800219820c8c0010a3d063e0008ec4831b0004788418b800236f20c2c0011b75060e0008f0a830300046dc417d80023c320bdc0011ed105de000921482e300049124169800245d20b3c00120c90596000922082bb000489b415b8002487a0abc0011b6d0556000922282a700049154151800246d20a7c0011cbd05360008f14829700049194147800241b20a2c00121e101ee000807a827f00047f7413d80020aea09dc0011af504de0009062826b0004693412f800232fa096c0011b4d04a60008db2824f000469441218002330208ec001035d046e00081ac822f00041e7411380020f32085c00120dd03fe00091ae81f700046f540f580023a4a078c0011cb103be0008f4c81d7000471740e9800240b2073c0011c19036e000905281af00047b540d5800239c2068c00122ed03160008f54817b00048be40b9800237d205bc0011e7102c6000922c815f000489d40ad80023982055c00123c1028e00091b881430a140304007800e027e000836107ba41c204ec01b1c89026600080991d52) (q (ReplayFast.packedGroup 6 0x30e097815708fe061205cc019007e01b429581cf01c61a1c0768084807f030c00c803f017204e42398718807f030c00c8705007d030e34380190d3e04e438087288033002c00481050d3e006205cc4bb0e021c1405640b38a4a000a057c03b002902b629281d90005026e073805508fe059a04ac17d0166063201fc1390d3e00fa049c0b1015a085c0574085911a072203cc08703b101de075814f01e2195c05c406f81ae11fc0bd405b8e1a01b2026c70501c500ce092814101d1009601280cd009a016c153803280b703340658232809b07dc026403180621b7c3698150806300c407f403982d2143406240318daa054a012c0c3019a04b409381350e0e0c9c0e5401d8122059c23d8054800312640008002801f117c063800f0061002e005803911960074517805b00de068c03c80251362021403b4025801600e453b806f003a28bcbaa806f0016007401c8025145d01e6005803911960074517805b00de068cc0f8077907e29ea01cc06f00ee0fa401c805b072e007400581790636607c08d80850292039407983d9169201b409b80db0b62075c3b0967d0da2015203bc039303e016c037801d1472046c0a480e4807301bcbe2806f00b60e5c00e800b02f20c6c51e803907b252b40cc830f0e4e051202dc20700b6064c187405b80b65f8c08d405b803a00ec51c800b14ee058c03783e907b20e3c1a081988073002c03783e907e229ea005c039040e002c3a0806f003a0f641ce812700da036c1d587590ec21d8c03c8055061e40e4aeb80e7101204fc1118a29148e607c0a24039801a1d0403785ab24d60f64093813525da077a005c039040e064c00540398072016c00581a1028900e602d806f0e82007451e83d90ee606ec093806d001605e42ca80b5073a1e8417280db023a1c9c1d587610072575c51488090421016e2ec806f0e820074005853b00b6167410381f32eee21ac9c983d9016a0e7403680db07561d643b080952f0e0154073814904525494514400b861e4edc0a487f5001501be03783610136101c0d3811c803b00740b98076803b046c04981c502860524204801d00ee50041038397065a0d94bd195e907b2007c60c830e803f07140a181b10812176c0ac859d033e03dc00f41198362102428a81ed28e606b4313409380ee024c103803b00ea4bdc18783e507b25f141c793771541024e03b83d92f8a024c55097c507b217249fa9448812737f419c944501262a8a03bcb9302320f6403b8a770b9206d453d81bb28f651220dac085172601dc0da81b92802081a0dcc9b1023229dc96380b4836b0464041c3d9010501de5c9811907b2233401d82c3158a607c103807707ca0524a628a7a8107038c03640398a7600e4041809483431c9c03783d902be0e740cc83f103422a841009784828b01bcaf58207073a16742ac814900de0f64006815f2f0a0ebc5508dfd028a1254001859727f24f920d0d81f00de0f6401d820702be1c9c0cc83f12d3506664a4985b083906562d0800282e70d9404d416b868a01b20a2c5dd303e06da01fc71508e6071a003c007007d01de003807680df001c037409b800e026a0a0c00705fd04b600390d0821f001c0874129800e2722092c007064104660038a6e8227001c63b410b800e31d2071c0070f7503860038c1e81bb001c5b040d9800e31f2055c007190902261b08087810e1184046811d098200d406e819907921392043c11b0c6e11842a981450eb25fcc39997f5023a1c7432292d880f30f64396810a80d301a4021c03300860022034c08903c60a9c0f340658ab2031c2f5406383b604f202ec1410b72038c0a081b9287e16d43fc856505d9015e2519451000500b6288805701e1007e20481a109d601a2009c3e72709000e00f80030026046403185950b1a2c140c98c92803f0174009800302320d8403196cd10e620d40168b6d18560ba400f80b518a66184582402d80ba004c00181190b920d841ed80630251000e042805d06c2017c00183db0269000e001802d16d6018c64c873d0ef2004c08c8a8f0b922f7c104402d8006018c64c806506c1004e00180631bfa607c64c400386c2000c055800700f2004c3bc805d06061b3c01683db04d6021c97a40aba802004a001c00300ca004a001c05d0026607c08c8303000601e455583972eee0f649e1400380f2004c00186cf169a02ac3bc8409038a173c3908194815704b408c805d000629c403c8b4d0026102497b826315c901e600180ab00f2017c53840ab80ba02ac1f48024815702ac0094079802601e4055d81f023101e6055807900b902ae00980ab00062b9498b811900ba036460540ab80ba000c096811924ae219c07e94fd1816029e1f692588027004c1b04079871e245a009c0070d9e01741ed869700c201e419c84bf2889000e1b080070d9e000c00987bb00ba0f6c0364013800e000c031801317262c144378a9100c62db40af805d073a5d8a001c05d0e92000cc0f8119260e5ad42038b4107b20bdc07080b5034a2aac93595812cc9000ec0f805d02321de4b5a84070362044c08b8333066a1a3409280ab014e07440b5830905ee2e641d581e10cfe000a0b5c0b500b902ae02e80ab0169049608c805d00be049456b8a1d01b30f6406c4125800e017420386cf075a0d84adc81a48157049402e40a78d9e0f6c34b86ad00c1) (ReplayFast.packedGroup 6 0x161c0e083e50292003c02c8179002606740a1874d011a0aac3a980c080270e7418083d7000e019c210400d801e0034005839d158a052416183e50b320f6420e8bcf105e1d4c3ac939300ca05fc0338022801f002c02c8b93001606cc0098345001e26c43ff800b03660d1400a8161015604a4071877305862b14a2283e501c2052427b8e2511524e4c7e18a3f0aba00e408681128027003c055800b136217bc079801f002601d400a81610b2a1ffcb668dc110d600ac9c990070aad004e2f780f301b21634009401f8b16004e4a780e0801f1de400584090e7a446c007853b003e0462007c00b081226c497b810e801700cc00980f30016172400a951310d2196c00781dd01b1003e00980f30b920054a89886b2726165400789b104023f0a007c02d0bb21de4203898b022e19241b0400b806600540058013014203ca005c00f002a002c00980f32eee219c07e80a70b2a057c4359393030e2e7c1f283e913620eac03581a480b7065402d85ec80bb040407c403b82020492014c1890051000e24b80028057115c0014013b03e00b2005c02d303e00cc00a80f30b92003c005977710d64e4c03b952500ce052401184f4801f00b4007981f01e5003e06e800f136200ac00a977710e620d45a383d90025003e007800b007614c4079805d02d60054bbb88690cb624fc0ee807d16f100ee001806d01e6017c2e4859300e200ec29d83450bc22de4c4c801480db003c437800a80bf000c2c996cd10ce212402f406b85ca02d202fc02d0bb21de4b5a92f50b8a1a942508b728077164cb668869266a003c005805d127e00b427c8b7315ce4e4434a86330f06555402f400f801e0054015c05d023e01b2007c02d303e00ac00180dd127e00b4079977710d221cc32d8835001e07745bc400faa6e003a015c0dd005a00ec0158b7880bb0f6406e402b80d6607c2ce80f32eee141c1ce802a807701ac36d80dc805b01740168079007600542e5983903ba1cb40af88591702226c42b405d8156037401680790bba06dc01d801503ba01bc42a402d805a02ac3b980790076005406e85dd036e01744d887392cb6038202ec02d01561dcc03c803b002a03740af80d9025217740db8d4101c20fe402e949902261ff445787950d4a175428897a50d7500b603c807f005a329c01d801513f227ec41f402d80f2166429d803b002a057c2ee81b72e5a00b4006839d2652125400187f7147e02143f486b70a22128cbe485852d2902164f389e9107d00b603c803b2e5a00541ec839d141a00ec00a815f0bba06dc0809329092a05d4001856700d61fdc51f800719421fa4220802d01fa03ec083977880ff2de403f8b8100f200ec2ee81b72f8a26c43a08015073a0f643b9893f083a4d644178569272628fc297800280ff54445c0407981c6027a03bc39d0fe101c605180dc80df583c070405f81be5ad202ec6b100b9016e291800280b3017c0054033801a017c1b081df07ba00cc03f8006805700ac4354051817604e4005401b8036001a026c0870c923b2a023d2451cda11fc91e402387ae001a00dc09d0036008a021c1330482049200bc017033500e628b800280574e4c158949102fd009e07289b0804b04f434186850c0617ec02c8d190b89002609e88770149001e0438009000e00945038026804b00240038025017e00ac37b81cb0c52209a015c009000e0094043800102621bf40fd40258012001c0438025004f000409881fb065e02b2012c009004a016c0fd40258012001c0918131004e00941028239054e01840158077029e1b4c078402b804e00240038131004a0a6c33c82a700c208e41028123010e051c015815b02f6057436982e0804b0094036402b80c2048c09880910a1a02da013c02b004e00240fd80cf000d00ae09f8007001201840f78279017a00ac098832e8057018413c8009010e001c0f280bd000203443868039024607ea003c043000e011c043802b000201b4295804c8057001c023868700561ca2026c687010e149c00180c501860214026400781ea001c0d7404f820207ea023c007008d010e021802b800e0024013802b0e224122015c007004e002404380010e1a4122013c08700560022003c0870012009c003802b8e121c0c0004007810e002402180070d360002003c4f700120b940ea80270d2a001c14b8813110a039c063818f00a2021c0be802b020204ac06a804f031a025423f821700e21f2495a95790dc9001e00480e7004e01e40038087001200040458043025601ba045c0030a4e07ea03cc0e7010e040c00580790002022c29380028117021c04d4079804e013e0038008804f039c063808701720024030800100f201b404d804f02fa05740b281fb042e01440138003020204ac28d8805013205ec16e8155011605da027c00303f60404095851b009e098442087cf0126035c07782170211024e13088410f9e611c102813a809f00ac06a818d031e013c10b862101320b740a6808b030501e604380b90002002437e871100c2031c073809300f205c4058814b07122d2a05cc00900b602e400440c780120a640e58009045e021c09d84ab0e12000205cc2430275010e0fd80098012033c05c8043097e002205cc00b0122039c08a80e8803316ec0fa4009801200640cb803f899e06aa00cc0190caa00fc63380b8818b062c0c0847f0241))) (q (ReplayFast.packedGroup 4 0x3c02c8305000a006c028811108e63bbc3698ef0800701640018013000e18a40188033007a07c40f586ca800f01ec0e382430075000e02c800300c600ec12180348007016428485030a1600143e08057000600ec127805b000e0f6c08540038c5200e4019849f005a12e426080590a1200140698191022e0094359801902de12242bb8002802f001402c8361060a00f46c28d830082070c00b81cd0c5e00c401986ca80830d8401e8005005e010404b402f8c5200ba020c0a906c201641828005007a360c6c28326807b003c02c40138d9e004a017c6cf005d002e1d2800a80731b3c11040338d9e1f92018c6cf0f8500b6367872880535f6400540278e1a002a011c7170015007e381800a802b1bfc005400586c2016400a804f0e121c440248059002a013c04380b30e1e1c44384803d0086001c023827d0526001400f802308fe374c3bf8f1e804737c4665877e803f375c3bf8f24800b461c0028e3c802b047408d80c9002a0b5c25f8052802b00a40474013839a088403d401180620182007c6cf009d003612181a88017002c0068083001d002e005840900164bdc00a800d01e6003c08d93070292009a006c0af0bde004c0058ac5001a01640bc81bd033a50bca73816d158a0ce402088230b465114008805c8027002c19c8ac5001a) (q (ReplayFast.packedGroup 2 0x154040803702cd000e1b0800b000600140438007002a00a426184a500e60022003c0210c5e001c01080050d72012caf080228017000c002801f004e0034005804d0089002e00180050112002a003c66d007d000e1b08017000a000c0178007007a0f742148010800f000c01780590a120014265802b0c5a) (ReplayFast.packedGroup 1 0x1b08003000a021c1ee801d00d2016400783dd0076001404380030002090411b8003027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37864 : (runProg 6 (evenMask 217) (s37864,get4 s37864 0) p37864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R (R Z7307 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z986,Z4693,Z7744,Z986⟩,⟨Z1604,Z5498,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3825,(R (R (R Z7382 u16 16) u64 64) u80 80),Z176⟩,⟨Z1106,Z4862,Z1106,Z1106⟩,⟨Z1856,Z5779,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6913,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4074,Z7476,Z353⟩,⟨Z1215,Z5024,Z1215,Z1215⟩,⟨Z2058,Z6138,Z2058,Z2058⟩,⟨Z2878,Z6994,Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),Z4368,Z7609,(R Z587 u16 16)⟩,⟨Z1407,Z5309,Z1407,Z1407⟩,⟨(R u107 Z2237 107),Z6466,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7179 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R (R Z7327 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1004,Z4745,Z7777,Z1004⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5550 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6784,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,Z7405,(R u1 Z195 1)⟩,⟨Z1127,Z4897,Z1127,Z1127⟩,⟨Z1890,Z5849,Z1890,Z1890⟩,⟨(R u102 Z2779 102),(R (R Z6930 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z380,Z4196,Z7509,Z380⟩,⟨(R Z1248 u87 87),Z5199,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2085,(R (R Z6252 u16 16) u80 80),Z2085,Z2085⟩,⟨(R u113 Z2934 113),Z7023,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4480,Z7643,(R Z617 u80 80)⟩,⟨Z1430,(R Z5339 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z6528,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3255,(R Z7201 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7344 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1027,(R Z4785 u87 87),(R Z7836 u64 64),Z1027⟩,⟨(R Z1677 u80 80),Z5665,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2588 49),Z6820,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3990,Z7425,(R (R Z273 u14 14) u38 38)⟩,⟨Z1146,(R Z4952 u87 87),Z1146,Z1146⟩,⟨(R u102 Z1988 102),Z5996,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2830,Z6947,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),Z4240,(R Z7545 u64 64),(R u65 Z434 65)⟩,⟨(R u26 Z1312 26),(R Z5226 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6296,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7065 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4566,Z7669,(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1501 93),Z5414,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,Z7244,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1065,(R Z4816 u87 87),Z1065,Z1065⟩,⟨(R u102 Z1774 102),Z5697,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u124 Z2662 124),(R Z6855 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z318,Z4028,Z7448,Z318⟩,⟨Z1167,(R Z4978 u87 87),Z1167,Z1167⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R Z2861 u64 64),Z6971,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4330,Z7584,(R u43 Z522 43)⟩,⟨(R u26 Z1330 26),Z5273,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2214 43),Z6344,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3096 124),(R Z7117 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z922,Z4652,(R Z7704 u64 64),Z922⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5466,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R Z2457 u16 16),(R (R Z6715 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3394,(R Z7289 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7311 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z991,Z4706,(R Z7753 u64 64),Z991⟩,⟨(R u93 Z1614 93),(R Z5522 u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2514 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3830,(R (R (R Z7387 u16 16) u64 64) u80 80),Z181⟩,⟨Z1110,Z4869,Z1110,Z1110⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z4088,Z7483,Z359⟩,⟨Z1219,Z5038,Z1219,Z1219⟩,⟨Z2068,Z6186,Z2068,Z2068⟩,⟨Z2882,(R Z7000 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z591 u16 16),(R Z4384 u87 87),Z7619,(R Z591 u16 16)⟩,⟨Z1411,Z5318,Z1411,Z1411⟩,⟨(R u107 Z2241 107),Z6476,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3183 62),(R (R Z7184 u16 16) u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z7332 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1008,Z4768,Z7783,Z1008⟩,⟨Z1655,(R Z5555 u87 87),Z1655,Z1655⟩,⟨(R u113 Z2549 113),Z6791,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7411,(R u65 Z226 65)⟩,⟨Z1132,Z4927,Z1132,Z1132⟩,⟨(R u109 Z1930 109),Z5865,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,Z6934,Z2796,Z2796⟩⟩,⟨⟨Z386,Z4208,Z7522,Z386⟩,⟨(R Z1252 u87 87),Z5207,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u102 Z2089 102),(R (R Z6260 u16 16) u80 80),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7033 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4493,Z7648,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R u107 Z2277 107),Z6538,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,Z7217,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R (R Z7348 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1031,Z4795,(R Z7850 u64 64),Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6828 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z3996 u87 87),Z7430,(R u102 (R u78 Z282 78) 102)⟩,⟨Z1153,Z4959,Z1153,Z1153⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z6026 u64 64),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R Z2837 u87 87),Z6955,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z459,Z4256,(R Z7563 u64 64),Z459⟩,⟨(R u26 Z1316 26),(R Z5234 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨(R u107 Z3044 107),Z7083,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4574,Z7678,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1510 93),(R Z5425 u87 87),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6616,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3351,Z7251,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R (R Z7365 u16 16) u80 80),Z158⟩,⟨(R Z1091 u87 87),(R Z4821 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1789 43),Z5754,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2668 124),(R Z6877 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z330,Z4033,Z7455,Z330⟩,⟨Z1203,Z4996,Z1203,Z1203⟩,⟨Z2038,Z6070,Z2038,Z2038⟩,⟨(R Z2866 u64 64),Z6975,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4342,Z7590,(R u107 Z547 107)⟩,⟨Z1365,Z5280,Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3101 124),Z7138,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4659,(R Z7722 u64 64),(R Z933 u90 90)⟩,⟨Z1578,Z5472,Z1578,Z1578⟩,⟨Z2478,Z6721,Z2478,Z2478⟩,⟨Z3432,(R (R Z7295 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7318 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z995,Z4734,(R Z7765 u64 64),Z995⟩,⟨Z1626,(R Z5527 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z3866,(R (R Z7392 u16 16) u80 80),Z186⟩,⟨Z1114,Z4875,Z1114,Z1114⟩,⟨Z1879,Z5803,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z4102,(R Z7488 u64 64),Z366⟩,⟨Z1239,Z5046,Z1239,Z1239⟩,⟨(R u102 Z2077 102),(R (R Z6234 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2886,Z7004,Z2886,Z2886⟩⟩,⟨⟨Z605,(R Z4402 u87 87),Z7628,Z605⟩,⟨(R u26 Z1415 26),Z5323,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2246 43),Z6486,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3232 u64 64),Z7190,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7336 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1017,Z4774,(R Z7793 u64 64),Z1017⟩,⟨Z1662,(R Z5571 u87 87),Z1662,Z1662⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3895,Z7415,(R u65 Z239 65)⟩,⟨Z1136,Z4933,Z1136,Z1136⟩,⟨(R u102 Z1972 102),(R (R Z5966 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2807,Z6938,Z2807,Z2807⟩⟩,⟨⟨Z395,Z4220,Z7527,Z395⟩,⟨(R u26 Z1258 26),Z5213,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2093,(R (R Z6278 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u124 Z2986 124),(R (R Z7054 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4498,Z7655,(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u124 Z1458 124),Z5378,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2301 45),Z6564,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3297 124),Z7227,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1036,Z4803,Z1036,Z1036⟩,⟨(R Z1754 u38 38),Z5676,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,Z6844,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),Z4004,Z7435,(R u102 Z289 102)⟩,⟨Z1159,Z4965,Z1159,Z1159⟩,⟨Z2009,(R (R Z6040 u16 16) u80 80),Z2009,Z2009⟩,⟨Z2841,Z6962,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z492 78),Z4294,Z7570,(R u78 Z492 78)⟩,⟨(R u26 Z1320 26),Z5252,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2196,Z6316,Z2196,Z2196⟩,⟨(R u124 Z3083 124),Z7092,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4594,(R Z7687 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5444,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6646,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,Z7263,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3763,(R (R (R Z7369 u16 16) u64 64) u80 80),Z164⟩,⟨Z1098,Z4840,Z1098,Z1098⟩,⟨(R u107 Z1827 107),Z5760,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2672 124),Z6892,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z341,Z4047,(R Z7460 u64 64),Z341⟩,⟨Z1207,Z5012,Z1207,Z1207⟩,⟨Z2046,Z6082,Z2046,Z2046⟩,⟨Z2870,Z6979,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z556 107),Z4348,Z7595,(R u107 Z556 107)⟩,⟨Z1387,Z5293,Z1387,Z1387⟩,⟨(R u107 Z2228 107),Z6416,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,Z7148,Z3105,Z3105⟩⟩,⟨⟨Z959,Z4673,(R Z7729 u64 64),Z959⟩,⟨Z1582,Z5477,Z1582,Z1582⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6730 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3439,(R (R Z7299 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R (R Z7322 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1000,Z4739,Z7773,Z1000⟩,⟨(R Z1646 u16 16),(R Z5544 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2523 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3875,Z7398,Z190⟩,⟨Z1122,Z4889,Z1122,Z1122⟩,⟨Z1886,Z5813,Z1886,Z1886⟩,⟨(R u102 Z2763 102),(R (R Z6926 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z376,Z4118,Z7503,Z376⟩,⟨Z1244,Z5193,Z1244,Z1244⟩,⟨Z2081,(R (R Z6244 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2891,Z7012,Z2891,Z2891⟩⟩,⟨⟨(R Z613 u80 80),(R Z4418 u87 87),Z7633,(R Z613 u80 80)⟩,⟨Z1421,(R Z5331 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z6496,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3237,Z7195,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7340 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1022,Z4779,(R Z7814 u64 64),Z1022⟩,⟨(R Z1672 u80 80),(R Z5577 u87 87),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3982,Z7421,(R (R Z269 u14 14) u38 38)⟩,⟨Z1142,Z4942,Z1142,Z1142⟩,⟨(R u102 Z1979 102),Z5976,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2818,Z6942,Z2818,Z2818⟩⟩,⟨⟨Z402,Z4232,Z7537,Z402⟩,⟨(R u26 Z1308 26),Z5218,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6288 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u43 Z3018 43),(R (R Z7059 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4554,(R Z7659 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),Z5404,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),Z6576,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3309 124),(R Z7237 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R Z7356 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1040,Z4808,Z1040,Z1040⟩,⟨(R u102 Z1769 102),Z5689,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2652 u60 60),Z6850,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z308,Z4015,(R Z7443 u64 64),Z308⟩,⟨Z1163,(R Z4972 u87 87),Z1163,Z1163⟩,⟨Z2021,Z6052,Z2021,Z2021⟩,⟨Z2847,Z6966,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z503 78),(R Z4316 u87 87),Z7574,(R u78 Z503 78)⟩,⟨(R u26 Z1324 26),Z5268,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2204 u110 110),Z6334,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z3091 124),Z7104,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u26 Z900 26),Z4604,Z7693,(R u26 Z900 26)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5449,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6694,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,(R Z7282 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,Z3793,(R (R Z7377 u16 16) u80 80),Z172⟩,⟨Z1102,Z4845,Z1102,Z1102⟩,⟨Z1841,Z5773,Z1841,Z1841⟩,⟨Z2681,Z6905,Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),Z4062,(R Z7467 u64 64),(R Z349 u87 87)⟩,⟨Z1211,Z5017,Z1211,Z1211⟩,⟨Z2054,(R Z6100 u64 64),Z2054,Z2054⟩,⟨Z2874,Z6988,Z2874,Z2874⟩⟩,⟨⟨Z565,Z4354,Z7601,Z565⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7175 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z982,Z4677,Z7738,Z982⟩,⟨Z1592,Z5490,Z1592,Z1592⟩,⟨(R u113 Z2506 113),Z6749,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,(R (R Z7303 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R (R Z7308 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z988 u87 87),Z4694,Z7746,(R Z988 u87 87)⟩,⟨Z1605,Z5499,Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,Z3826,(R (R Z7383 u16 16) u80 80),Z177⟩,⟨Z1107,Z4863,Z1107,Z1107⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z6915,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,Z4076,(R Z7478 u64 64),Z354⟩,⟨Z1216,Z5025,Z1216,Z1216⟩,⟨Z2059,(R (R Z6170 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2879,Z6996,Z2879,Z2879⟩⟩,⟨⟨(R Z588 u16 16),(R Z4374 u87 87),(R Z7611 u64 64),(R Z588 u16 16)⟩,⟨Z1408,(R Z5313 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2238 107),Z6470,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7181 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7328 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1005,Z4746,Z7779,Z1005⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5552 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6786,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,Z7406,(R u1 Z200 1)⟩,⟨Z1128,Z4900,Z1128,Z1128⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5853,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2782 u126 126),(R (R (R Z6931 u16 16) u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z382,(R Z4198 u87 87),Z7510,Z382⟩,⟨(R Z1249 u87 87),Z5202,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u102 Z2086 102),(R (R Z6253 u16 16) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2937 113),Z7027,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4488,Z7644,(R u45 Z631 45)⟩,⟨Z1444,Z5353,Z1444,Z1444⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6530 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3258,Z7211,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R (R Z7345 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1028,Z4789,(R Z7841 u64 64),Z1028⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5666,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3991,Z7426,(R u78 Z275 78)⟩,⟨Z1147,Z4954,Z1147,Z1147⟩,⟨(R (R u102 Z1990 102) u110 110),Z6012,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2834,Z6949,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),Z4250,Z7552,(R u65 Z440 65)⟩,⟨(R u26 Z1313 26),(R Z5229 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨(R u107 Z3037 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4568,Z7673,(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1503 93),(R Z5419 u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),Z6594,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7246,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R (R Z7362 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1068 u29 29),(R Z4817 u87 87),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u102 Z1775 102),Z5698,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u124 Z2663 124),(R Z6862 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z320,Z4030,Z7449,Z320⟩,⟨Z1173,Z4992,Z1173,Z1173⟩,⟨Z2032,Z6064,Z2032,Z2032⟩,⟨(R Z2862 u64 64),Z6972,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4331,Z7586,(R u43 Z531 43)⟩,⟨(R u26 Z1333 26),Z5276,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2221 43),(R Z6346 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3097 124),Z7125,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4654,Z7708,(R Z930 u90 90)⟩,⟨(R u78 Z1559 78),Z5467,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6717,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R Z7292 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7312 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z992,Z4708,Z7759,Z992⟩,⟨Z1617,(R Z5523 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3831,(R (R Z7388 u16 16) u80 80),Z182⟩,⟨Z1111,Z4870,Z1111,Z1111⟩,⟨Z1867,Z5798,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4096,Z7484,Z360⟩,⟨Z1220,Z5041,Z1220,Z1220⟩,⟨Z2069,Z6206,Z2069,Z2069⟩,⟨Z2883,Z7001,Z2883,Z2883⟩⟩,⟨⟨Z593,(R Z4388 u87 87),Z7620,Z593⟩,⟨Z1412,Z5320,Z1412,Z1412⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7186 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7333 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1009,Z4769,Z7784,Z1009⟩,⟨Z1656,(R Z5558 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2550 113),(R Z6792 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7412,(R u65 Z227 65)⟩,⟨Z1133,Z4928,Z1133,Z1133⟩,⟨(R u109 Z1931 109),Z5954,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z6935,Z2797,Z2797⟩⟩,⟨⟨Z389,Z4214,Z7523,Z389⟩,⟨Z1253,(R Z5208 u87 87),Z1253,Z1253⟩,⟨(R u102 Z2090 102),(R (R Z6270 u16 16) u80 80),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7035 u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4494,Z7650,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u124 Z1448 124),Z5373,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6540,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3263,Z7223,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R (R Z7349 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1032,Z4798,(R Z7851 u64 64),Z1032⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5673,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z6835,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4001,Z7432,(R u78 Z284 78)⟩,⟨Z1154,Z4960,Z1154,Z1154⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z6028 u64 64),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R Z2838 u87 87),Z6959,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z463,(R Z4260 u87 87),Z7567,Z463⟩,⟨(R u26 Z1317 26),Z5248,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2178,Z6310,Z2178,Z2178⟩,⟨(R u107 Z3045 107),Z7084,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4576,Z7680,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5426 u87 87),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6626 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3352,Z7253,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R (R Z7366 u16 16) u80 80),Z159⟩,⟨Z1095,(R Z4822 u87 87),Z1095,Z1095⟩,⟨(R u107 Z1815 107),Z5755,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2669 124),Z6879,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z331,Z4035,Z7457,Z331⟩,⟨Z1204,Z4997,Z1204,Z1204⟩,⟨Z2041,Z6072,Z2041,Z2041⟩,⟨Z2867,Z6976,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),Z4343,Z7591,(R u107 Z548 107)⟩,⟨Z1375,Z5281,Z1375,Z1375⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3102 124),Z7140,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4660,(R Z7726 u64 64),(R Z934 u90 90)⟩,⟨Z1579,Z5474,Z1579,Z1579⟩,⟨(R Z2482 u110 110),Z6722,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3433,(R (R Z7296 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z996,Z4735,(R Z7768 u64 64),Z996⟩,⟨Z1627,(R Z5528 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3868,(R (R Z7393 u16 16) u80 80),Z187⟩,⟨Z1115,Z4883,Z1115,Z1115⟩,⟨Z1882,Z5806,Z1882,Z1882⟩,⟨Z2731,(R (R Z6923 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z369,Z4104,Z7489,Z369⟩,⟨Z1240,Z5047,Z1240,Z1240⟩,⟨(R u102 Z2078 102),(R (R Z6236 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2888,Z7005,Z2888,Z2888⟩⟩,⟨⟨Z607,(R Z4404 u87 87),(R Z7629 u64 64),Z607⟩,⟨(R u26 Z1416 26),Z5326,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2247 43),(R Z6490 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3234 u64 64),Z7191,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7337 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1018,Z4775,(R Z7795 u64 64),Z1018⟩,⟨Z1664,(R Z5572 u87 87),Z1664,Z1664⟩,⟨(R u113 Z2554 113),(R Z6805 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3974,Z7417,(R Z244 u77 77)⟩,⟨Z1138,Z4936,Z1138,Z1138⟩,⟨(R u102 Z1973 102),(R (R Z5968 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2810,Z6939,Z2810,Z2810⟩⟩,⟨⟨Z398,Z4226,(R Z7530 u64 64),Z398⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2094,(R (R Z6280 u16 16) u80 80),Z2094,Z2094⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7055 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z724,Z4500,Z7656,Z724⟩,⟨(R u124 Z1459 124),Z5381,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2307 45),Z6570,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3300,Z7228,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R Z7353 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1037,Z4804,Z1037,Z1037⟩,⟨Z1755,Z5679,Z1755,Z1755⟩,⟨(R Z2649 u60 60),(R Z6847 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4010,Z7438,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1160,(R Z4967 u87 87),Z1160,Z1160⟩,⟨Z2017,Z6042,Z2017,Z2017⟩,⟨Z2843,Z6963,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z496 78),Z4310,Z7571,(R u78 Z496 78)⟩,⟨(R u26 Z1321 26),Z5253,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2201,Z6318,Z2201,Z2201⟩,⟨(R u124 Z3085 124),Z7097,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4598,Z7688,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5445,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6652 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,(R Z7264 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z165,Z3764,(R (R Z7373 u16 16) u80 80),Z165⟩,⟨Z1099,Z4842,Z1099,Z1099⟩,⟨(R u107 Z1828 107),Z5768,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R (R Z6901 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z344,Z4048,Z7464,Z344⟩,⟨Z1208,Z5014,Z1208,Z1208⟩,⟨Z2047,Z6084,Z2047,Z2047⟩,⟨Z2871,Z6980,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z557 107),Z4350,(R Z7596 u64 64),(R u107 Z557 107)⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R Z6448 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7149,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z960,Z4674,(R Z7732 u64 64),Z960⟩,⟨Z1589,Z5480,Z1589,Z1589⟩,⟨(R Z2486 u80 80),(R (R Z6732 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3460,(R (R Z7300 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R (R Z7323 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1001,Z4741,Z7774,Z1001⟩,⟨(R Z1647 u64 64),(R Z5545 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2524 49),Z6779,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3876,Z7399,Z191⟩,⟨Z1124,Z4890,Z1124,Z1124⟩,⟨Z1887,Z5842,Z1887,Z1887⟩,⟨(R u102 Z2770 102),(R (R Z6927 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z377 u16 16),Z4120,Z7506,(R Z377 u16 16)⟩,⟨Z1245,(R Z5194 u87 87),Z1245,Z1245⟩,⟨Z2082,(R (R Z6246 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2892,(R Z7015 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z614 u80 80),(R Z4420 u87 87),Z7639,(R Z614 u80 80)⟩,⟨(R u26 Z1424 26),(R Z5334 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2270 107),Z6506,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3239,Z7196,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7341 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1024,Z4780,Z7828,Z1024⟩,⟨(R Z1674 u80 80),(R Z5580 u87 87),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2558 113),Z6814,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3983,(R Z7422 u64 64),(R Z270 u38 38)⟩,⟨Z1143,Z4943,Z1143,Z1143⟩,⟨(R u102 Z1981 102),Z5982,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2819,Z6944,Z2819,Z2819⟩⟩,⟨⟨(R Z403 u80 80),Z4234,(R Z7538 u64 64),(R Z403 u80 80)⟩,⟨(R u26 Z1309 26),Z5221,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7060 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4556,Z7663,(R Z749 u16 16)⟩,⟨(R u93 Z1496 93),Z5407,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3314 u126 126),Z7238,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R (R Z7357 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1041,Z4809,Z1041,Z1041⟩,⟨(R u102 Z1770 102),Z5692,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2653 u60 60),Z6851,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z309,Z4023,Z7444,Z309⟩,⟨Z1164,(R Z4973 u87 87),Z1164,Z1164⟩,⟨Z2022,Z6054,Z2022,Z2022⟩,⟨Z2852,Z6967,Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),Z4322,Z7576,(R Z509 u90 90)⟩,⟨(R u26 Z1325 26),Z5270,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2206 u110 110),Z6336,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z3093 124),Z7109,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u26 Z901 26),Z4605,Z7695,(R u26 Z901 26)⟩,⟨(R u62 Z1534 62),Z5450,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,(R Z7286 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,Z3794,(R (R Z7379 u16 16) u80 80),Z173⟩,⟨Z1103,Z4848,Z1103,Z1103⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u49 Z2682 49),Z6906,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4064,(R Z7473 u64 64),(R Z350 u87 87)⟩,⟨Z1212,Z5020,Z1212,Z1212⟩,⟨Z2055,(R (R Z6108 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2875,Z6990,Z2875,Z2875⟩⟩,⟨⟨Z573,Z4355,Z7602,Z573⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z6458,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7176 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z983 u87 87),Z4679,Z7739,(R Z983 u87 87)⟩,⟨(R u93 Z1599 93),Z5493,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2507 113),Z6752,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R (R Z7304 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7309 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z989,Z4695,(R Z7747 u64 64),Z989⟩,⟨(R u93 Z1610 93),Z5502,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2512 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3827,(R (R Z7384 u16 16) u80 80),Z178⟩,⟨Z1108,Z4864,Z1108,Z1108⟩,⟨Z1862,Z5785,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z6916 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z4082,Z7479,Z356⟩,⟨Z1217,Z5028,Z1217,Z1217⟩,⟨Z2066,(R (R Z6172 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2880,Z6997,Z2880,Z2880⟩⟩,⟨⟨Z589,(R Z4376 u87 87),Z7614,Z589⟩,⟨Z1409,Z5315,Z1409,Z1409⟩,⟨(R u107 Z2239 107),Z6472,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7182 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R (R Z7330 u16 16) u80 80),Z35⟩,⟨Z1006,Z4747,(R Z7781 u64 64),Z1006⟩,⟨Z1652,(R Z5553 u87 87),Z1652,Z1652⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,Z7407,(R u1 Z206 1)⟩,⟨Z1129,Z4922,Z1129,Z1129⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5856,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2787,Z6932,Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4200 u87 87),(R Z7511 u64 64),Z383⟩,⟨(R Z1250 u87 87),Z5203,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u102 Z2087 102),(R (R Z6256 u16 16) u80 80),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2942,(R Z7030 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z633 45),Z4490,Z7646,(R u45 Z633 45)⟩,⟨Z1445,Z5357,Z1445,Z1445⟩,⟨(R u107 Z2275 107),(R Z6532 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3260,Z7215,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R (R Z7346 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1029,Z4793,(R Z7845 u64 64),Z1029⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5667,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),Z6825,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3992,Z7428,(R u102 Z277 102)⟩,⟨Z1149,Z4956,Z1149,Z1149⟩,⟨(R (R u102 Z1991 102) u110 110),Z6014,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R Z2835 u87 87),Z6950,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R Z7556 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1314 26),(R Z5230 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7068,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z776 u77 77),Z4570,Z7674,(R Z776 u77 77)⟩,⟨(R u93 Z1505 93),(R Z5421 u87 87),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6598 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3337,(R Z7247 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R Z7363 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4819 u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1781,Z5701,Z1781,Z1781⟩,⟨Z2664,Z6869,Z2664,Z2664⟩⟩,⟨⟨Z323,Z4031,Z7451,Z323⟩,⟨Z1201,Z4993,Z1201,Z1201⟩,⟨Z2034,Z6066,Z2034,Z2034⟩,⟨(R Z2864 u64 64),Z6973,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4332,Z7588,(R u107 Z542 107)⟩,⟨Z1360,Z5278,Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z6348 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3099 124),Z7128,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4656,Z7714,(R Z931 u90 90)⟩,⟨Z1572,Z5468,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),Z6718,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,(R (R Z7293 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R (R Z7314 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z993,Z4718,(R Z7762 u64 64),Z993⟩,⟨(R Z1623 u87 87),(R Z5525 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2516 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z3854,(R (R Z7389 u16 16) u80 80),Z184⟩,⟨Z1112,Z4871,Z1112,Z1112⟩,⟨Z1870,Z5801,Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z4098,(R Z7485 u64 64),Z363⟩,⟨Z1221,Z5042,Z1221,Z1221⟩,⟨(R Z2072 u38 38),Z6218,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2884,Z7002,Z2884,Z2884⟩⟩,⟨⟨Z594,(R Z4396 u87 87),(R Z7626 u64 64),Z594⟩,⟨Z1413,Z5321,Z1413,Z1413⟩,⟨(R u43 Z2243 43),Z6480,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z7334 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1010,(R Z4770 u87 87),(R Z7790 u64 64),Z1010⟩,⟨Z1658,(R Z5567 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2551 113),Z6794,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7413,(R u65 Z232 65)⟩,⟨Z1134,Z4930,Z1134,Z1134⟩,⟨(R u109 Z1936 109),Z5956,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2803,Z6936,Z2803,Z2803⟩⟩,⟨⟨Z391,Z4216,Z7525,Z391⟩,⟨Z1254,Z5210,Z1254,Z1254⟩,⟨(R u102 Z2091 102),(R (R Z6272 u16 16) u80 80),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7039,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4495,(R Z7651 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u124 Z1449 124),Z5376,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),Z6545,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3295 124),Z7225,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7350 u16 16) u80 80),Z88⟩,⟨Z1033,(R Z4799 u87 87),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5674,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6837,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4002,(R Z7433 u64 64),(R u78 Z287 78)⟩,⟨Z1155,Z4961,Z1155,Z1155⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,⟨(R Z2839 u87 87),Z6960,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4274,Z7568,(R u26 Z475 26)⟩,⟨(R u26 Z1318 26),Z5249,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2180,Z6312,Z2180,Z2180⟩,⟨(R u124 Z3079 124),Z7086,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,Z7683,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5427 u87 87),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6628 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,Z7255,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R (R Z7367 u16 16) u80 80),Z160⟩,⟨Z1096,(R Z4825 u87 87),Z1096,Z1096⟩,⟨(R u107 Z1818 107),Z5756,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,(R Z6880 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z333,Z4036,Z7458,Z333⟩,⟨Z1205,Z4998,Z1205,Z1205⟩,⟨Z2043,Z6074,Z2043,Z2043⟩,⟨Z2868,Z6977,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z551 107),Z4344,Z7592,(R u107 Z551 107)⟩,⟨Z1383,Z5284,Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R Z6398 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3103 124),Z7142,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z936,Z4670,Z7727,Z936⟩,⟨Z1580,Z5475,Z1580,Z1580⟩,⟨(R (R Z2483 u80 80) u110 110),Z6726,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3434,(R (R Z7297 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R (R Z7320 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z998,Z4736,Z7769,Z998⟩,⟨Z1630,(R Z5531 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3873,(R (R (R Z7394 u16 16) u64 64) u80 80),Z188⟩,⟨Z1117,Z4884,Z1117,Z1117⟩,⟨Z1884,Z5807,Z1884,Z1884⟩,⟨Z2734,(R (R Z6924 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z372,Z4106,Z7491,Z372⟩,⟨Z1241,Z5050,Z1241,Z1241⟩,⟨(R u102 Z2079 102),(R (R Z6238 u16 16) u80 80),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2889,Z7006,Z2889,Z2889⟩⟩,⟨⟨Z611,(R Z4406 u87 87),(R Z7631 u64 64),Z611⟩,⟨Z1418,(R Z5328 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z6492 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3235 u64 64),Z7192,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R Z7338 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1020,Z4777,(R Z7796 u64 64),Z1020⟩,⟨Z1666,(R Z5573 u87 87),Z1666,Z1666⟩,⟨(R u113 Z2555 113),Z6806,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3975,Z7418,Z247⟩,⟨Z1139,Z4937,Z1139,Z1139⟩,⟨(R u102 Z1975 102),Z5970,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2815,Z6940,Z2815,Z2815⟩⟩,⟨⟨(R Z400 u80 80),Z4228,Z7531,(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2100,(R (R Z6282 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2999,(R (R Z7056 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4510,Z7657,(R Z746 u16 16)⟩,⟨(R Z1460 u90 90),Z5384,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2309 45),Z6572,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3307 124),Z7234,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R Z7354 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1038,Z4806,Z1038,Z1038⟩,⟨(R Z1756 u38 38),Z5687,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2650 u60 60),Z6848,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4011,Z7440,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1161,(R Z4969 u87 87),Z1161,Z1161⟩,⟨Z2018,Z6046,Z2018,Z2018⟩,⟨Z2844,Z6964,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z498 78),Z4312,Z7572,(R u78 Z498 78)⟩,⟨(R u26 Z1322 26),Z5254,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2202 u110 110),Z6320,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3089 124),Z7098,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z883,Z4600,Z7689,Z883⟩,⟨Z1519,Z5447,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6674,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3375,(R Z7271 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z166,Z3767,(R (R Z7375 u16 16) u80 80),Z166⟩,⟨Z1100,Z4843,Z1100,Z1100⟩,⟨Z1833,Z5769,Z1833,Z1833⟩,⟨(R u124 Z2674 124),Z6902,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4054,Z7465,(R Z347 u87 87)⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z2048,Z6086,Z2048,Z2048⟩,⟨Z2872,(R Z6981 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4352,Z7598,(R u107 Z558 107)⟩,⟨Z1389,Z5297,Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z6450,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3143 109),(R (R Z7173 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z970,Z4675,Z7733,Z970⟩,⟨Z1590,Z5488,Z1590,Z1590⟩,⟨(R u49 Z2490 49),Z6739,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R (R Z7301 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7325 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1002,Z4742,(R Z7775 u64 64),Z1002⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5546 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6780,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3877,Z7401,Z192⟩,⟨Z1125,Z4893,Z1125,Z1125⟩,⟨Z1888,Z5843,Z1888,Z1888⟩,⟨(R u102 Z2772 102),(R (R Z6928 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z378 u16 16),Z4192,Z7507,(R Z378 u16 16)⟩,⟨Z1246,Z5196,Z1246,Z1246⟩,⟨Z2083,(R (R Z6248 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7018,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z615,Z4474,Z7641,Z615⟩,⟨(R u26 Z1425 26),(R Z5335 u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6518,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3244,Z7198,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z1025,Z4783,(R Z7829 u64 64),Z1025⟩,⟨(R Z1675 u80 80),(R Z5583 u87 87),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3984,Z7423,(R (R Z271 u14 14) u38 38)⟩,⟨Z1144,Z4947,Z1144,Z1144⟩,⟨(R u102 Z1982 102),Z5984,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2821,(R Z6945 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z405 u80 80),Z4236,Z7543,(R Z405 u80 80)⟩,⟨(R u26 Z1310 26),(R Z5223 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7062 u16 16) u80 80),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z767,Z4562,Z7664,Z767⟩,⟨(R u93 Z1497 93),Z5408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R (R Z7358 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1045,Z4812,Z1045,Z1045⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨(R Z2654 u60 60),Z6852,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z310,Z4024,Z7445,Z310⟩,⟨Z1165,(R Z4974 u87 87),Z1165,Z1165⟩,⟨Z2025,Z6056,Z2025,Z2025⟩,⟨Z2853,Z6969,Z2853,Z2853⟩⟩,⟨⟨Z512,Z4324,(R Z7577 u64 64),Z512⟩,⟨(R u26 Z1326 26),Z5271,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2212 43),Z6338,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3094 124),Z7110,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z906,Z4607,(R Z7696 u64 64),Z906⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5453,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨Z2435,(R Z6710 u64 64),Z2435,Z2435⟩,⟨Z3392,Z7287,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,Z3799,(R (R Z7380 u16 16) u80 80),Z174⟩,⟨Z1104,Z4859,Z1104,Z1104⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨(R u49 Z2688 49),Z6907,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4066 u87 87),Z7474,(R Z351 u87 87)⟩,⟨Z1213,Z5022,Z1213,Z1213⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨Z2876,Z6992,Z2876,Z2876⟩⟩,⟨⟨Z579,Z4356,(R Z7604 u64 64),Z579⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨(R u107 Z2235 107),Z6460,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4690,(R Z7740 u64 64),(R Z984 u87 87)⟩,⟨(R u93 Z1601 93),Z5494,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),Z6762,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R (R Z7305 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z7310 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z990,Z4696,Z7750,Z990⟩,⟨(R u93 Z1611 93),Z5505,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2513 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z179,Z3829,(R (R Z7386 u16 16) u80 80),Z179⟩,⟨Z1109,Z4867,Z1109,Z1109⟩,⟨Z1863,Z5796,Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z4084,(R Z7482 u64 64),Z357⟩,⟨Z1218,Z5037,Z1218,Z1218⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨Z2881,Z6999,Z2881,Z2881⟩⟩,⟨⟨(R Z590 u16 16),(R Z4382 u87 87),(R Z7617 u64 64),(R Z590 u16 16)⟩,⟨Z1410,Z5317,Z1410,Z1410⟩,⟨(R u107 Z2240 107),Z6474,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7183 u16 16) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z1007,Z4750,Z7782,Z1007⟩,⟨Z1653,(R Z5554 u87 87),Z1653,Z1653⟩,⟨(R u49 Z2532 49),Z6789,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7410 u64 64),(R u65 Z221 65)⟩,⟨Z1131,Z4925,Z1131,Z1131⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5859,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2795,Z6933,Z2795,Z2795⟩⟩,⟨⟨Z385,Z4206,Z7518,Z385⟩,⟨(R Z1251 u87 87),Z5204,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u102 Z2088 102),(R (R Z6258 u16 16) u80 80),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z714 78),Z4492,Z7647,(R u78 Z714 78)⟩,⟨(R u124 Z1446 124),Z5359,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6534,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3261,Z7216,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R (R Z7347 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1030,Z4794,Z7849,Z1030⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5668,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2612 113),Z6827,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z3995 u87 87),Z7429,(R u78 Z281 78)⟩,⟨Z1150,Z4957,Z1150,Z1150⟩,⟨(R (R u102 Z1993 102) u110 110),Z6022,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R Z2836 u87 87),Z6954,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z455 u77 77),Z4254,Z7562,(R Z455 u77 77)⟩,⟨(R u26 Z1315 26),(R Z5231 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,Z6306,Z2176,Z2176⟩,⟨(R u107 Z3042 107),Z7079,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4572,(R Z7677 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1507 93),(R Z5424 u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,Z7248,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7364 u16 16) u80 80),Z141⟩,⟨(R u93 Z1077 93),(R Z4820 u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1784,Z5704,Z1784,Z1784⟩,⟨(R u124 Z2665 124),(R Z6873 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z328,Z4032,(R Z7452 u64 64),Z328⟩,⟨Z1202,Z4995,Z1202,Z1202⟩,⟨Z2035,Z6068,Z2035,Z2035⟩,⟨(R Z2865 u64 64),Z6974,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4341,Z7589,(R u107 Z545 107)⟩,⟨Z1362,Z5279,Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z6356,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3100 124),Z7134,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z932,Z4657,(R Z7717 u64 64),Z932⟩,⟨Z1577,Z5469,Z1577,Z1577⟩,⟨(R (R Z2460 u16 16) u64 64),Z6719,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,(R (R Z7294 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R (R Z7316 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z994,Z4720,Z7764,Z994⟩,⟨Z1625,(R Z5526 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3861,(R (R Z7390 u16 16) u80 80),Z185⟩,⟨Z1113,Z4872,Z1113,Z1113⟩,⟨Z1878,Z5802,Z1878,Z1878⟩,⟨(R u113 Z2725 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z365,Z4100,(R Z7487 u64 64),Z365⟩,⟨Z1238,Z5043,Z1238,Z1238⟩,⟨(R u102 Z2076 102),(R Z6232 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2885,Z7003,Z2885,Z2885⟩⟩,⟨⟨Z599,(R Z4400 u87 87),Z7627,Z599⟩,⟨(R u26 Z1414 26),Z5322,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2244 43),Z6482,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3229,Z7189,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7335 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1016,Z4772,Z7791,Z1016⟩,⟨Z1660,(R Z5568 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2552 113),Z6797,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7414,(R u65 Z233 65)⟩,⟨Z1135,Z4931,Z1135,Z1135⟩,⟨(R u102 Z1970 102),Z5962,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2806,Z6937,Z2806,Z2806⟩⟩,⟨⟨Z392,Z4218,Z7526,Z392⟩,⟨(R u26 Z1257 26),Z5212,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2092,(R (R Z6274 u16 16) u80 80),Z2092,Z2092⟩,⟨(R u124 Z2975 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4496,Z7654,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u124 Z1457 124),Z5377,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2300 45),Z6562,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3296 124),(R Z7226 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R Z7351 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1034,Z4801,Z1034,Z1034⟩,⟨Z1731,Z5675,Z1731,Z1731⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4003,Z7434,(R u102 (R u78 Z288 78) 102)⟩,⟨Z1158,Z4962,Z1158,Z1158⟩,⟨Z2006,(R (R Z6038 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2840,Z6961,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z486 78),Z4288,Z7569,(R u78 Z486 78)⟩,⟨(R u26 Z1319 26),Z5251,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2195,Z6314,Z2195,Z2195⟩,⟨(R u124 Z3082 124),Z7087,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R Z7684 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5430 u87 87),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6638,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R Z7256 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R (R Z7368 u16 16) u80 80),Z161⟩,⟨Z1097,Z4839,Z1097,Z1097⟩,⟨(R u107 Z1819 107),Z5757,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2671 124),(R (R Z6885 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z335,Z4046,Z7459,Z335⟩,⟨Z1206,Z5001,Z1206,Z1206⟩,⟨Z2044,Z6076,Z2044,Z2044⟩,⟨Z2869,Z6978,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z554 107),Z4346,Z7593,(R u107 Z554 107)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3104 124),Z7143,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z941,Z4672,Z7728,Z941⟩,⟨Z1581,Z5476,Z1581,Z1581⟩,⟨(R (R Z2484 u80 80) u110 110),Z6727,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3436,(R (R Z7298 u16 16) u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7321 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z999,(R Z4737 u87 87),Z7771,Z999⟩,⟨Z1636,(R Z5542 u87 87),Z1636,Z1636⟩,⟨Z2522,(R (R Z6777 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3874,(R (R (R Z7397 u16 16) u64 64) u80 80),Z189⟩,⟨Z1121,Z4888,Z1121,Z1121⟩,⟨Z1885,Z5810,Z1885,Z1885⟩,⟨(R u62 Z2749 62),(R (R Z6925 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4108,Z7502,(R Z375 u16 16)⟩,⟨Z1243,Z5053,Z1243,Z1243⟩,⟨Z2080,(R (R Z6242 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2890,(R Z7008 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z612 u80 80),(R Z4408 u87 87),(R Z7632 u64 64),(R Z612 u80 80)⟩,⟨Z1419,(R Z5330 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6494,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3236 u64 64),Z7193,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7339 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1021,Z4778,(R Z7811 u64 64),Z1021⟩,⟨Z1669,(R Z5576 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2556 113),Z6808,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3976,Z7419,(R Z268 u14 14)⟩,⟨Z1140,Z4940,Z1140,Z1140⟩,⟨(R u102 Z1976 102),Z5972,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2816,Z6941,Z2816,Z2816⟩⟩,⟨⟨(R Z401 u80 80),Z4230,Z7532,(R Z401 u80 80)⟩,⟨(R Z1304 u90 90),Z5217,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6286 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3016 43),(R (R Z7058 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4512,Z7658,(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5403,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6574,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3308 124),Z7236,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7355 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1039,Z4807,Z1039,Z1039⟩,⟨(R u102 Z1768 102),Z5688,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2651,Z6849,Z2651,Z2651⟩⟩,⟨⟨Z300,Z4012,Z7442,Z300⟩,⟨Z1162,(R Z4970 u87 87),Z1162,Z1162⟩,⟨Z2020,Z6048,Z2020,Z2020⟩,⟨Z2846,Z6965,Z2846,Z2846⟩⟩,⟨⟨Z500,(R Z4314 u87 87),Z7573,Z500⟩,⟨(R u26 Z1323 26),Z5257,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2203 u110 110),Z6332,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3090 124),Z7099,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u26 Z894 26),Z4602,Z7691,(R u26 Z894 26)⟩,⟨(R u26 Z1530 26),Z5448,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3378,(R Z7277 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z167,Z3773,(R (R (R Z7376 u16 16) u64 64) u80 80),Z167⟩,⟨Z1101,Z4844,Z1101,Z1101⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨Z2677,Z6904,Z2677,Z2677⟩⟩,⟨⟨Z348,Z4056,Z7466,Z348⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨Z2049,Z6094,Z2049,Z2049⟩,⟨Z2873,Z6982,Z2873,Z2873⟩⟩,⟨⟨Z559,Z4353,Z7599,Z559⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z6454,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3145 109),(R (R Z7174 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z971,Z4676,Z7737,Z971⟩,⟨Z1591,Z5489,Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R Z6748 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,(R (R Z7302 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R (R Z7326 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1003,Z4744,Z7776,Z1003⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5547 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6781,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3878,Z7403,Z193⟩,⟨Z1126,Z4894,Z1126,Z1126⟩,⟨Z1889,Z5846,Z1889,Z1889⟩,⟨(R u102 Z2776 102),(R (R Z6929 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z379 u16 16),Z4194,Z7508,(R Z379 u16 16)⟩,⟨Z1247,Z5198,Z1247,Z1247⟩,⟨Z2084,(R (R Z6250 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R Z7021 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4476,(R Z7642 u64 64),(R Z616 u80 80)⟩,⟨(R u26 Z1427 26),(R Z5336 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2272 107),Z6526,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3246,Z7200,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7343 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1026,Z4784,Z7835,Z1026⟩,⟨(R Z1676 u80 80),Z5663,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2579 49),Z6819,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3989,Z7424,(R (R Z272 u14 14) u38 38)⟩,⟨Z1145,Z4951,Z1145,Z1145⟩,⟨(R u102 Z1985 102),Z5994,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2827,Z6946,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),Z4238,Z7544,(R u1 Z414 1)⟩,⟨(R u26 Z1311 26),(R Z5225 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6294,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7064 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4564,(R Z7666 u64 64),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1499 93),Z5411,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6586,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7360 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1046,(R Z4814 u87 87),Z1046,Z1046⟩,⟨Z1772,Z5694,Z1772,Z1772⟩,⟨(R u124 Z2659 124),Z6853,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z315,Z4026,Z7447,Z315⟩,⟨Z1166,(R Z4975 u87 87),Z1166,Z1166⟩,⟨Z2028,Z6058,Z2028,Z2028⟩,⟨Z2856,(R Z6970 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z519 43),Z4329,Z7578,(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),Z5272,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2213 43),Z6342,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3095 124),Z7115,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z921,Z4620,Z7703,Z921⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5464,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R Z2456 u64 64),(R Z6712 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3393,Z7288,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z175,Z3800,(R (R Z7381 u16 16) u80 80),Z175⟩,⟨Z1105,Z4861,Z1105,Z1105⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z6910,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4068 u87 87),Z7475,(R Z352 u87 87)⟩,⟨Z1214,Z5023,Z1214,Z1214⟩,⟨Z2057,Z6122,Z2057,Z2057⟩,⟨Z2877,Z6993,Z2877,Z2877⟩⟩,⟨⟨(R Z586 u16 16),Z4366,Z7608,(R Z586 u16 16)⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨(R u107 Z2236 107),Z6462,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3176 62),(R (R Z7178 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z985 u87 87),Z4692,Z7743,(R Z985 u87 87)⟩,⟨(R u93 Z1602 93),Z5495,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R Z6763 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37864 ok37864)
