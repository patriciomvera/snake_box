import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s22201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265520652346) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1044951123436044330) (lf 128106595131529) (lf 128106595131529)) (lf 130857723297968)) (node (node (lf 109961364447366) (lf 109955995140112) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122169870) (lf 1144016568389730362) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 974871) (lf 7231862342004387381256) (lf 974871) (lf 974871)) (lf 8120967233)) (node (node (lf 46732801155093) (lf 783720896249823260) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 1004407179635572744) (lf 12148056213) (lf 12148056213)) (node (lf 14832804045) (lf 720657313769357326) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 8191210140627843072142) (lf 837756396404949022) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356146207) (lf 950367283447365652) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040911015) (lf 8560054953404329705510) (lf 16040911015) (lf 16040911015)) (lf 3277173))) (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 3020251149) (lf 1144009971319963694) (lf 3020251149) (lf 3020251149)) (node (lf 15906480325) (lf 1099000916437008432) (lf 15906480325) (lf 15906480325)) (lf 136905641205941)) (node (node (lf 42333143965709) (lf 17046683664) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746027) (lf 1144027563506122816) (lf 131404458746027) (lf 131404458746027)) (node (lf 9076798002143725928598) (lf 7231916385199915925512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293453)) (node (node (lf 1237015) (lf 837769590141796380) (lf 1237015) (lf 1237015)) (node (lf 16577388711) (lf 950352989259120652) (lf 16577388711) (lf 16577388711)) (node (lf 942183) (lf 801728704534691860) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 105015911243935) (lf 122608701145156) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449960523) (lf 8560172052492199690288) (lf 7449960523) (lf 7449960523)) (lf 109964249595920))) (node (node (node (lf 13221568645) (lf 83567178874896) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9371846808334429126708) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 1062972120760156228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783975)) (node (node (lf 25840603766799) (lf 7600842268271616311320) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416572945) (lf 123158993305676) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711950553) (lf 7231790286609372577804) (lf 16711950553) (lf 16711950553)) (lf 3522841)) (node (node (lf 1261056275853262868) (lf 954873077803057180) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 122606285078542) (lf 105015911276715) (lf 105015911276715)) (node (lf 1597603) (lf 1044925284241702948) (lf 1597603) (lf 1597603)) (lf 3440975)) (node (node (lf 30239724216359) (lf 1008908577555300392) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1004407181514620964) (lf 1614019) (lf 1614019)) (lf 15906726093) (lf 100066497314844))) (node (node (node (lf 13355835527) (lf 136347495235600) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 1144014369366474806) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 8559919828922833928200) (lf 1728659) (lf 1728659)) (lf 16846315707)) (node (node (lf 26939175854089) (lf 774706000279355420) (lf 26939175854089) (lf 26939175854089)) (node (lf 6863008549520194945170) (lf 139653010145376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728715) (lf 6272640659568023879692) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 12550627467) (lf 6862963501421172195358) (lf 12550627467) (lf 12550627467)) (node (lf 4362510381) (lf 1071972719321268238) (lf 4362510381) (lf 4362510381)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3375457)) (node (node (lf 26940786663433) (lf 7600842279266732589100) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 950367284655325222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718383) (lf 878301994572759086)))) (node (node (node (node (lf 1106053) (lf 12483584058) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 98967723868206) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302231115) (lf 1071979318270083114) (lf 5302231115) (lf 5302231115)) (lf 16846315699)) (node (node (lf 2885787659) (lf 139646432968720) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510351) (lf 113262180548666) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777863) (lf 6272640657369000624136) (lf 1777863) (lf 1777863)) (lf 3293443)) (node (node (lf 83418980840616371454885892) (lf 954857684640038940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 1062965519663857672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778271) (lf 801728704132038670) (lf 778271) (lf 778271)) (lf 3309875)) (node (node (lf 123156108132504) (lf 954849988058808350) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576148511) (lf 1071972719723921428) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1144030866671910996) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1062965522482430002) (lf 130305886822541) (lf 130305886822541)) (lf 1117027414004498612)) (node (node (lf 81000834017446539126980612) (lf 10200776728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 1144037459110920256) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901717) (lf 7010564463514253410312) (lf 8120901717) (lf 8120901717)) (lf 3440913)) (node (node (lf 10268893331) (lf 102258876825628) (lf 10268893331) (lf 10268893331)) (node (lf 16711606453) (lf 950357387305697292) (lf 16711606453) (lf 16711606453)) (node (lf 1925349) (lf 6567779561946705330196) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 837765192095219752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833775) (lf 130856044986478) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906726091) (lf 9003056047545201262654) (lf 15906726091) (lf 15906726091)) (lf 1597456))) (node (node (node (lf 11074183301) (lf 95660598853648) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 123157382692916) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843407) (lf 1062977070374420584) (lf 1843407) (lf 1843407)) (lf 2039929)) (node (node (lf 81604190059559036492267526) (lf 102264782405656) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215908654132681342992) (lf 9371900865823608832078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 761931) (lf 765699906978791436) (lf 761931) (lf 761931)) (lf 3359007)) (node (node (lf 88520954912905) (lf 13690830876) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 1004393985898496014) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 882798996190953514) (lf 7852597349) (lf 7852597349)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 524328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1062965521542905892) (lf 46734412161093) (lf 46734412161093)) (lf 15906480301) (lf 112163272884252))) (node (node (node (lf 1122313) (lf 927836086473162768) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 116560447045686) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 8781316786604770230280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833455)) (node (node (lf 1225005488064806920) (lf 927828389891653660) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1482805) (lf 950337595827666952) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 7231889365801174908940) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 10478164980977407000588) (lf 6715398556030482104350) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658630516849915559964) (lf 116009215361044) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16443547845) (lf 8560054952304818077732) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 57727649128485) (lf 7527109346167288709164) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 1062972118746890278) (lf 15503794375) (lf 15503794375)) (lf 140203773255855) (lf 13087653934)))) (node (node (node (node (lf 1597573) (lf 1335360) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9371765740242601426990) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1004407182319927344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528305913909)) (node (node (lf 11476770955) (lf 1117004865827602448) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 136351925076026) (lf 131403519221927) (lf 131403519221927)) (node (lf 2023635) (lf 8707610875103090622472) (lf 2023635) (lf 2023635)) (lf 3547567)) (node (node (lf 117110136316053) (lf 95661806960668) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578662) (lf 1098994316682887176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826975) (lf 6494001589552452780046) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 303139) (lf 1144001175226941470) (lf 303139) (lf 303139)) (node (lf 69823216705567) (lf 122606687879206) (lf 69823216705567) (lf 69823216705567)) (node (lf 16712016103) (lf 8781695105466144456742) (lf 16712016103) (lf 16712016103)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 136351119769646) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322848423038629232654) (lf 1044951124778221630) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8121147447)) (node (node (lf 112159649513604) (lf 86871619387416) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781442908838841073806) (lf 112163608428616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510288921) (lf 8707908112678497615880) (lf 6510288921) (lf 6510288921)) (lf 3227925)) (node (node (lf 10671546515) (lf 1144016568389681180) (lf 10671546515) (lf 10671546515)) (node (lf 16644489396) (lf 1004410478438940684) (lf 16644489396) (lf 16644489396)) (node (lf 1925351) (lf 8707628896098669903892) (lf 1925351) (lf 1925351)) (lf 3457353)) (node (node (lf 125905692565637) (lf 11677319208) (lf 125905692565637) (lf 125905692565637)) (node (lf 1144019321196298398) (lf 950350791846445092) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16040943787) (lf 878304192119652376))) (node (node (node (lf 1006706695) (lf 229392) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693907620) (lf 7822257256844736544822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1843401) (lf 1071986467847127148) (lf 1843401) (lf 1843401)) (lf 16712114409)) (node (node (lf 783713206178758790) (lf 8265042148516679974936) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 139651802185806) (lf 1466419) (lf 1466419)) (node (lf 1007643) (lf 882793497290637324) (lf 1007643) (lf 1007643)) (lf 3490079)) (node (node (lf 7969714099905612644488) (lf 16643981340) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 950357387439915022) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 1044931881311469616) (lf 7315693637) (lf 7315693637)) (lf 3539285)) (node (node (lf 819750800901554310) (lf 954875276826345512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 1098994318561935396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438291535) (lf 1335324))) (node (node (node (lf 40134926082057) (lf 837765192095219728) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743847) (lf 136351656640566) (lf 34637770743847) (lf 34637770743847)) (node (lf 8117540287063797563540) (lf 792721504474628104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555360443678942)) (node (node (lf 10403094675) (lf 102258474024988) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 950349690455752712) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 7231916387398939181068) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 10551960982613777399822) (lf 9371729702649489375262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1004393986301149204) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455)) (lf 3342697)) (node (node (lf 90067113590792198824411146) (lf 7822320301741961707564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 1099000915765919782) (lf 57729259970569) (lf 57729259970569)) (lf 16040960177) (lf 878304194132918326)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 927837185984954414) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249052438445024641036) (lf 1062965522348212272) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 136905641320661)) (node (node (lf 13624500363) (lf 14227767312) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 1117004865827602496) (lf 105015105904807) (lf 105015105904807)) (node (lf 1826967) (lf 8560054936911655288840) (lf 1826967) (lf 1826967)) (lf 3178765)) (node (node (lf 954862087250813074) (lf 837768490630152220) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292339) (lf 116009215295500) (lf 12819292339) (lf 12819292339)) (node (lf 1013431976714764448) (lf 7231916388498450808846) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277117)) (node (node (lf 1351843) (lf 116558836432926) (lf 1351843) (lf 1351843)) (node (lf 69823216607263) (lf 116010423418930) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016073) (lf 8707718980185845383210) (lf 16712016073) (lf 16712016073)) (lf 107212584452112))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 102266661453876) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 1071979319612260414) (lf 13893165199) (lf 13893165199)) (lf 16712130791)) (node (node (lf 112161729912964) (lf 10200875032) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941189333009) (lf 136352864600136) (lf 26941189333009) (lf 26941189333009)) (node (lf 15101272277) (lf 720654015100207116) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 6715326495144419672198) (lf 116553870213148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1098994316951322636) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 765702107344224292) (lf 1925315) (lf 1925315)) (lf 3440973)) (node (node (lf 1026915284114751620) (lf 12080021544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 532543) (lf 950356289404665892) (lf 532543) (lf 532543)) (lf 1941613) (lf 1008895936929988632))) (node (node (node (lf 10134560903) (lf 98959536488464) (lf 10134560903) (lf 10134560903)) (node (lf 1062946280693858444) (lf 918834384642506806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 679955) (lf 720652915320127496) (lf 679955) (lf 679955)) (lf 8523833451)) (node (node (lf 927837191354310790) (lf 116558433779736) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 92487031319405306755432466) (lf 136353669906516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (lf 3227941)) (node (node (lf 10671579283) (lf 837756396002148382) (lf 10671579283) (lf 10671579283)) (node (lf 4362559533) (lf 950367283044712462) (lf 4362559533) (lf 4362559533)) (node (lf 6778560549) (lf 1071986464424575084) (lf 6778560549) (lf 6778560549)) (lf 3359067)) (node (node (lf 8486322024707295297670) (lf 1117015860944044072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 950357389050527782) (lf 125908377247941) (lf 125908377247941)) (lf 17114718439) (lf 13087522846))) (node (node (node (lf 83572078723204) (lf 12080021520) (lf 83572078723204) (lf 83572078723204)) (node (lf 61027123585063) (lf 954865381221597242) (lf 61027123585063) (lf 61027123585063)) (node (lf 729159) (lf 6272631650169745866760) (lf 729159) (lf 729159)) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 116553870016540) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 950352988990685192) (lf 12148170917) (lf 12148170917)) (node (lf 6241820701) (lf 8707718963693170966540) (lf 6241820701) (lf 6241820701)) (lf 3522863)) (node (node (lf 105014166282383) (lf 819741997895434270) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 1004399483859370004) (lf 69823350956091) (lf 69823350956091)) (node (lf 6912794663) (lf 8707718976887310499876) (lf 6912794663) (lf 6912794663)) (lf 3342701)) (node (node (lf 102816082665643) (lf 112161729380396) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098123517960) (lf 950363986388828202) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1941737) (lf 1008906383028650038))))) (node (node (node (node (node (lf 90119) (lf 900827140340645946) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 123156845821996) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270217) (lf 1044957720505810986) (lf 14564270217) (lf 14564270217)) (lf 1990771)) (node (node (lf 109961364447364) (lf 112155286831120) (lf 109961364447364) (lf 109961364447364)) (node (lf 91277957943850287122137102) (lf 7822320309438543102010) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038938879508502) (lf 8560027915313891016712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 211114286383168)) (node (node (lf 46732801187861) (lf 810742494416699420) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154597) (lf 950367282642059272) (lf 16443154597) (lf 16443154597)) (node (lf 794719) (lf 738678309348737038) (lf 794719) (lf 794719)) (lf 3326257)) (node (node (lf 8191210140077751713934) (lf 102265185058846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956079) (lf 1044951121959649300) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577781927) (lf 8707628905994274553894) (lf 16577781927) (lf 16577781927)) (lf 3309941))) (node (node (node (lf 1597587) (lf 1144026468625399884) (lf 1597587) (lf 1597587)) (node (lf 7315234859) (lf 109962840309806) (lf 7315234859) (lf 7315234859)) (node (lf 13758931085) (lf 950363986925699122) (lf 13758931085) (lf 13758931085)) (lf 136905641074869)) (node (node (lf 42334217707533) (lf 83565568294936) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 1117009263874179136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 8560081958509419560968) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 2080579607) (lf 100059853537308) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 1004396184787566604) (lf 105015642841255) (lf 105015642841255)) (node (lf 942187) (lf 855771900063236116) (lf 942187) (lf 942187)) (lf 3227973)) (node (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866543) (lf 127558315409512) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449960491) (lf 8707746005082144538672) (lf 7449960491) (lf 7449960491)) (lf 112163272884240))) (node (node (node (lf 10000375941) (lf 954846689523597328) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101190349) (lf 1071972722945146948) (lf 15101190349) (lf 15101190349)) (lf 17114783927)) (node (node (lf 43432789811215) (lf 95667712540696) (lf 43432789811215) (lf 43432789811215)) (node (lf 91880723694654925561987088) (lf 136353133035596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272217) (lf 8707529812508821061644) (lf 15101272217) (lf 15101272217)) (lf 3375389)) (node (node (lf 1261056275853262856) (lf 13422362652) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015911211163) (lf 950349690858405902) (lf 105015911211163) (lf 105015911211163)) (node (lf 8929278100447367282850) (lf 1062939682751217700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359)) (node (node (lf 56628540203047) (lf 12482723880) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 950367284521107492) (lf 1630403) (lf 1630403)) (lf 15906726061) (lf 107214597963804))) (node (node (node (lf 11208417415) (lf 327696) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060971) (lf 109963377180726) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 720654014831771656) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 26939175837705) (lf 783713199668314140) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 139654620758136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 6494001588452941152268) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 837756402512576650) (lf 7527046288075924013086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362510365) (lf 1071979316391034894) (lf 4362510365) (lf 4362510365)) (node (lf 16443613413) (lf 8781397866791225835556) (lf 16443613413) (lf 16443613413)) (lf 3408225)) (node (node (lf 57727649128487) (lf 95669054717996) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 1044951123167608870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040714415) (lf 878304193596047406)))) (node (node (node (node (lf 1138821) (lf 13087752250) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 6863008546213539004462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893214411) (lf 1098994318964588586) (lf 13893214411) (lf 13893214411)) (lf 9224480056519836713138)) (node (node (lf 2885804043) (lf 954873077803057168) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221931) (lf 9150539925943575281722) (lf 131403519221931) (lf 131403519221931)) (node (lf 2023641) (lf 6494001586253917896712) (lf 2023641) (lf 2023641)) (lf 3318163)) (node (node (lf 117108257235091) (lf 1116987273641295900) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1062972116733624328) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 1062937482520002574) (lf 1843423) (lf 1843423)) (lf 3326259)) (node (node (lf 15033704606) (lf 1008893184392560670) (lf 15033704606) (lf 15033704606)) (node (lf 69823216705591) (lf 1098994317488193556) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500509225) (lf 8707718977986822127654) (lf 66527500509225) (lf 66527500509225)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1117015863829921888) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 9371900848231422787630) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1071972721737187378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1103514964915290292)) (node (node (lf 81000834017453136196747268) (lf 6420178589958019465240) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131404458745999) (lf 16643981376) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 10671562903) (lf 954865381221548060) (lf 10671562903) (lf 10671562903)) (node (lf 16711606425) (lf 950363984375562252) (lf 16711606425) (lf 16711606425)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885)) (lf 3375433)) (node (node (lf 88255274414894044026257412) (lf 900815587817930792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551833759) (lf 130856850292846) (lf 140200551833759) (lf 140200551833759)) (lf 15906726059) (lf 139651063988240))) (node (node (node (lf 13221666949) (lf 4295196688) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 136351522422836) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101173961) (lf 1071984268823871592) (lf 15101173961) (lf 15101173961)) (lf 8121131113)) (node (node (lf 96217938911371) (lf 900803493190172696) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215908654132547092496) (lf 9150593980134220103758) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680011) (lf 792721504743063564) (lf 680011) (lf 680011)) (lf 3408159)) (node (node (lf 10805780629) (lf 13825064988) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 950352989393338382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 1044928582776586282) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 139646432968744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 1062972118612672548) (lf 55530505183301) (lf 55530505183301)) (lf 1067481769849749676) (lf 116559171977244))) (node (node (node (lf 22541666230281) (lf 1116987273641295888) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637904994319) (lf 9371900852629469298742) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 738678308946083848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523735103)) (node (node (lf 1225005488064790536) (lf 954849988058529820) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 3557187621) (lf 1004380791356112904) (lf 3557187621) (lf 3557187621)) (node (lf 2056347) (lf 8560054939110678544396) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 1302559) (lf 6862972508620426952734) (lf 1302559) (lf 1302559)) (node (lf 1423172670513905708) (lf 122606285127700) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 16443547813) (lf 8707628904894762926116) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 57727112224777) (lf 102266124582956) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 1071972720931880998) (lf 15503777927) (lf 15503777927)) (lf 9372022478413690945710) (lf 12080930868)))) (node (node (node (node (lf 1138823) (lf 1597504) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 837765192497971246) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 950367285326413872) (lf 1679437) (lf 1679437)) (lf 13724918087124272316468)) (node (node (lf 13624254603) (lf 13690830864) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 139650460008506) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728663) (lf 8781397851398063046664) (lf 1728663) (lf 1728663)) (lf 3178761)) (node (node (lf 117110136283269) (lf 918829986595848220) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1004380791624548364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 6494019603950962294798) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 319523) (lf 109961766567966) (lf 319523) (lf 319523)) (node (lf 34638307647519) (lf 116009886548010) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257865) (lf 7231916403891613597738) (lf 15638257865) (lf 15638257865)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 139649654702126) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879339945998) (lf 1044957721847988286) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8523800631)) (node (node (lf 918828891447050372) (lf 783709901133512728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 116561655005256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8120901705) (lf 8781695088973470040072) (lf 8120901705) (lf 8120901705)) (lf 3277077)) (node (node (lf 10671546503) (lf 109955995140124) (lf 10671546503) (lf 10671546503)) (node (lf 136351657132184) (lf 1044957718492545036) (lf 136351657132184) (lf 136351657132184)) (node (lf 1990887) (lf 7231916391796985692180) (lf 1990887) (lf 1990887)) (lf 3539273)) (node (node (lf 125906229436549) (lf 900818886352863272) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019321196232862) (lf 1004393987374891044) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16846250155) (lf 900827138058944536))) (node (node (node (lf 2617319431) (lf 86865713807376) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 8264979114614571089974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159128408264) (lf 1099008065611399276) (lf 123159128408264) (lf 123159128408264)) (lf 16712016089)) (node (node (lf 927828394254614662) (lf 109961363914776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92484965266054652776169490) (lf 9150593983432754987092) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608356753915930) (lf 1062937482385784844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522847)) (node (node (lf 2080612379) (lf 17046683676) (lf 2080612379) (lf 2080612379)) (node (lf 1126002723126591642) (lf 1004400582968360974) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693605) (lf 1062946279820984368) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 1035927981531652258) (lf 13690830888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 950352991003951142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438094895) (lf 548892))) (node (node (node (lf 79790579942186610048679940) (lf 95661806960656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841409253391) (lf 139650191573046) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406036) (lf 855771899257929736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443547838)) (node (node (lf 12013707411) (lf 4295295004) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 1004392885984198664) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 8560081960708442816524) (lf 6510321741) (lf 6510321741)) (lf 3440943)) (node (node (lf 10551960982613777367054) (lf 6862999530218191224862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 950352989795991572) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449944167) (lf 8707655926492527198244) (lf 7449944167) (lf 7449944167)) (lf 3178861)) (node (node (lf 90068884532267570048622626) (lf 9150485875051465343020) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12101532535098123534404) (lf 950356289807319082) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1958121) (lf 900827140072210486)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 1008901980485582894) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285601153036) (lf 1062972119417978928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 136905641320629)) (node (node (lf 1155085) (lf 1117015860944044048) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 13690830912) (lf 96218744414351) (lf 96218744414351)) (node (lf 2023623) (lf 8707628889501600137224) (lf 2023623) (lf 2023623)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 918833285130780700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388647) (lf 122606285062156) (lf 12282388647) (lf 12282388647)) (node (lf 843877) (lf 8781442890692871716878) (lf 843877) (lf 843877)) (lf 3309885)) (node (node (lf 1368227) (lf 9150593953745941037086) (lf 1368227) (lf 1368227)) (node (lf 105015911309487) (lf 122607493185586) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117020816129425608) (lf 8707746001783609655338) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 4496523280))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 918833285130879028) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714383) (lf 1099000917376532542) (lf 16040714383) (lf 16040714383)) (lf 16712130743)) (node (node (lf 1171471) (lf 7379472332187444281368) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 139651399532616) (lf 35737416622097) (lf 35737416622097)) (node (lf 14564368585) (lf 720657313635139596) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 1253401) (lf 136347495432220) (lf 1253401) (lf 1253401)) (node (lf 4228341811) (lf 1099000914021089292) (lf 4228341811) (lf 4228341811)) (node (lf 1925283) (lf 792723705108496420) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 1144013269854748712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592305) (lf 1004399484933111844) (lf 4362592305) (lf 4362592305)) (lf 1639370194860933164) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 4295294992) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 927841584031465526) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 6051162634893771505672) (lf 1745107) (lf 1745107)) (lf 17114816755)) (node (node (lf 7600842271574514024582) (lf 123155503644696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 102816619602099) (lf 139652204838996) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810587) (lf 7010501415318493364236) (lf 1810587) (lf 1810587)) (lf 3260709)) (node (node (lf 10671579275) (lf 86865713889310) (lf 10671579275) (lf 10671579275)) (node (lf 4362559517) (lf 1044951121556996110) (lf 4362559517) (lf 4362559517)) (node (lf 15906709733) (lf 1099008062188847212) (lf 15906709733) (lf 15906709733)) (lf 3391835)) (node (node (lf 26940786663461) (lf 15033172008) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 1004400584578973734) (lf 117111747289221) (lf 117111747289221)) (lf 16040911055) (lf 107214866432040))) (node (node (node (lf 900803497552822404) (lf 100059853537296) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 1008908577555349562) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 6493992579054663139336) (lf 729111) (lf 729111)) (lf 8523817057)) (node (node (lf 46730922074131) (lf 123151745089564) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170901) (lf 1004399483054063624) (lf 12148170901) (lf 12148170901)) (node (lf 6241755165) (lf 8707745985290935238668) (lf 6241755165) (lf 6241755165)) (lf 3178801)) (node (node (lf 8191075032088930599054) (lf 9150404802561591132190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211759) (lf 950357387842568212) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040927463) (lf 8707745998485074772004) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 96218878664843) (lf 9371864818334892130348) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512009) (lf 1004407181917274154) (lf 13490512009) (lf 13490512009)) (lf 15906709681) (lf 12215148598))))) (node (node (node (node (node (lf 155655) (lf 918841538850160698) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 136350985551916) (lf 129205167055019) (lf 129205167055019)) (node (lf 15638012041) (lf 1062965521945559082) (lf 15638012041) (lf 15638012041)) (lf 7852679219)) (node (node (lf 1138699) (lf 113254932676624) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 109963645616186) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777875) (lf 8707601867903835865096) (lf 1777875) (lf 1777875)) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 819749693805658140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16443154581) (lf 1044951121154342920) (lf 16443154581) (lf 16443154581)) (node (lf 778319) (lf 747685508603494414) (lf 778319) (lf 778319)) (lf 3162419)) (node (node (lf 123705863954585) (lf 9371783745845017919518) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956063) (lf 1062965520469164052) (lf 69823350956063) (lf 69823350956063)) (node (lf 15503777959) (lf 7010555472807673069606) (lf 15503777959) (lf 15503777959)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 112161863598126) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738445) (lf 950367285460631602) (lf 14832738445) (lf 14832738445)) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 83567178907672) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 14227767360) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510288981) (lf 8707655911099364409352) (lf 6510288981) (lf 6510288981)) (lf 3293455)) (node (node (lf 3691192343) (lf 12214255644) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 950356287794053132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1062937482922655764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 810743593928343592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866527) (lf 129756533358700) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040960235) (lf 8707908134668730171440) (lf 16040960235) (lf 16040960235)) (lf 123156241842192))) (node (node (node (lf 11074117765) (lf 10200743952) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 113261777895476) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695949) (lf 1098994320709419076) (lf 1695949) (lf 1695949)) (lf 16577781943)) (node (node (lf 43433863553039) (lf 98966247473176) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215908654132681343016) (lf 139651667968076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711885001) (lf 738678309214519308) (lf 16711885001) (lf 16711885001)) (lf 3391773)) (node (node (lf 1261056275853246472) (lf 954875276826345500) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001528610987) (lf 1004392886386851854) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876069) (lf 792727003643379754) (lf 1876069) (lf 1876069)) (lf 3490127)) (node (node (lf 88858040197222780681601030) (lf 1144016568389681192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1044951123033391140) (lf 1663171) (lf 1663171)) (lf 15906676941) (lf 107214866432028))) (node (node (node (lf 13356032135) (lf 783720896249823248) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994343) (lf 112162400469046) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327135043605) (lf 6493920521460625080328) (lf 64327135043605) (lf 64327135043605)) (lf 1144052310303654074)) (node (node (lf 1224988445433233416) (lf 819741997224149020) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929061900174174208146) (lf 630578720192692232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728667) (lf 8707610877302113878028) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 1946378253) (lf 94568603549726) (lf 1946378253) (lf 1946378253)) (node (lf 4362444829) (lf 1098994317085540366) (lf 4362444829) (lf 4362444829)) (node (lf 15906676933) (lf 6494019616045590200356) (lf 15906676933) (lf 15906676933)) (lf 3440993)) (node (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773485231) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 1144021520219095098) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 819750793988456494) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 1099000916034355242) (lf 15772262603) (lf 15772262603)) (lf 2007157)) (node (node (lf 9597722763) (lf 1117002666804314128) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 116560715481146) (lf 105015240155303) (lf 105015240155303)) (node (lf 1777815) (lf 7010510420318724866056) (lf 1777815) (lf 1777815)) (lf 3350935)) (node (node (lf 117110136283283) (lf 11543085084) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 1071972718918615048) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827023) (lf 6272631653468280750094) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 123156108132504) (lf 1116979577060065310) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576082975) (lf 116009483894820) (lf 34638576082975) (lf 34638576082975)) (node (lf 13282196222757368004648) (lf 9002866883166711824422) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 1117015865977405536) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 9150593962542034059310) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 1071979318806954034) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 81000834017453136398098436) (lf 711652308303462424) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 17046683712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510288969) (lf 8707718961494147710984) (lf 6510288969) (lf 6510288969)) (lf 3522833)) (node (node (lf 10268893319) (lf 1008908577555300380) (lf 10268893319) (lf 10268893319)) (node (lf 16711590041) (lf 1004407179904008204) (lf 16711590041) (lf 16711590041)) (node (lf 1876163) (lf 6494019607249497178132) (lf 1876163) (lf 1876163)) (lf 3408201)) (node (node (lf 99517413499013) (lf 927837185984806952) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551768223) (lf 134154579869812) (lf 140200551768223) (lf 140200551768223)) (lf 16846282987) (lf 107212584484888))) (node (node (node (lf 13221798021) (lf 109955994845200) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679561) (lf 1071984269629177960) (lf 1679561) (lf 1679561)) (lf 136905775554793)) (node (node (lf 96217938911367) (lf 10201071640) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 123159127523406) (lf 11879702701) (lf 11879702701)) (node (lf 679963) (lf 801728703997820940) (lf 679963) (lf 679963)) (lf 3440927)) (node (node (lf 10268876937) (lf 14227767324) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078634) (lf 1004396184921784334) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 1062942981286101034) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 954873077803057192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181701) (lf 1071972720797663268) (lf 42336097181701) (lf 42336097181701)) (lf 1957999) (lf 116561319460892))) (node (node (node (lf 40133852274697) (lf 11543085072) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123601455) (lf 9150593966940080570422) (lf 61027123601455) (lf 61027123601455)) (node (lf 134704470204565) (lf 747685508200841224) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 3422724115) (lf 10603446300) (lf 3422724115) (lf 3422724115)) (node (lf 3557187605) (lf 950340894362599432) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956932425629850) (lf 8707628891700623392780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244331)) (node (node (lf 10551960965571011592206) (lf 783713200876404766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423169371576303644) (lf 950349691261059092) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15369543845) (lf 7010555471708161441828) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 57727649128457) (lf 9371783753541599313964) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 1071979318001647654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960233) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 954873085252239432) (lf 1204359) (lf 1204359)) (node (lf 3288703019) (lf 102266258800686) (lf 3288703019) (lf 3288703019)) (node (lf 59928551661581) (lf 1004410480854859824) (lf 59928551661581) (lf 59928551661581)) (lf 112434528969722038816768052)) (node (node (lf 11476787339) (lf 1117005965339246608) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 1117002666804314176) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827015) (lf 6494019600652427411464) (lf 1827015) (lf 1827015)) (lf 3260681)) (node (node (lf 810731505810817156) (lf 927837185984806940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 950340894631034892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348696) (lf 8707628892800135020558) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178813)) (node (node (lf 352291) (lf 112160789856286) (lf 352291) (lf 352291)) (node (lf 69823216672815) (lf 122606956314666) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712016101) (lf 8707655929791062081578) (lf 16712016101) (lf 16712016101)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (node (lf 12322920488879339913230) (lf 1062972120357503038) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130803)) (node (node (lf 112161729912970) (lf 83567179005976) (lf 112161729912970) (lf 112161729912970)) (node (lf 1450033) (lf 9371900862525073948744) (lf 1450033) (lf 1450033)) (node (lf 5973286937) (lf 8781713103371979554824) (lf 5973286937) (lf 5973286937)) (lf 3293461)) (node (node (lf 12282224791) (lf 112155286831132) (lf 12282224791) (lf 12282224791)) (node (lf 16644489368) (lf 1062972117002059788) (lf 16644489368) (lf 16644489368)) (node (lf 1892547) (lf 8707655917696434176020) (lf 1892547) (lf 1892547)) (lf 3375437)) (node (node (lf 810742502000967812) (lf 927840484519739432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1144019320927797406) (lf 950352990869733412) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15772246187) (lf 918841536568459288))) (node (node (node (lf 2617368583) (lf 1116979577059786768) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907596) (lf 102266795671606) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1099008066416705644) (lf 696403) (lf 696403)) (lf 1121531563521933528)) (node (node (lf 927837190347636870) (lf 112160387203096) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 92487031319406406334308386) (lf 123159530176596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827037) (lf 1098966279404814348) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 3959660571) (lf 783713199668396062) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 950363984509779982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1062947379332612146) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 1035923583015338118) (lf 13825065000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 1004396186532397094) (lf 117111747322053) (lf 117111747322053)) (lf 17114718443) (lf 1597468))) (node (node (node (lf 79791760605864921497911300) (lf 1116988373152940048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 900822184887844922) (lf 61026049810471) (lf 61026049810471)) (node (lf 9002984002601856041108) (lf 1044923083607834632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555359906676926)) (node (node (lf 12013756563) (lf 109955994943516) (lf 12013756563) (lf 12013756563)) (node (lf 7852171301) (lf 950350789967396872) (lf 7852171301) (lf 7852171301)) (node (lf 6510321693) (lf 8707655913298387664908) (lf 6510321693) (lf 6510321693)) (lf 3457327)) (node (node (lf 86441664369572064459407374) (lf 98966650126366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244527) (lf 1004396185324437524) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535)) (lf 3244397)) (node (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460469257547055112) (lf 1004399485335765034) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040927409) (lf 918841538581725238)))) (node (node (node (node (lf 1335435) (lf 1144024269602144328) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1116988373153087534) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601103884) (lf 1071979318672736304) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 134706483601589)) (node (node (lf 42332338626565) (lf 15033171984) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971431) (lf 1117005965339246656) (lf 131403384971431) (lf 131403384971431)) (node (lf 1630359) (lf 6567833598545164107784) (lf 1630359) (lf 1630359)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 954862082686615580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292327) (lf 1004392886252634124) (lf 12819292327) (lf 12819292327)) (node (lf 876645) (lf 738678309751390228) (lf 876645) (lf 876645)) (lf 3326269)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 122608298491966) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449976939) (lf 8707908131370195288106) (lf 7449976939) (lf 7449976939)) (lf 13086457872))) (node (node (node (lf 10000343173) (lf 17047249022) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 12080119860) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 1044951125180874820) (lf 131405532717199) (lf 131405532717199)) (lf 17114783987)) (node (node (lf 43431850270731) (lf 94568200896536) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941055115281) (lf 116561923440716) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711885013) (lf 6272559594774731063308) (lf 16711885013) (lf 16711885013)) (lf 3473689)) (node (node (lf 1261021641035644936) (lf 524316) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228341803) (lf 950340894765252622) (lf 4228341803) (lf 4228341803)) (node (lf 1990851) (lf 801730904363253796) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 8412526040113556504708) (lf 12214255656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532529) (lf 950357388916310052) (lf 532529) (lf 532529)) (lf 13429720636300764741676) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 112155286634512) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 1008906378532094006) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 6493884492663606050824) (lf 1728707) (lf 1728707)) (lf 17114816747)) (node (node (lf 9346855575561) (lf 136349643374616) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 136354475212896) (lf 133602945179827) (lf 133602945179827)) (node (lf 2056415) (lf 8560027917512914272268) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 12550660251) (lf 10603528222) (lf 12550660251) (lf 12550660251)) (node (lf 3959857181) (lf 1044957718626762766) (lf 3959857181) (lf 3959857181)) (node (lf 16443580645) (lf 6494001601647080685604) (lf 16443580645) (lf 16443580645)) (lf 3440987)) (node (node (lf 22542605918217) (lf 16643981352) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 950363986120392742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911023) (lf 11544059948))) (node (node (node (lf 109960357789828) (lf 12214255632) (lf 109960357789828) (lf 109960357789828)) (node (lf 61027123585039) (lf 1116994970222854202) (lf 61027123585039) (lf 61027123585039)) (node (lf 680007) (lf 6567779555349635563528) (lf 680007) (lf 680007)) (lf 8523817025)) (node (node (lf 29139004497941) (lf 327708) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154611) (lf 950357387037261832) (lf 16443154611) (lf 16443154611)) (node (lf 15101305045) (lf 8707908114877520871436) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 8191210140627843104918) (lf 100066161770526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 950363984912433172) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831)) (lf 3482023)) (node (node (lf 129204361732267) (lf 113261241024556) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638012101) (lf 950367284923760682) (lf 15638012101) (lf 15638012101)) (lf 1941681) (lf 13087719478))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870335869190202) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262138234951729288) (lf 1071972721200316458) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443662515)) (node (node (lf 1006739467) (lf 524304) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 112162668904506) (lf 105015240155307) (lf 105015240155307)) (node (lf 1827033) (lf 8781388844198808289288) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 83418980840614172431630340) (lf 918828887084204060) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1044957718224109576) (lf 134702322458773) (lf 134702322458773)) (node (lf 1040479) (lf 792721504877281294) (lf 1040479) (lf 1040479)) (lf 3227955)) (node (node (lf 10805821592) (lf 927828389891932190) (lf 10805821592) (lf 10805821592)) (node (lf 34638576148527) (lf 1062972117538930708) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266164902) (lf 7231916401692590342182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 113261375242286) (lf 3288703013) (lf 3288703013)) (node (lf 15906480269) (lf 1044951123972915250) (lf 15906480269) (lf 15906480269)) (lf 1117027414004498644)) (node (node (lf 80999653353768227677749252) (lf 900803493189877784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 15033172032) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973385289) (lf 8781442887394336833544) (lf 5973385289) (lf 5973385289)) (lf 3375377)) (node (node (lf 3691241495) (lf 1144014369366392860) (lf 3691241495) (lf 3691241495)) (node (lf 12282405017) (lf 1004399483322499084) (lf 12282405017) (lf 12282405017)) (node (lf 1892581) (lf 1098966279941685268) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 88255274414894044227608610) (lf 819750793317302312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015642808479) (lf 129757338665068) (lf 105015642808479) (lf 105015642808479)) (node (lf 16846266603) (lf 9003074054247129382960) (lf 16846266603) (lf 16846266603)) (lf 1335312))) (node (node (node (lf 13221601413) (lf 2684583952) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695945) (lf 1062977069569114216) (lf 1695945) (lf 1695945)) (lf 9372063017957968363702)) (node (node (lf 43433863667727) (lf 100065759117336) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 116562057658446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 747685508469276684) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 10268893321) (lf 1117004865827602460) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 950350790370050062) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 801734202898137130) (lf 7315726437) (lf 7315726437)) (lf 3539279)) (node (node (lf 88859811120685952419553314) (lf 109955995140136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 1044957720103157796) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 109964249595932))) (node (node (node (lf 7305658333200028598407) (lf 837764092583575568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 113261912113206) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 7010429355525432049672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089087)) (node (node (lf 1225005488064806924) (lf 86865713807388) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 8929061901273685835922) (lf 1004379691844468744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056395) (lf 6494019602851450667020) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 1946329101) (lf 9371720695450234617886) (lf 1946329101) (lf 1946329101)) (node (lf 3557138461) (lf 1099000914155307022) (lf 3557138461) (lf 3557138461)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901)) (lf 3473761)) (node (node (lf 26940786647049) (lf 100067101294636) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 1062965521677123622) (lf 5302198343) (lf 5302198343)) (lf 140203773452463) (lf 11677491246)))) (node (node (node (node (lf 1335429) (lf 123158389325888) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980235) (lf 1004400585250062384) (lf 13758980235) (lf 13758980235)) (lf 64329148440629)) (node (node (lf 10403029131) (lf 13422362640) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 123157785346106) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728711) (lf 8560036922513145774088) (lf 1728711) (lf 1728711)) (lf 3514795)) (node (node (lf 117108257235077) (lf 1144008871808172060) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437260579116744491030) (lf 1071979315988381704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2089183) (lf 8707601871202370748430) (lf 2089183) (lf 2089183)) (lf 3408183)) (node (node (lf 15033704600) (lf 10603724830) (lf 15033704600) (lf 15033704600)) (node (lf 69823216705583) (lf 122606553661476) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282128667113555558440) (lf 8707908129171172032550) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 15033172003) (lf 1409392645) (lf 1409392645)) (node (lf 7315267629) (lf 123156980039726) (lf 7315267629) (lf 7315267629)) (node (lf 12322920488879339946054) (lf 1004410481794383934) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8523817079)) (node (node (lf 94567463469188) (lf 7600770210677578252312) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781505959783715651750) (lf 7822338331533634011208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 9002866866674037407752) (lf 8120967257) (lf 8120967257)) (lf 3178773)) (node (node (lf 12282175639) (lf 12482723868) (lf 12282175639) (lf 12282175639)) (node (lf 12215287960) (lf 950367282910494732) (lf 12215287960) (lf 12215287960)) (node (lf 1876131) (lf 7231889370199221420052) (lf 1876131) (lf 1876131)) (lf 3424585)) (node (node (lf 125906229502117) (lf 1116988373152940072) (lf 125906229502117) (lf 125906229502117)) (node (lf 860289795624386718) (lf 134155385176180) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040943819) (lf 734173610880778264))) (node (node (node (lf 1105927) (lf 136347495137296) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 837769590544482358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843405) (lf 1099005866588143720) (lf 1843405) (lf 1843405)) (lf 16712130793)) (node (node (lf 113811198828687) (lf 7822320290746845429784) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879694508) (lf 136353267253326) (lf 11879694508) (lf 11879694508)) (node (lf 614427) (lf 855771899526365196) (lf 614427) (lf 614427)) (lf 3473695)) (node (node (lf 10805780617) (lf 15033171996) (lf 10805780617) (lf 10805780617)) (node (lf 1126004372998078618) (lf 1004399483456716814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 1098971778305130538) (lf 7852630117) (lf 7852630117)) (lf 3473749)) (node (node (lf 127005338427527) (lf 13422362664) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 1071979317867429924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826438324303) (lf 286748))) (node (node (node (lf 40134926016521) (lf 810743593928343568) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060943) (lf 123157516910646) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406084) (lf 765699906710355976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578824383)) (node (node (lf 3422773267) (lf 98959536488476) (lf 3422773267) (lf 3422773267)) (node (lf 7852171315) (lf 122606285029384) (lf 7852171315) (lf 7852171315)) (node (lf 1810525) (lf 9002776796880513089548) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 10551960982613777399830) (lf 95668115193886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423172670111186972) (lf 950350790772703252) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 9003074085041038983332) (lf 7231916400593078714404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309923)) (node (node (lf 1400875) (lf 11543248940) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1098994318696153126) (lf 1646665) (lf 1646665)) (lf 1958125) (lf 1144021519816441908)))) (node (node (node (node (lf 1335431) (lf 1008916278633300040) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9371783754641110941742) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153092) (lf 1044957720908464176) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 13724904574675183108148)) (node (node (lf 13624270987) (lf 13825064976) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 13422362688) (lf 131403519221903) (lf 131403519221903)) (node (lf 2023647) (lf 7010528434717234380808) (lf 2023647) (lf 2023647)) (lf 3293449)) (node (node (lf 954846693886673028) (lf 11677319196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503480342) (lf 1004384090159480844) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304993) (lf 7010555459613533536270) (lf 15101304993) (lf 15101304993)) (lf 3244349)) (node (node (lf 417827) (lf 113260301500446) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 122607358967856) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241481) (lf 9002803834970951778346) (lf 15638241481) (lf 15638241481)) (lf 3178881))) (node (node (node (lf 4630683653) (lf 1144037463741677664) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7527109350565335220276) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 1071972722542493758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114800375)) (node (node (lf 918828891447050372) (lf 954846689523728408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901657) (lf 5460875833932270125068) (lf 8120901657) (lf 8120901657)) (lf 3375385)) (node (node (lf 12282159239) (lf 113254932676636) (lf 12282159239) (lf 12282159239)) (node (lf 16644472984) (lf 1071979316256817164) (lf 16644472984) (lf 16644472984)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 1026919682631049378) (lf 954862082686615592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592305) (lf 1004396186398179364) (lf 4362592305) (lf 4362592305)) (lf 9224444023324234301610) (lf 954870333587488792))) (node (node (node (lf 9597689991) (lf 10603446288) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 9371783759039157452854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 942163) (lf 1099009165123027054) (lf 942163) (lf 942163)) (lf 2056315)) (node (node (lf 927837191354310794) (lf 113259898847256) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 92487031301390908245950482) (lf 9371954912317672259668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 6272631652368769122316) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 3959676955) (lf 810734797835272222) (lf 3959676955) (lf 3959676955)) (node (lf 4362559541) (lf 1004407180038225934) (lf 4362559541) (lf 4362559541)) (node (lf 7852564517) (lf 1062953976402378814) (lf 7852564517) (lf 7852564517)) (lf 3539287)) (node (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1004399485067329574) (lf 125908377215173) (lf 125908377215173)) (lf 16040943791) (lf 10940039198))) (node (node (node (lf 110511187370119) (lf 11677319184) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810447) (lf 918836583665762362) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148553160883421374)) (node (node (lf 7748434236364146507923) (lf 112155286634524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 1004393985495842824) (lf 7852171285) (lf 7852171285)) (node (lf 6241820749) (lf 9002803818478277361676) (lf 6241820749) (lf 6241820749)) (lf 3506479)) (node (node (lf 88521357582479) (lf 6863008537417445982238) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244511) (lf 950356288330924052) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449927719) (lf 8560145024297365651492) (lf 7449927719) (lf 7449927719)) (lf 3309933)) (node (node (lf 90068884532267569981440010) (lf 9150503889449974857772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101532535098123534344) (lf 950357389318963242) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1958065) (lf 954870335600754742)))) (node (node (node (node (lf 1597579) (lf 954875284275494988) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 11677466670) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980237) (lf 1098994319367241776) (lf 13758980237) (lf 13758980237)) (lf 136905641205973)) (node (node (lf 24740957921293) (lf 16643981328) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105904783) (lf 13825065024) (lf 105015105904783) (lf 105015105904783)) (node (lf 2023575) (lf 7010555456314998652936) (lf 2023575) (lf 2023575)) (lf 3260685)) (node (node (lf 954862087250813060) (lf 12080021532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 1004393985764278284) (lf 12282290327) (lf 12282290327)) (node (lf 876647) (lf 765699907515662356) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 1466531) (lf 136350046027806) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 116011631378500) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315742763) (lf 9003074050948594499626) (lf 7315742763) (lf 7315742763)) (lf 107214597963792))) (node (node (node (lf 11074084997) (lf 83564762955792) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 109963242962996) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 1062965523690389572) (lf 131405532684431) (lf 131405532684431)) (lf 16577880247)) (node (node (lf 43431850270727) (lf 7379481339386699038744) (lf 43431850270727) (lf 43431850270727)) (node (lf 35737416605713) (lf 9150593979034708475980) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368537) (lf 6493920523659648335884) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 10330573011789929414664) (lf 139646432968732) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959840811) (lf 1004384090293698574) (lf 3959840811) (lf 3959840811)) (node (lf 1990819) (lf 855774099891798052) (lf 1990819) (lf 1990819)) (lf 3408207)) (node (node (lf 1368103) (lf 102258876825640) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 950363985986175012) (lf 565315) (lf 565315)) (lf 1639370194458083372) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 116553870016528) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994347) (lf 12214337590) (lf 34637904994347) (lf 34637904994347)) (node (lf 1990867) (lf 7231754255613330292744) (lf 1990867) (lf 1990867)) (lf 17114816699)) (node (node (lf 26939175854093) (lf 139648178307096) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213615283) (lf 9372063005305799114848) (lf 133603213615283) (lf 133603213615283)) (node (lf 1826971) (lf 8707601870102859120652) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 12550627475) (lf 1144001175226744862) (lf 12550627475) (lf 12550627475)) (node (lf 3959791645) (lf 1062965520066510862) (lf 3959791645) (lf 3959791645)) (node (lf 15638241477) (lf 7010510435711887654948) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 57727112241189) (lf 17046683688) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 1004407181648838694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114718415) (lf 13087637548))) (node (node (node (lf 900803497552822404) (lf 12482723856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 12482773050) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 581655) (lf 7010501413119470108680) (lf 581655) (lf 581655)) (lf 8523620417)) (node (node (lf 46731190542357) (lf 139646432772124) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 950363984107126792) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101305037) (lf 9003074034455920082956) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 8191210140627843104910) (lf 9371765731446508404766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 1004407180440879124) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911047) (lf 8781695104366632828964) (lf 16040911047) (lf 16040911047)) (lf 3178869)) (node (node (lf 102815948431499) (lf 9150539918246993887276) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490495625) (lf 1004410480452206634) (lf 13490495625) (lf 13490495625)) (lf 1908913) (lf 1144021519950659638))))))
set_option maxRecDepth 524288 in
private def p22201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a761e4806f1d370284714c3e70e8a0fd471487369d3338ac1f94e978256393a74ac1851bf9388e28581851c453a4e284812302dd39360cc8e4c9d2303e409e4e8f8d76050a397c7870e5d3a36724813c9ce30eb473847078f0a1c1a37ac06f0de90fe62c5806f07920fe24d4c511075626a2745c73d0e5511a622a84689d13142c0c385189c4f03fc7134e8780de03aa37ace7301d21cbc3c386a885071df437a82829d0b1cf43534e6389f6398a344c6cd0e220c5a003c0070ebe1a22741c55b0a853a0609181409cff01ac0a14daf8a120e5c6d7439f8a1e0e7a390c509072636ba356c7210d5939f635d86a89927018406a4c879966321c0ef8c928e7b1e4439e48bb80d601bc45d4145807602ba09ec14508f604f273dc3951cd5395e28581851cad39e632a8e450bcd39c62878e708a2b13d428184091cea1a9c35587910efa1cf43b3843108f2145273bc4550952040c30884f908d50f5622d83d49ceb0284073458588b61612739c58b096601bc1fbc3e707ed39c62f086749cdf18e42c886549cdb128432a859907d9361628786370ce535b664f8d8503ba35b2728c4ab1ca11be639086f89cd7070418b4e698efa1bd2239c45b08e5399e089810d00493996288813502ba060a731c0a102d1102e20584ec9cc30c6c1844e5f89f203fc0918e269cbb136426d834e9bfb14446fe4e5b8a16395a72cc4550792119a386c7910e19395e26185188ea71e443a984828e2b18f4320854286db1c541b64e558f261d0e3be87429ca701b40a14e5181fe0502727c511074a36ca239c11108e539362b081b6895b12b428a4e1f88b6387a369c7210da5392e36683130e231e1c3884e498eca1aee3c386ba9c5f18e431a854295cb028425a806d07ce2b940a184830d6e1e443a94e2d8a06055c28a87610f22048c1c68e2c8d9338bc3644e478cba196c2a14e4588be196c3054e438a06145235ac45b0d69390622d850108e511be22d847287ab0f542374e3f88b611ba71ec6c50d711da66dc81408107143c1d685e10ced020604080090105179e2ca87688bcb17942f385429c77186c31085429c7315743154e3785b60d2a71ac2db069d38ce2ea8e318bb2150a717c7910ec138b6364816e9c4f12ac22a8e268f1f1e443c74dfd873a04d46d9439f873e37f2715c74b1c531e343964e2788d60504712c74b0f1a1ae23b4c6370a1e16442a1865d0baa19c2368c7690da11b163c686c49c4704ac6d94e0d896214520adc15b02f906a601c81a88b0b14041ea84708b0716142c184a09bfb197c4d4c6430ce515262a4864b0b1901960cd858500c903d629b853b01ea0b924d3c1fd0a851afe3b486be8dd7024405746e38b560244122820c8173067c70640b5816a002c05c46d99bfa1b62370c5690c51146e2d18277011607d2139c05504e6064437081c90a36147c0d38e1d1c451b860c886e10dc61e243c586d50dd6069c28e8e22934b269c4d282db13511c663bd87189c47022c13981f49c4305e41d74e1f89fa11ca70cc0951c310f4e1df841507a5387637486d49c37067c17e860705c51c9e3af87269c330a241054e178296061a70ac66b15590f461df846507a1384e0c88213011607c437687850db206aa702c26101163812708c19f0a6214dc0ec801505cd383e0b38e069c1b004c00d81d90a660b9a705c1910aae0bd40d34e098b3a16ea703c08701be029a702c191042607c2457c5c30a85019603281d682c3012c457415f82c2057c0124e03832a0cf41db8dde8d0b1a140034e0181be0b0a6ffc26d0589148e29185ba9bfb1e1438b4dfb82760cca6fcc7850ee91e0e1df855508ca0f4a382c7890e091b060a186918d221b02084c61702121a2e34587829bef16742b98df58b7637ce29287730f121db26f5cdeb0e090f961e083e49be301942504def877e0f4c30b8ded8e4a1e063bd87809bd71e2438a4de980be075234dc2c90d361e2c37e477983a2074c0098531041d1b962b58199060606da346c68d0ef11a1e3c486e08b530664026856d037515fe34386e4887f0f0c030843f0afe0fb22d3c5a70b5213b26f3c6e10f121bea6f2c3bd0589378e044821703e137660cc82851bc606e429385291bb1378e004800b03aa14c41054de181da0b4a6efc167011208841b481f10dd21c526eec3c1009a15b41f04ddb878201342b683e28d6b12f423a468b8d161ad2374c7890dd137660ea80130415375e0bc81868d431d7c3504dd58d3a374e3c287229ba30664026856d0371373e3c286d89b9b16d404c820c992f1a9c06cc7910d91035e06b801301b132360298575039109c61388c89192a099464b427184e2323412f8c8a84e309c412e8c9e9b9716042d285ea8e631df43984dc98a16116c25c84a09907078c0ed8c829b8f142c2608518982b305460984a096572cac59684a09b8b16cc1054dc38a1e0ed45e04dc18cc619842a148af878211b42b483e49157096c06088aa8b5f16bc2d684ec915722ac06288ae8e9b1e343a546c789f211a40b4874d0f0e1b1a6dfc4f502d21454362878d0ec51d1620484188d1f1a3c3a24dbd8cbe19d26ddc5b1041d36e636487910d6d0d362da84ec86970d34275834a9b6f167c2dd4db5826205640c14db18a12054c6d84db382ba05f26d8c37d1b5f049c0b74093811e024c2764dad81e60b8a6d5c1910351) (ReplayFast.packedGroup 6 0x1147a84f6d811a035275bc58f1a7b1c7c36f4d2182ba05fa68ecd2105da3472690cd2105e634f2364c6c91d5d05660ac8eb69ed71cf47b4c40908653d9e05083c919813d960fc834a92f704944bd4ec182663b023b4c0ff0956054c3b448e5824a048c4724f638e5e192c1f94e2789f204947134f6182a63a4a79dc4b700da3b3a758c0c71e7605d220ec4f70792107268ec2eb1a391da609387691d6104fe1f3813e9ebf373c34e462f8c6218bc5394f5d9eba089c10d823319cd3d767ae8cd9044235927aec215045a335a7adccf70442365a0dec0490ad606f27accf591eb60e641c789769eb725a41c88a0a9eb33d5c1c5839712d53d5e1c98387072a26127aac1230ed23a4a1f2c04b07c93d4e0368e0c827f01b409f48d1894a12ac25388d08db31b641b74f518ace09340de4141824a05027a7c3c908d125ee091897a9e9b07e41a84f4b8402150a65cccb918c6038c6834f498bc219da7a3c0fd028131a63358c689e8b1b24794411f80d604f208cc11f001a0462762c4a71d893d0e6f08db91b5d3d0602280ae9e7f033c2204f3d8b620a741054f3b9da610d279cc10102813cde048820a9e6b1c3435b4f3380b63a92798ce330ce13cbe1e284ec9e5b17846de4f2b80de03a2794c4f11c853c9e24f81829e4b0e4c06081729e470e340b84f218ac63c7e2d285429e3b01ac7064f1b8cbe0d3a776c0c31dda10ca78cc0c301c93c5e061816c9e2b01ac7544f0f8ce219cc2e683711e1e10d26d7c1531b5d3c4e0a9816e9e230fb42504ec381863b3220ec4671d861072787c7470da605c2778cef102d93c3639583f29e1714cc3144f098ad20f72783c08d015d1d6620487589e0b122c24f81509e0715bc780c04707bd38b61f38e2c9dff060c77ec0cb019a009277dc6c91c853be631b86709def15b41f247678e861d9a779cef308d53bd62348ef38e9a1d8c7214ef188fe10c2777c38902ae3ac2776c4cf02d936fe25c8dbe9dd71b140b44ee981423862773c3ab02f93b961e384189dc7011c1f0413f8246030c09f8ee18d761e32747ce8f0f193b7e1e380f908e1050e0a183f49dbb139c2154edb80ae01ea76cc3a51daf197c3394ed58ce619c41b885cd02e610cc769c7430d9d386627d86c50e6e05a426784188c7f010c05742dd8c7e0b7430546638cc63862768c15d030538ae71584668f1b1b343a0878c828711fc0a1443d8b5e10f42084ecf824a050a766c3e708613b2e02083de9d9310342764ec78246054c0b64ec5879211a420b8ec38e761d3a74cc4f707923a642344ec18262009275fc4e908813af62b483e09d7710242184eb9899e10c275bc13101ed3ad671583f49bc71d4c3a4475b89f603fc6f14007800e1d6a755c55f07c139ee026856d037938b6204842e9c2713d47574e039c7e11bc08983e09bdf012c1f04de3879211a43a886911ca137860928e509bbf13e475787650d7639426e1c5b90c0136fe27e8518991b1aec3b28eae990700f40208470826f04dc02ec05d09411e461ec8e3e8f1b1414755478b8aaa37ba3c4c2611c2506560ca8dde8d8f115436345038a0636fa1fcc4a707f11e1e3198e7a8f0b12c4716477d84be380a3bdc5111b8512b628184ac835315640d44779833a1de23b8c5471c110f4e2a883d28edf0784641476d832e37823afc1e519191d760ca8de282e314240b841c58326071216bc19705ad0b560cb82d485b3065c16c42d3832e0b4a0e4c193039107360c981cc838f064c0e341f5832a07d20f8c19503e107ce0ca81f283ef06540fb43cf877e0f3a0d3c191034d06ae0c881aa88631414218446b88aa11aa233c45508cd05d6284817482db14240b641738a1205ca336c5070cd910de2828436886b141421a442f8a0a10ba219c505086506960c881a48d631e1435846d78f161b5a39dc77d0e751aae3be86aa8eab1e1c3aa47578f1a1d5a39bc78d0e6d1d663c887588e3f1c7c3b847298e3e1ca2352c75f0d491a5e3af86968d671dec35945258f121492342c7890d0914963b685248eb71dbc29244d38eba134a3acc75909a51d5e3ad84d289071d5c24147558eaa120a759c5750397064c0e54eb1824e05be284816e9d5f12c472143d5897614041ea4ead825605f20adc51102b51e0e01b87828a37065428d4e19833a38626f4c19b1bd137160ce8dc49b7b143c6de4dbb833a36ea0dec199037906ee0cc81ba87bb0f041ee43e387820f8a305c45f0c1503de23080f6836f06640db41b9833206e20dac1990369075e0cd81d683b3066c0ec4207833a081a28cc50b0a3107560cd81d483a7066c0e941d18336074223bc45b08ed11c622d847088eb116c23a4411878a10421efc3c107bd0f861e083e087db0f0c1f6420f833a083a104c19d041108360ce820c8417067410544418a1a110233cc50f0cf119c628786708ceb143c33a42e5833e0b92173c19f05cd0b8e0cf82e285c3067c1704dad833e36b20c0c511030105ee288817a9b6714446d9417d8a2205f20bfc51102fd19ce28786728cef143c33b4e65873a3992722c63d1c891b8e0ce86e29b9b06746e64dd9847637626dac5111b69060e28881829d5705b426784309d530494706c4b10a06050c7248e0c9d4f166432a4ea5807601e2751c125062d3a8631b80829d3f119460f4df98b7a1c8e6fc87228e971d2c3c686b90279)) (q (ReplayFast.packedGroup 6 0xec461c41c78a1a14440e3808d00be034a0e3c50f0a2217bc0e38b62835314342878c090bda300c3af8bd51b960a9c1548bfb169a0edc07082c2834f1434288825b01ae06a2027c00102c20ad47e98faf05d2013c12881a7049d06a612d850d0a1e06a46e581cb169a09745a441cb84c2099c5ea41a9981209845b141a78bde3024587821101b62d8c1398bed0076143c28881a9189a15340d386d50dd2071e7028339067e0cf46168c3906460ec20d4c05b080a01f206dc50d0a2202347da404f800205847e9821105d206a41228b3715ce17b4599854d034e1b5434381c7009e2c7c14e8fcc809f143428885750392013c02a8b13012a0a8c06d41c78a1a143c288825b1b962c7c1338b13012a1bfa0d4c00102c20ad47e98faf04220ba412c809103521b5436f86d70d0e1c1434686fd038e096c0e58b0f135a2d8c133826b17da30e4287851108d9072e12d80910a1a14447e681cb15ee099c06b8aea8397096c6dd83390b62143428785eb0ae23f3417489ad03962d245f4826b0aa62f7c1a08bdb162e148c16a4b1784b63f120e5c33904b60ba4133826516ae0d045a98fc50396001416949ad8a1a144437fc05701b5071e10882c5076e26b4288850d01ae0844174850f03521b54125868707660ed4100830b16163f342f58571058e071c37f4b0b8a1614447e78baa935b0edc10882e90a1e14440fc81a90daa26b41258687053e0ec41508b63061630524d6c50f0a161444125829907623f3c5c8424b8a1614445ce8fbd160100067e981610002092a0d4c191035206940d38e0b006a15342a98b0a8dff26b45a4451d8d1a16ea000c00104b609a4137826d0a1e14446108b4916ae11b618e83b480030ba410880011bc90f962d181f48003064410886ff0df6373c37481a9034a069c000802b006a151428e854d0aae154c585824507ca098c0fa43e597fe2dd4606842908da0f92585cb0b1891092e0b08fd30422092a4dfc1a5162e069a125c2e9137e2c5c0d286d70dfa0ef4162825b04952c5e2ab8b3b0a9a2ccc2ac8b31005600d45738fdd162d092e286851104960b124dfc2e90a1a14440d386d70dfa0ef4162825b049709bc7e341619fa608441748495092e12642438fdb02c226fc36a86df0d0e1a34125823f047a2cd45958553050e3f0c58f8fcd1c122cda7e1c287047a143c2888fd5162601547ec8b371f962ccc7e18eb29fb3015413d8fd69fab0a1c610c50d0a22035a125c161059a0ba47e98161137e1b7c3468fdb04222de45968bfb049630d42a98db696f3143c2888fd5076905867ed8fd31f5e0844174850d0a222c9c6088b7904a22fd40b086d50d0e1ba461085ef183a146c5a7808d01b6017c0278bd704ea3f5a610cc21183a0a9c1558bd704e62d3a610c25b0b46146c0fa8b4f00060a947eb8bd696f33f6c6088b271fa6084417482451836154c0d386d50d0e2de412d829f05320a845a78bd7183a01547eb4c0f80b600925bcc2e91836154c0d386d50e0a30442878511076a0ecc18583390682303c3b682d516f218141828c2098ab0ce41b54c418a1e14446208c5512e20dfc4b64c55872e0df45104c418a1e14445088969070a283260ac05503892e1e1c48a1682c3064424a84970932121c0d481a51c16305401a8c21085205845bc49bf832208440d481a5034e00ac01a854d0aae154c7ec8b0b04962cc45738b171fba2cea4acc9bf12b20e144e24b0b96162e1c62a8c411fbb11b42004fdb877227227eccc4904962cca7ebc57703913f567dc83b29eb3143c2888f589fa73ebc285851103162e3a7e8c50b0a2206245c74fcf864e06227e6c50d0a1e16c42c085ea9f97143428785b10af617aa7e4c0951b753f1e06b8b129f8b143c2888fc386160ed27e0c15309ea05a27dfc50b0a223ef60a781889f771d847944fb989be13747dc4f29894a3ca27dcc2db06a526b6286851112aa030c4d64faf9f5e3ede285851103151b9e2c7871f0dcd3ed602b80d29f67142c28881889f5f2c6c1208fae9f6316046f44faf972a137c26e82f917360d4c19f89c29f5b00c40d243118a1a1444188425f84b61434288825f04d630245b18311812a017c06d430f862212041874fab898a131c03f4fa9812a0a6c1054fa78ae6153475b8fa5806236aa6f3c0551bcd3e8e151820a9bcf15d413382c71bce07227d0c60705c51006200855f00820f8a20ec4a7083937de2a38df69f3f0824107809104b13e761208045016d3e6e1218f829abb0b9c1844c8b801e00740574c77991607a40f181ed18ed322e6ae81eb03be322a6aecd5d18f53e6600680b09f2f16c479b4f959f2a08841198d6a9f2b33b410d8cde8e2b005c00c87149f27159c0dc4ef3894a3bca7c8c6ad0ed53e3e14e81d29e8b12947a24f8d814203aa7c5c56b036d3e2602281b49f0f16c41044d5d83ca35727c2c01b02393e0e2b381b68cc7010c08e417f82ba0d3c1a5866302fd3e0621984c91c853dfe023808d01613df604880b09ef701240268470862b064c0cb83149dd71b3c3a186cd0a12030c1f387550997132c2184dad8d96028427d8eea81e712e427e80f30c0e36b47bcc6290ad211c2079c46f1c7e03cc02581149eef136426d83509eeb178433b86750916190426c847108de15a47234f73801202c22c2c4bb0b093dc6021804708e13dbe38a86769ea3) (q (ReplayFast.packedGroup 6 0x9250dcbbb15f607ac60b4a199fa2079c0f48b06942f016c03c49ad865a07124acc5ed12b20ac44d2c57d03ad256602d8057056122b60e384df09ba0dc47a683710a1614441d988ad064e06244af48ad8a22263c456839114fd22b62878aac8ef714444738989115a03fc5b5471781862d021d9c50f0a222cc41d9846d04d709ac4c843b39662143c288897914c20e3e1c88a4e85af1444287827384f60ec212fc60501da0b5a11fc57d00b6075a0fac59f03e9071e000850f0a22071c13d8273047e074c0e8825f0afa016c1da8af6847f08fc17c827304f6071c000850f0a220ed426f84dd069e0e3c5ef81e304d209746198c391f962fea1c7c50f0a2209947ab8f5917b60cec52b425f84da2d5c12f427384f608fc0e3800104e6137c26e84d5090e0be4181830108de0e3c1a7895917be30ec5bf81e103c62c046198401185e1194514438f8a1e14441da42738a1e14440e981d10afa016c17c83b509be13741a7895915ed08fe0e382b5000209cc1c783b306521dec0ed823f077a143c28587168ef700040e382b507660ca41c7887304e6143c2858bed0ef60ef438bca1b144219ec50e43b38002071c15a838f04e6084428785110766076c5f683b517be0edc38b477b84de098c5a489ad17a91c5e17484df09ba2f7c136895906720d3c1b582fd05f61c5c5f88b711b9e155c01a81aa876700040e3838f1766143c28883b514321dea1c7c38f03a607442be805b07662f1c291c1ed15e50ece0f481e70a450e3e18e8955009e2f040f481e718660ecc58041cb806206aa0e3c00109be13742878511038e0e3c1da8c11142e013c1a782f904e630740e589a5163e0c421c7c327038e092e7d98b96838f00042878511038e17d412583b504f70ca40e2c50f0a1609ec0e28ae30cfe2b7213dc50f0a162ab4553867b1555092e285851104960c9c4aa818d009e2e72125c5110a1a035c26f84dd16ae092c027827b069e2d745a482f903be2d12125cc3317be0794125427b871e31020e3c5110a1a035c0e38b630a1e09ec58583b484f730e41dc838f0621071e13d8fb7038e25c61dc8b9c84f714342878a1f155a174c54f41c78a22143406b850f076a0ca418e8b41172209ec5a6404f8a1e14440278971038e0c425abc58103a52d36287850b146628bc33d8a3096770dbc053871b8d421c6a4d6c09513592c5e02f81d095ef2c040f68c3294330edc1328310942f304426f84dd17ea0d4419e8971942e013e0278970942f143c288831113020e645404a1190e62f5c57d81dd177521ce43981db03c22bca439caf703ce2eca188c50f0a222884188895513490e5650c80c310e50e3e2888a1107060e3c1cc8395130225544bc4a118a1e14445088991009e0dec4aa897e942314342878381018e2a824d2c9a512da0dfc4b449a5870a0e5c50649718a1e14444b88a17070a25aa4b8c50f0a220ddc1bc897092b3143c2888f5912e22e1c508495589be137471a48fb805e059c4ac46ff80b60752291c1d303a215f402d8b068a3f016c0e843b380b615f40ea427384e609447e58fcd048909ce286850f0bda372c122c24504e62ecc0f48be484e7078c0ed8bc6848b2eec60b81df17ad08fe5d98269179d069e06f82ca8003069c26f84dd00020dc47a685228003069c37f821105d200047db8b9d171e0a4c143828d16822e541398b908003069c47d86ff0002026c2878511049e07e411f8319076108fe58b89c8834f272447d86ff0002026c174823f049e091458b8511034e147c4aa837d13490916287851106820eca11fc23f16f2137c26e83510a46058211fcfb7047e272437f800104220ba4286850f171e2e9c7d685530dbe1c7c1228bab0b623f2c2f58ba30ae207142c6424585d23eb436f868d174e154c70441cb839609b412241cb8396304247dc9c91f6e23ea598c51116622cce1c2837f06f225da598c50f0a222cc452b837712fd2cc6287851106e60df44c24b1f92e20df45084b17877a3042587c50b0a223f3a573cf5f014d23ee47d8b9a93970ed44e2c1f906a523ee174821100021bfc5c78fad0dba1a5c36d87810daa1c14018850d0a2227141828baf0aae181447d835b05b20b5430980050616192419a813b029a2bbc03980e301ba2e5c5a082cd01ad27165b5816711f51bfe26f84dd0a1e142c28886ff13920be41a9834f047607e41da8327031227061de8b9692bf2e5c1db8b9c92b700642a149598d42029a37fc9c90dfe0d6c47dc50f0a161d7e47d867f11fd1bfe287850b138219fc4e245238a1e14444ac850f0a22147c4ad83911395147e287851106ee0de44af446d872e0e2c4c043118a1e1444509896d07222882161c50b13b509e60298fd684d70e24540424584b609f413c8b4f06222f5a0e5c25b04de09a45ab831117bd071e1c6838f132106462c081d482c3142c288818b1739013e287851107060e041ba898480033ebc0b082b50002013c12c85ef166d013e7d78fd302c2000402782e9042200ac0d286d50d0e1ba436b86fd03221b6c38c850d0a2202446f2825b038e0aec07080d716c631546dd41c78422058402782e91fa600ac0d286d70dfa0ef416541c58a1e142c33e81a98d022b820d3c50f0a220e0c1c0895e83230ad40c8821104a2093c0d381a9038e17bc287851117da014c0e281c90616147c0f98339067a) (ReplayFast.packedGroup 6 0x31dc6518d7103ba3622243c4bd08e10ece263845d078618ec097c12f09410cf67a2816e8623208c40e83c910510b5e2e685890c010b0e27e847085230e8c76b427d84fa2784060886884fb031c061886484f702542d88fa2838b002400980b282c305841138235183505865dd822f17950006027800101b627bc0e2850b0a22062c0b042458bba175c2a141c58332000406d89ef009e071417c830104f606e4294852d0ace09147df8b97045e2e9a122c49909be03dc00080db13de013c13e8091048909f626f84dd092a1264012820d04160d3c485829f00cd09ee00080db13de013c0228245935a2e5c1168b1a838b000406d89ef09be137417c8353038a0a4413d83b2838b137417c84df06a60b5a027c001009e071414380db13de3edc5ca822104f907162fe81c50002036c4f7804f186a0b0c11a86e3048a2f02148c4df09ba2fec1a886e304422cb213ecb950446086c18841c581b6143c28681c5154214444c8827d009e22247db833c838b09f4027829106e2137c26e81c5092e0ecc1a785110a16036c4c584d5090e0bec17e846f0be20cb433d898c8be3142c28885f0892f0dc406d84970a16126428884d5090e0c9419382fb05fa11bc2f8c1890ef507161b8804f01b6142c1c885f112aa29ec19481c48be30e5c1b8850d09be13741d98a5b06a20a2c144887b018619ac5b1429185220a143358c08867b1c5c1448b9486232e3c58d8961174d09f626f84dd06e207bc1a880db07660ca426f84dd06e207bc1a8850f0a160cf45408a7b038b19ec53e404f89be137413e81c506e20d4402741c584fa000426f84dd092a125c24c8487062207141a88bfb04421b8c59545b78fca1fa42a1431181b600044f742c38b6e2cb213ec1c500023edc1618f971842036c5ce8bab168209f418842c39f6e000406d89ef038a137c26e8959069e0b7c16185ab0416007c2f885fb137e16ac0ce8495092e37642b385870a850b0e00080db13de0be416149598002036c4f7804f04122cb42d585b7847230d21dac0c5132d0b0e4af8b1d046a2cd20e2c1c50a1e144419483b4851b2e9c11a8b8e84e7067c0ce8352849716dc2a14161972e089c5c740db8586058406d827300020b3c1228fb717222e3c0ef85ff1745091626f84dd05f20d3c143835282c3036c0008273059e137c26e828d050a0d4206dc2c3038a0cb412581c506520cb412281611f66036c4ac45238a46286a485c4df09ba143c288834f06a60c744e0416184e6058400084df09ba011417c81b9069e0d4c29480910532082a122c161000207141618245047e284419685990101091624b84870caa0c0c12242738a22143c13983b9135a2e72371c90b186a1b8c5fd821b178225860228f929217088c11a8bfb1782024410680450a5206e2103c091040d08fe2b081cb808a06e20b0c1cb0002143c2888161064e242c4aa823f12c2259c1bb89ec92c30e141bc8960847f08fc0b083270a1614440c489bf963608cc5c7490b8a1614440c68b9c82c308fc0e5800109be13742888161069e0bec7db8b1b171e2dac5ce823302ce242a0b0c1cb02c108fe0e584df09ba0be41a7827b02c30ecc0b041cb83960ba4287850b0a2208fc17c8301060626fc5898b4116a62cfc5b38189005e059c076860502760c9c08283b10d5e0ce438282d8937f08fc17c84df09ba143c288827b076a0ec414f8352847f072c11f8fb7168108fe0e5823f0a1a1444439c29301ad08fe174850f0a222c1c11f8b1b16262c9c58e8b0f10e60ed41d889bf04b60a7c15583390daa2c8c59b86e90b4607ca11fcb0715e608fc5cb8b4f1f7e2bec5858a1b03ba2f5c577c2a514330c742be81d2847f000450c823f13452bae30282d8847f07a40f381db16ba2bac11f8b4894330dc458581e710e6286406d8aee90e7143c2888fbf161e21cc15283b4961700044d14af38a1e14445c78b4517762c3c1da83b104b60a7c15582a506722edc5e78bb30eba1bb42bf8fbf15e621cc13c4b07960e2c9c1138b1c960f08cc1168bba8397072c4d6c50b0a2226b40c44b01940619fc503423f863a08fa161c50f058619fc4ef4af782ae3a4a50ec56112e1270614c83b492e300fc0dc495f846608e45e5490b91c20df4482451b921e19f448541cb83962eac2fb89c083972c6c00081cb045a088428d8b9683972c6c00084d5090e27040e58dd117420c041818b6b08de2ebc0b384651211072e00081cb0a372e54167828712e1072e5c7803105d2137c26e850f0a2207bc28d86ed1b9e3eb40d5854d0aae154c5d18baf174e17ec4af8b9705fa0dc450c83530761071e2ab81ca8003071c166800092b707f40fd8a1d12b6075a291c523160e079c5e3452383d2148a510c58103ad22b60178e0e81b72e3c0ed81e9172208fc5d140018002036c45681c50a1e144419483b11739286650c831d173928665c881db171d000606d88ad0a1e14440008a211821000606d88ad038e000426e84970a1e144450c819b1f660c9c0a783b115ee2c042be81e703ae2f0400c805f035e0be4181860b0a8607f42eb82b295cf2b9c0d54a1981b622b428785111432288658783b0943300045ef81e11f7e2c0206dc4dd09be071c0fc83531f72000417c824f04a23edc4d68a19172e036c4accaef03ce2e3a06dc0db12b128661228f331432286a50ec535039e)))) (q (q (ReplayFast.packedGroup 6 0x1ac44548439086233a1f1c55f07c518562328a46863f11941e88ded0c290196246831f00c701940eb80630941341606281c11a0934ae26f88349a5328c45178681143d0bd6009800b00f90bce69482f305ea0bac69b4d299a520bb417b8d749a5334a41778d2a9da7004c00580789d9f0d6c4f54ecd9f2a08e41118cd69d87004c00581d503f606e275ec4eb030505ce063812702e5394e25a8e52987318b43aa474b8e96083a345c73d01b2054c61c410781da119430281070d16185a082c0ed02093ae62b48ee282c7005400d80d481e303c40b1494589e213cc27a89448a07054c2814eab8b523aa60dd8561080d039e7c880e69d332cb412a81b49d2700fc739c561037539b6230845b023939ae210825482eb055c093838902e92d161838b449cd3053c03c4e5580ae01ec708c00b01a9383e7088e0e812f025c7934473897e11ca725c5b30419391625f85011ef23902314c62b090e18a2053c02f02ce029a71ac303160d38ae02a82670391387e0b389069c23089c11a823319e9383e707822f04723362707cd73045a337a705c5831e2138263198316841316cc10447598a0a13cc3ac4433881203142198e059d0a39d26f5c45b08be18aa6f3c631180513463218678890313340ba443782e605c423f8481099e134421b8e550cd93796095818503012d9e32f86708b3719442ae8b670b3516d62da820a9bb303fc7aa4dcb82ae0ddc0b84db3954a19fc56d4c358e7a0364624498b85823caa4c2c6cf186a1d0c23c84348f23187c25e87908f9b26143e6420f894e262a05cc32305320d0405c8e11041d36467378e6c92b7066c4ad475b89561d6a6c4c2ff0c0f181c3154d7f99463eea535c37d070a29aa5fdc0c317f610ca6b1c39f14bd358632f8ef885070a0c367483b8cfe20ea68aca970cfe2aea687caab0cfe2b8a67bc5e11df1273612a8b2d049d217e42f806d139914962928612997f12f47204cb380e23aa2651c73d01b2030c0b9817108fe3ae25cec0c11739293e2468324871b0e345274c8f87022852643c45d1e5d31de15f80e698ab39cc2228a9e8a1b0afc16089a28817143420543db87b611c2626c0c7112d31260618eed08fe10d2619c157186531060b882811cd21b3a61dc4f31c8530e620480c31de130d636780d90e861d847c04c3381823c8a617c35f13dd11ae07f846a985b003c010811488ef11bc23b84bb1bb910f621e86728df31be43b54c2180920472505c37d14150db6382836c9397136c4e58e5c983b11c475e846e95f70e6c57d4c1b85a2392a60bc12706fa05ca4c2c3851309104616d8410982b054c07e8f5484f3078413c4c11833e06741a543f587ce0fd21d1c3a31b79303602f81d6981319c43b78e329807049c1c98e6a97ff15942b18e3e8d13049c1c9872103821a225fdc7470da605b25fac4d917e319cc33885e1075d2fb62c2830507a92fa62048ee485bb187416e4be580ae00925efc123024e231a13bc0a107921b1a0fbc27703ed2f6e4a68943079225225c3ca85170e2a1a5ebc4231e011496292877e97ab289c061887696f32de40b84a0b8702282a1ecc62507b211da5e7c54d03552f2e2ac81aa88230e6c7b2409381261042233c3c908ce38b25e3cf7101612f061ec84dc97770e041be8a0e976f0d8c49745af89da16bc2084bb385821bd2370c4710dc211ba5b8c1f91eed0e3e1cb838e88cf2dc42334baf8792119e25484f708cd2e8e061840917452eae2b283dc9183030c4604ba78afe1a725d1ca1b02e52e862da8410973b0aec0734b9b88123b0a5cbc3a31e592e5625c8e1e972303e41614b8f89723dc459b4b8787922a325bfc64307523d225bccc9701cd2dd6321867096e31d0c3a74b6b808a2c1a5b3c5271e152d8e296853d0c512d762c181d696a714d429e8647138122de02b80d0908722dc0378842969f013477b4b4d8bde19c207dc0fb000d2d261808b45809206ea5a0c39f151d2cfe0e881d300c6160a59bc4b91c3e3af41614b358b560832599c199033a093a598c3fd1d552cb62b381ba9657030c2184b2780ae01e2591c56b048e072a58fcdeb06d12c7619182e6963708f45854b138c8619da587c5d3018a3da2585c09101652c1e2b581ba95f707e41594af387ce296a550c1f9055d2a06531806d10f90fa61f4858694fb0d2c18d82ae94af03040b8498586fa0ddc52b47cd96661f344c24a5b8812030c0b68a1b9da610c2508c35706b227924f6cd7304363652308ca3d0c222a924f0cd0f043634524e0c3c308ba12824dfccf708ca32fa4bfcd6f046a368a3e6c37712fd1f2e3e587cd00491f063e187c1004926b671583f293231f5c3ec8024931b0e846904927874236ca1bcc37906e6249a4c5c4f71e9d25fe1b9837912fd259e0f18de692bf04947a34959894e3a62236c37f08d925562788ef29217049c7924889896e3b3a43dc5811f1d21a60488f9c90cb00fc0da47e5826a3b9a1e9c03307a51dee25284f11de90b0e25c82c2837b0c1c0de476f85be391238bcdc908a210fa21ec6410c7a391c7198674885f0f9c217409789da025c21e46e382ba05ea2f8c4091d99137e40986811071137625c84fd1c7d135626a8c8703ca07ac6b144d5996636440ee8d7e892b31dc24a876f1ac2079c6474499834208d47ca4343868613b224bc0a1198104be321812e892b) (q (ReplayFast.packedGroup 6 0xd52096c12d00f91436092878688f713d40a98efb0e4110d67b1874086eb02845bc42cf8c4604520b9c019004604e44e0416d80da0f9c06280e91d0a10d20adc16d0ec211ec72141479346056c1ba814702e60b3c4f7863701062dfc50189e712ca3bbc36686bb0a1a22f41968a108a1b09f443642cf82b60dd431b8147052227aa0b9c15b059e0cb40b942cf82b60dd40a386370522219a0b9c15b06ea051c0b98b7f0c6e0a440c38bf51b8d05ce0ad83750c6e020c0a3c15b06ea18dc0b9866f028e0cb44f782cf1db23b3c48642cf8fba1f7c26086371d12136477c8bf10bb2175471d86550b2a30220a3c15b06ea05cc33784c10a1a0cbc16784c1050618dc4d181471b8e06140a783af117617cc5b34147865e0b3c4d184c1050618dc28784d709b23be42ec85df028e17cc45dc6551f1612520a3c4c1028e04b42288f108cdf056c337837482e70dd40ad81730cdf0ca41cf886682e7056c0b984c7117a268c0b9815b097a1314337486b879238a2337ca0313ce27d450084f1196505ce0b989e28507143c5ab8f4f167d05ce0ad83750c6e268c337837110d62d9c1d289ef0b9a0adc2ef89e712ca27f40e080c7050605ca435c15b06ea27bc4f5886b14221f743ef8ee690d7279c3ee87df02b60dd4772860d10ce0cb431188bd1402389c486486793d628444f7466f86ea056c286c9ef0c6e19cc32d8f4511161f7c3ee85e71c6619543108e0487bf0a9c5ab404b80960f7a1bac9ef06ea056c58089a3121a27d422789f909f619bc45e8071096a344c500844910da27f428680a11f1a38a435483c70d763a44161466f865a0d8c4f2451b824a394a277c153095637621bac451160109f62588275824a39fa0bac7130da205d20adc15b1f010826388830e82b724341048dbf02b6268c19a8e5b089e114422484ef13fa09d44ff89f313ee21ac2538e9c84eb27d450089f910da12cc74e4209921a27bc6a5815b066a27bc104818512ca28140a989a313ce18c434489e3172e3b3a138c51b13dd082650389ee82b727bc6a58a070c862dfc10489a313c60adc0ad831d0756259413882cf0892035c13e8d1104ea346a138ca07073e056c1d5896513462dfc4f182b70c8619bc2ef89fd018e3de406b8271064e3812138c1871a0d056e4d18a0716fe278c15b8b130bbe056c4b2838101ae0b3c13e8d1682b7190c339845109d62c4c2ef89a316fe278c15b8209073e04d40c182cf02b639547d88337064a09c417c88bb1ada0dd44334a07940e19f45024d3780da34da7c0cd4b13dd381650889ea96032c044f74d4f830e36fa6a5ca030d0228126a4c2bb018a351e1f38e049a8b1864719474b80da1d2a69cc1011e5239240a0448182a6120268fc2bb1993174c2194c6f88462cc25aec16b019112862af8ee2864312841908b5c820f15440834b23863a2d5a30bc211059d00b61118f810b72084469c802d07de2c8c6a48cc9008a08bc6a28617036a0c0468f4617806e185a1e8c03707a12c8e7c08d390f0308446e8402d9f0234e42dc8211005a352c11f8cc8805b3e0469c8211005a1c960248301036900b67c98c6f1f0234e41088dd11a920fc40168f970b72347c66486179ba235242a88045164606d46a782e908ca0f4439287810c2e181417c8d469f2f08bc6a24f939f0234e4108803f0b723e4c6644f9580b2051c03c4f9385ea02ba7c0c5b91f1d2bae0768aea99933e04664822319a53e4669c82231a853e3e11a821b1a99251e24d8654909f213c04f80a3128d3e0611c82211a993de633885e1059d213e44880a5109d3dc610880b48213119401b80ed0c0a0bc4084478b88ca00dc30282f10f153d1e7a3820e8fcb1f9427589a89ebf063c0c5812b1da13d661be876881cb01b40724f5787ce10d27a7c4e31df139e631b8e789dcb18dc77286549e9b0e84711446981fe11a27a3c7490e7a38b27a2c6371dad380e27e84b90c4613747918e0288d713e42354f1981421a2c3538f189e5f0e847684f2d802602c20b4c4f901fe05a2795c4fb01421d12793c6371db1399e733846e9d0f0af47434f2581820e640b84c9781f2398a52bca57192e2e72361c68b0d85295e1c08a569e47157c32a4b458ad62d12785c15d0cbe0e941a84ba3870a048c5d14e0588123814218449d875a033c33c84e709d6110424e81829e0336fc0a58b949def3d7477ac24f13dd074602f829b03a1344e07f80710e952b9e1b88f491dae25a2047c08f0161282e0cf819d06a91bd637a89c292ef117c172496b999603746384969941625ac4bb837512d125ae1b9837b12d504be287812e825b04b402e4a0b86ee282a049c09309d9154e11b855315cd284e1128d648c231844555427584ea344a506ca1312da0e245064eed8bbe3be2773c6371dda17542ec8ee684130e7c1048f870ce13bce2fa8ee49de3131c31b812b0a22061472d84d709b2136c2508ef9087e05ea776c5f31dc921ce0bc88729d6304ac0c286e29bcb0f9c25b84830d22394a649c6310d1112061f38eb0887314243a087470eaa1b4c240415b830a130c09a850b0c860eac3f28de502b61394250843919253b9e71d86549dcb179c32d8ef89bdb130431b86549aeb17142a14d3782021d2a617c18f02f9233e1ad8c2e911718dc33b485f853615f46f4424b88ba117c27084e30495210e421885f00e2) (ReplayFast.packedGroup 6 0x1efe06e80e316962e4c3df8bf2829305245c947c180761174230808d17c9052622d84610292045a33dc29f1792088c5da429f846a086c602422b853e21b210cc2190472088c673421999ea08846ca4213842608a411882171ad5084e10c8cdf042633b210cc2190456335a068c22904622f2200fcddd168a38fa00cc019003e03420d4c64903521ecc33d8aa68f7f05e4439844903151ef62538e588f6f03e410747b595561ece0d4867f0cfa2b723d8ca4b0cfa29323d6ca9707922a921a2c67d12a50d0e1a283428f5726fc67847a982ba3c6a3d1cbd5018231321eec3dd1e123c8a36cc6d9035510ee046843b00be2fea032c49f00c91e864b48a0c8aa700c42a9479f812a22da084c55502111e7627b87dc827f12d409f479989e63c52234c4ab08d107d610c81f4854f0a9c59142f185e22baa235c4ab08d50f462aa83d08f2300fc71a4755848e08fa391c24d12c1026604c8ba08b6b02642da45e98a021e422dbc29b1bd214c47d4454b8022364229cc65f181114d61cd8a7c89ff13dc762449d89fa2e3a1c7c385071d126e27a8990892f383c1edc259028d0f4e01d86ea87770eec6ff43c18b3e37e21d9c54b082a0f4c39185be85530aa47d841f584c2022c0fa43818a020f6a18fc555063d0dd61518fc880f717a409583ad019e12740c1849b1d7d004603d864909be0042090c0c7070205c2008c07b02421f5468785390a7a14d42968375106a204c3de84b707661ff4008882706c6278c3f685b708220d943ef40118c920f0400843b382a60f041be8f591eaa2e444134375906a209403d81210faa343c261815308ba0f0c4098c2d0f522e5c097844f01862eec3f4882105760dd2182c4a908aa14141f389648243048441a83b300f619241e08497002312e416184dd060a004224bc825089e11443de87a90faa209c410881b14220f9c1e487548903127c76c43b38fb2144403d86490256343c1d9848109863a545a944818766048403d8837101d0ece3ec8d0f02420e947118834860f18c40928752822b38fc18384708047383c4d1401187820044011811516c611d20adcf5f1a41048603d864909bd01ee03d87cb1026344428588390f9220940ad8a5b0766048424084970f6220342288b7f10061f8c3ed83e7096a031c0388e8e892f120441c8d1102b6209428583b3073e1efc228881d121a1eaa240c8391a22056c412850b0766114422787a90f7a20844f3881a82b720e4688807b0f9220940ad87f108a21fcc24b87ff0c6e2b9c5b38b97138217343f0812109021f0a24bc44f0fea11443f9879f070a030c5cd87470da61f0c188c15302e1056e68888250faa36c436787430f52114422788211736206a03dc15b106a20e43e488250022008c2608a0109fe061416781170f3201ec3ce84c114021f244128011003e0064227845101621f041888f271d42201c3e280d50fc603fc0628cb686230f0441183110fde125a3cec7bf1e4e1ec203dc4c1140206143cc82cf00f61eb43db844f08a213e43da87b301420f242538a111c5101ee16784c1140201ec2278d1680f7130450087990022008c16781170782007c03d87f7089e114407f80b10fea3d9c3f9407b898228043cc81250c660b3c2828011003e00642278451016201ec3ce881f15ca20523cec1250c66141422a84ab1ca21adc3a983e710351e66167879f11321e643ce87a3024a11443ad87a089ff13fc41c47c58f8a028440244ff8f92202c2608a01104a321c3fe87bd089e11446e381251b7e208440d84ff0eb6209a27fc4ff09fa1eb468bc4510f81344641a815b90721f243d48d111a2e1734412815b0fb1345e4058d611051344641c88291e4e343e3e4880a9a0f0aec2194c878256007c00c8c8682b7056c3ea4c878eae03543714c83831e37f2148c637052120a6409867f10791fbe07e88290fdd26162e68f5682b713d40a980c3130a30d40ad48378cfa20da616c67d107906f616181bd09b92fee15480d494231ef4036881a90530f0407c80ff142220a25d7c1471603126476649919df63c4a3e5c0110046007c00c89908f932c0440947c7814233423e0c0110046007c00c87c10f961e743e487c7024a12ac729806d07921af45d1c73107e91e8e22787a296030d6c3ea42cf8782004401182c3059e137252dc63b1381284625e862308e9281e25f8470940b14440ae8c869383142c26089c094073e3c7c84a018c76144409a89c093ff054c6d68f1293fb16ac7d440e781ce390a0d4c1a91a1e2b7a0d4c1a9155922be2e388ae93f3158c2a149f78ad6362245bc179053e22da4fac0df18b127ce71a865493d702347b98f6c823b04740048e109357015c17a80d4917f0f9c1e4840907ea3a2c21844198e761062363c155096a0f2405080ff0d8d22ce45f88b300da26aa45fc06b00de22fa09bc137190601e2292c46b08d2155429249278c462e523abc12b124d1d5627c84b51d6a11a2334ceeb0eaa133478b447d89f6054c283840914b63c5c5fd847d0d9619a43ab46c382a61b0c73149e787ce2e8a4f2c38509dd278e1c084ee935b0eac58949658ea61d245d7490d81860f9c0918ee11ca522f66dc8e5291770ee45bc486d82f2035a433cdf11c151f7625383c907ce26b2390c00f185a2cda337c0a10c6636bc09383970d961b3436287111f820bb4189434d869a))) (q (ReplayFast.packedGroup 6 0x1cc602802917e608bc01a802b176a0be45fb84e309ca0d4c1818c0b028e045c0768bf9035e000c0cc8af900ea300408d835b139207845e9857d054e092a08dc02b176a01140848c6f17f9045e2a7802b176a116c1788a8d0e16119434685bf17fa104c5a740ed876e0cec53f407595f200a45f9802b176a16240f687b504a6273a039c00300561c8c5da4053963e1db2028c02917e6000c0158bb50e463014117854f006a0ba422d810906de2ff438e8b4f0d1a104c2df400380522fcc590822d006a00ac5da8003001206b401f89a313de2be40f681e1076e30045e98bf9063a2692001c45b08c2000c08b8b2116e6059c01a802b176a116c17c830317ee302c0848bfd1bb60ffc22d802b176a2dcc5908167006a0be45fb8303181604245fe8b4f082618140768197005e000c0148bf3045a0ba457c80e3015a1a7434c870705b20cec5fc80511bae2e4a028c02917e62c8457c80e316960144043879b0d09000e0148bf3164208b401a82e900562ed427284e30926121409d805316e600bc0b382f906060c9c5fb8353181603b408286050d5e1acc382869f0d2a0b64703833b16962fe43f18af902a2038c0bc80a7075e000c152807303c22f4a029c02b176a0c0401ac46108be138c272803502920d4a01ac02917e6117c23082e517ee014c5fc83b7067601d401a8af900562ed40228e731802094c3da8a7480eb11840158bb508b63084590845f08c20b945fb805317f20cec5b9816705da2462029c45f08c20b945fb802917e600ac5da807500a62c8418e8bd3023600fc0248af916e607840b382ed11dd046e014802b1d322ed2029cbf7006a2be40158bb51ea23014022830b00522fcc739831d18022f4c0f685470f6a014c2ba86e71d6501d622f846105ca2fdc08d845f08c20b945fb8075164200d40158bb5008a39cc57c802b176a30043da8a3f04a7116c2478485080e108c5a74035823600ac5da845b0f2200d42d48c0b16e618545fe4075805200ac5da809b00ea2be401f8e9880eb026c22f846105ca2fdc014802b176a01d45e9811b04a601244e6872484a700a45f9822d01362dcc0b3890311de27340f68009134a30020e4c45b08c2308203ac02700522fcc071809b08be11841728bf7023600a45f981e100562ed422d825300ea2d3c7358e7a80eb30042ba802917e607840298bfd07e201d43498b930d0e0722129c02b176a116c2b082530fd22d245fe89b70fc2302a129c02b0b522ed2014c02b176a1394271845f08c200a417c82e502930b8c06ac31906a100a60158bb50052091c59080d515f213942718bf706a605241808b7302ce24bc19d8bf90f7e21420a4c02b176a00a45fb811b09c613941a98249180a091c59084e109ae16a45fe842b082a28dc51d84d709c216a4215835b1235046e0158bb505da0bbc5b98b45181500a60158bb50dca302c014802b0e4a2ed2014c02b176a2dcc6e88bfd0052300411f8e4d16420be45fb810782ce0422014cb7300562ed46e88bfd08ca035457c8029091e12142c483f1080e046c09d81491642011439181b5180a0ba417c810717ed052622d89f109c2135c04d8149155e17f42154149814a250208dc48f090a03542c4840715f2116c42140d580562ed401f84e509c6116c71a8c0b006a2dcc06a88651ba20be45fe8bf706a6119408488cf151903560158bb5006a2dcc01f8e351816116c1238b2102ce25342328bfd07fe376a01ac03f08b61184180814d023500ae015814916e500ae5c980d5006a094c600854d0056053c14b808107de0a7c5e981df0aea3adc3ee429f8056053c040829f09ca124c16684510a3e063418e8182852f00ac0a780d5169600d41298c01053e06845f9824f03d200ec3ee86d50d0e0a3c50b8bd2851f15d471540d5806a094c600802b053e06845c9814f01aa2fcc0f487dd0dbe1c7c127803b0f823b6c0cd83ef08762f4a06ac02b029e0a7c02b82531802084476980811d4a0fbc59080d5052e0a3c6038bd303be3e9a06ac44701a910ee2a681df0b1d0526015803d0291094e01584050fc60202015c25317e617fc600825317e600ac2fb8c0680572be4015854d03d61f7436f871f0ae61522129caf9056a094c2b48c010be62be415a82530ad2300460387df01c21fbc5a5425395f200ac0f387dd0dba1a5c15a829f03421f2c5a5843b04a61fc42f787ee88772be40f3802b0fba1b7434b87cb169610ec60085f30fdf300457c87ef180d10ee0f3802b0fba1b7434b87cb16961b7c38f854d0875163e2ba858e8fe30a7c10881a11642094c2f78fa7180d15a614f81a10f6a15a4129443b8b1e15d42b98bd30876301a3f7c02b03ce1f7436b86fd0daa1a1c14f821104f20eec5e98aef17f11f7e01581e70fba1b5c37e86d50d0e0a7c108827917a615f4163825b04de37a45a5427984d209e22b4c45b07de0fc45fe84211755152622f845b0b1e16342a483f10c92302c5fe85690c4d1f7614f82111b5606942ab854d05d2302c3f48c008fb315ec3ee47b588b61f620d4c1a90f690a7e0a387df0bfa0a7a3f4c45f08b638e23f1c14f17251f7e3ef8bf28fc311945b947df844e051a3e1c3191f41072671581c90f862d2a3eec45f08ba156c78f47db849e051a3ecc3ef07e22f5c5fe47cb80a2038403a47c984a6051a3e2c0431cd91f0e0bc825b075d) (q (ReplayFast.packedGroup 6 0x140018375067200c41548b6f03b6069436d871901720edc1b540b985d203240288b6d006208a41548b6f03b6069436f871f000a000c0ce82b504f6026c1ba82590fb22e0c2a6857508be116c5be811b0682149c184858d0c92189a028c05102ce0ef406480050006067415a827b01360dd412c87d90062084419c82a9017223cc0cac1db04a5046e0028003033a0ad413d80c90136096422f845d115d02e617480b91762069436d8719077a0da205cc2a9023501460648005000608b40b38195017201445a18b4703ce160414e86ff15d101460648031000a000c15a809b05d2021c06f8e070d3a373c028825902922ec42a98be680a306743ec8051052e160408dcbb103d22f8a028c2e9061201445d8831b10f502e60ca822d019200c400280030b62067415a809b05d2117c22e81bf1c0e1a7434f8dcf0e323eb45d885810292046c2a182590672158c1b48309076e02e45df41bf8b62067415a82e908be11745a18b47034a16040a4811b0db6150c12c83390e32158c1b48309076e02e45aa4195845a03240028003033a0ad404d8195000a000c0648031045a06740df82e903b6069436b86fd02f22d6c2a682e9077a1b620dfc22d056a026c5a18e070d3a15fc0ca8bc503c60a3a0cac7d907b505e606f8267058d046e2c0829d023636ea0a4c581053a3cf408dc01303a903260a48005000606742d8845f08ba08b40bc811b019209ec0d785430bb608ac5b440c9833a16c40ca80c882370a8418182f9033a16c40ca8167023623f40f18b5b04ce245a08dc167033a16c40ca82e906ea0ce40df811b189d06fe0b381bf0236309a0dfc167045a06fa0bcc22d02920a9c002800305420c0c17c82e917de2dbc5ec816702f20dd419c81bf86da0bc20bcc167045a05e419c802f17de2f645a382f11c0e1a84384417982ce00bc11682e9037e36ec5a3808501be245c47e82b71675052617c8005000606742d8819505d21394271849109260d3c1ba81bf064a08b40bc8bdd16de2f645a383b7005e059c19d81491c0d05e611684e309ca0d3c0bc81c7019105e65aa8c3102f2078c5d3828e838f059c0e38b5106760c3449041c784ca0edc0b3802f045a381c34f86a10e321c041b48e010676078c61341bf8b62067422f845d0b020a742a181af1f0d065622f845d0af615842a140c9967a03245c1417996fa22b45aa40c981be259a02acb85082a2e02028cbcf0356155c6274031806200bc5b64005800a085c0f782b5013617bc0e64005819201540028217011205e46158b7b17b2014401781670dda1bbc2bf86a104f2381c57e8b9916a2015c015417985f2032610b81ef056a026c3ed4055800a085c0448055076e071c017816702f230ac6118b9900a21bbc35080a71c0e038c5a880c915f905e60b3802f076e06fc10b81ef056a026c17481d9186e06545d4832306720be417e824f179a315c4828557061e1e243898b610da205e460b88e083b3059c01783b7042e02240f782b501360ba413180510dda1bbc6e786a1014e381c1608fad05f22efc1278b43054a24020e3c005042e02241748b7b1712014417c82fd0dda2db45c58dcf038d01560028217011207642be805516f62e245c1826300a21ba437d82c503d207c617c8b6c80ab085c04482e9005e1df40b380550672065402881f10dde308c3508e0716a20c741528b16832b117c23082aa80ab07bc17484e509c601540ca835305b6096c1318261162e2d820ecc4e5000a07bc17484e304ba0a7c19c835305b6065412d826304c2076402f8b60855730ac58e8c36853f059c174877d005e085c04481f11856308c02886ef0d42029c70380e316a22bf415286fe84bb00145bd81ef056a026c17c8ef683e3117c230831b05cd073612a8146800b0cfc27284e303de0b441a9805504ba2cf406f8217011200145b781cd03e21ba437d83bd0591097619f84e509c607bc168835300aa085c044800516de07340f88b690dd21bec02f825d076e2df418e829e84bb085c0f782b501360b240718aed00563bd20e6c25b04c609845c48fb11679015610b808905d2059c478805505720adc05381498e360da202ac217011207c40ca86ef058223ea002c4e309ca07bc1688353067e085c04482e904ba07c437786a1000a059c0ca80a7058223c2002c2e9042e0cfc044825d03e21bb4383857f000a0c3418586ef0d4a06fc27184e503de0b441a982b516fa01545c4827915da2da40a78dd7167a0ac40a4405585d20cfc12e8217011207c437687070afe0014185809b00aa038c06f8aed167a2da4064c14f1bad001616982d5000a14840e64055867e09740f886ef0d4a138c27281ef05a20d4c15a845f08ba0aac59e8055019205ac1d883af028e0ef412781af10021792155c4e309ca07bc1688353067e0aac438429f854a388214bc45f08ba3c82129c1e3178905261d780df00aa2d7208bc1af028d0426376870705e101d60d6814680e704ec593405184c60f9201ac0df00fa015c59e402b807e39a2001c02b176a00d418080028053119453c400380522fcc0398c05045e2dcc0158bb50006011401a84e509c6116c17c830317ee0d4c605811700ea01441ad8b930212053c5fe80790802016c6008bd30237078c47e405180ea00ac5da80350606302c17c8bf716e6116c552805101fe1f8c466407596e6) (ReplayFast.packedGroup 6 0x177c22040d181da187c32a405180a2034449e4107818a245a068c0d100a2197c082c35d14fd03b62af855d1c7d03460288a3c819313d4256405180a2197c05cca3906b6247a054c2b51b85029e7188f6e810f04ac0c2817c810b0124739407382961b8202bc24f1eba051a02ac2c11361014e1448b0080a3197c018404185822142018c357176d00be2308976804f0e8477f4005877a0ba401780270062010402981a50dae1bf40288005000601545c483bb0596069c5be80e3167a2bb43cf8b6880ab00bc0b388f280a7009c0288b6d005e014c27184910ce2116c4ef89c913ae19f407f89dd065a22e2029c02f11f9010601380d10bf20014001802701a216ac0288229042200bc0ce845f08ba123c24880410a86014c2c340418452009c0028003005e0844068804117862db422d856317a211942e289d1014a23e2029c5b71686037c43140418b56159421085ca804f08b40028003005e268c121802700a20ad43004035970a314c2328c3e804f009c2fc80c9005e010450e8211007e026c26b85f909c20324215802f00a223dc0b38b89170a2e042a8805300661dd46e983cf07de00d442e40278136135c2fc84e1019210ac017802715da2c0c5848167082a23da013c5f9019200bc013804180aa059c47e4027845a026c26b85f909c20324215802f00a223dc0b38b89170a009c5c0855100a5009e01380e30ee61ddc34686870d421c0c13c80a9058e2dbc043825b0afa37a459e402f800a000c116802f012a00bc02085f9032900be116804103c2076c15a809b09c2116c26b802f16da06545788bc9080210ac5e1841504b2387a017c22d0082078c0f0819300a2001400182f9060600bc5c18c4b184e313c0b385770c0a029a017c4d701361384064842b005e2bb45848b1102ce01ca017c09b09ae1384064842b007e28740178b851852314c0838c3e805f064c0178b8917022dec5c585770b3a0efc2a880530c0a37ca017c19d08ba1184017816700e6315c62282690aa2105402989130eee07ec35080251c0e015c5b240738326153c3e98949082a310c61285770b3a18146fa4041845a0214020845b00e6376c0648be307fe07b457a4073808202e45f3808516de00bc0288beb01360ba427084d717c210ac2a8841500a61dd43bb8dd30d621a843c18bef02ce0bfc70380ad120e2f645a380e3035a04140398af4817302140028003012b090c0a3408580822dbc017805117d60ba422d8bb1045207a40f38be315ea10045f0855903561b7c34680530bf22f9a029c59d082a16f2020c08501720144002800305d208b404a85270afa059c076802f09c6124402981d10a3e096c14c867900822d0c5df80df1c0e0edc34d404189260744272851f0532060c22f846103d22d6c6188e0702921a744ad8dcf008206ac2ac8c3c80a70c2c08d831b063a2ef40298bbe82370c2c0f4831b063a309c618805386760edc02940ed81da07a40f38b0481db2bc40f68bc4812b021405c8051012a1bfc0e9816701da0c7408d40ed876e05e40768bcc82f3079c58680ed84da244204ac085045a139404d80b900a2001400182b509c61244249829b053219e40c180ed03ae016c08d809502ce052204ac45f08c207e404a8d5c82932414487839711c1046e5df81e715fd03b600280030532014424884e30cf2021405c8e6101360ad404a8329045a059c1384095833a117c22e81fd13f20962042c0050006021405c805101da0c0c0b3822d033a117c22e81170a863b0c08d8b0d162202540fe8de9122e09bc574411b88ba118401f8c0e81db038c0b388508193116c1fe8dda810b02e402880050006116c2b8857d010a07b462582f90606309c62781970c0a08b40b380a70486374448484651879029e6278c470b3a153c2dd87d31be502162be80b900a200140018085161a2c14116816705f20c0c57e8b11032e181404a824316121f4c6fb409588b6374448484651605021629380b900a20014001819d08ba118401f805b03720094121809503f602146288b5f04de059c06f8848810b00140018527007e06e422e8461033a016c01281ff03f61de404a808505f20c745a880ed16a9021600280030a4e00fc0dc845d08c2067402d802503f615f405c805101be0214625826f02ce2122042c0050006149c01f81b908ba11840ce805b004a07fc0fd8779010a084405c805106160ba417c830301be029c34e86a30e0e1a343b88c2b04be315a05cc051000a000c0ce82e908ba11845c480b903420324293857d170607b40f88aed06062dec01f805b1716065c30281b9004a08b4121809503f62e1459e826f0fce37da064c2e9000a000c05c81a100a22e240ce845f08ba032457681ed03e22e0c5bd885f0ac22cf42a1822d04de051c10081fd1432285419d8b7c8193067404d84e509c6138422e84610922124c26b803f0dfe016c012829b0532080c0fd8ec30cf2060c5be8dd10ace2e1402a842b046227a44b1839113f502e60ce845f08ba116c0188b6d045207a40f38b8315da217c2be8401167a2e0404380df0ab206ac36e86a1015201542d58e8280a3001400180c900a22db405c81db03ce2dbc5768581053a1bfa05cc00500060324018805116da08a405c8b3d033a0ad404d82e908be11740d286d70dfa05e45b78581029222bc12c40b985d203240288b6d0452))))) (q (q (q (ReplayFast.packedGroup 6 0x82c00581b882fb122c246817c83c3063c14f41b7874a36f20b2c6770cea127c75e40239db20e9424f8ed080430e940ae83548033118c00c81e1065a008c297853f004218ac6f64021889e003c00e819d0332014477c85f90041008e00c832d00a218dc5a68019065a014477c85f7004504a601d82f50161008e0f08019036e11441f2832d00a23be42f0832b16ae37b422485cd00462dac7c5879104aa07bc1b181d506e2014431b8401082608641b7816514121e8c620402383c200640db84511bda118c1f2832d00a23be42f0832b16ae18dc5f884490bb2175422784c70a1e108472d84d709b604a47d08353004609640ff8663016200ec24a8d1d0801008e05a820b00460bd424a4421803218dc0f083e5065a014477c85e106562d5c224814f092a0d8c20041b7865a014477c85d908920b84263832d036d104e15b82c110dd10064ab8859136a26cc0a982ca804317d401041e180320cb40f083ba85c30cac00884c70c6e143c2cc86510bce39e422f812905c107862008019065a014477c832b0bc20d8c1b68a0903c228d2200c6371db20064136c32d06dd098620f842509d906de0288ef903aa177c00885950ca217b42fa8e79068207340db8260839b09441368254825300540948f10828309445b58254815f09441304021816202bc3e44019803200841a1802103aa0dc42778141039a0a6c21e41cd80420cba0a0c02102730e7c1974021889200442608637004205ac74484d709b2136c77c85d50bb20ca409c8400804305041ba84490022130431b8d611db217542ec8e890f5e38ec26b802082830ca40e680ff0956113c22484c10c6e1004750838d06b60f3c52a8a89150e0aec0a080c51cfa39d2200cbf51d1107362248011098218dc6b0865f1db217542ec8e8909ae136c09cc02104e638ea010c39f0c6e3b6422480110982143c6f6876f0bce005c01081390a9500662318413031e006408c805103aa3be41b885df0bc207340b584ef01ae23140818d01115623020e6c18f065e0e7c3f2843c80330ca4200801906ea12ac07f835b1eb23a040e68a5280330064210440188020ca41ba8401082613e41ad843b032e0e1c52a8441950a04947a9443b86b618347138a54882710ec0ea8371082613bc1a1443d86b60d8c4b9443b88260ca421d838d003318340b58d61052217542ec80191c76397c3dd443b871a10860cb88d10c6e3b5c1b884ef17be126c46d4019878a0062209c401071905f633984eb02f9100631b8ed9073e22c44ce897d024a377a1ffcb9706d10ff61b1887887cb114477843e19c8e3be21edc05113510f3e1ad8a1487770d8c13843b789b605ea1c6c35b10fd0e1e1ad8a8e86eb0d6c464436f86c625d21b6c36314910dae20480c71e1e11fc76a436986b6260a1a1c36311890c961d680879cae136c043408395b22a941928083068628a418e839f133229a40a9863106a31a244eb432595b20d445528083064a0d0c1d284491b7a17342278899157a28a415d8433158d0d4618e8aa486770a7c2278517012d0c1e06282d38a0a12dc79d83e70d6e1cf4265830681072a941a88083172e0d6c5454083864a0d44552808311b211244cc845105a62262041cb7f172e0eb4738808309d6127c2288183089e226405d8abd014223641ad8a5106762a0a1a8cad9154a0d0e33e8ada86773cec73e80e4864b0aa456a4323818a3d5a18ec35b15190c6e0958f2e861f0e940ad430d86ca051a185c6ab1f190bfe360873285e33df412842ef80123cb2172c4e709d20d3a16ac2751e6a1432169cab3121a2b1a165c0c307ce3c3a053c0a708790a9e153835b15490a9e153894c8593014477c42c58b8235d2153c2a705520cb416242c786c6291a162ca4706c62a92158c5c90c010aae0fc8f0a854f144c15381891b662a3479382a8854f0a9c6d9829f15190a9e46c8a8d054e0aa656c868115490a9e6d98f4506e226640f1894c854b1dac35681aa853f120472740978cbe025a14dc3ab052f0ca40ea409782ba14441d28ed9012e36f200fc115003d0a3e147823504723372147ccfd046635f213dc099068504566ee8114803f3dec00f8b0708ed054626181850256054213cc8090fa20d6c4084271817228f2137c2e305e509b60228e7284cf27244ef867f13b5099633f8a4c84c7136c1a94261828e097e12f8261042a08bc6b542619ae6088c6b2425f844e08d44f642138426051a05bc091016d0976048820c84a712244a3424f89ee1ef211bc4b7182908ae2f180110489087e7ad822d042a33ba10ccc5d19c60794679421384320854117822d19d902de01d80b6834f00b46a640af8426069c0578237142502be66c821f19cd006e00d800d015d08a60058f84843b0f243bd421783f2051a100ca31038229c20f8c8c3141e25bc5148769122d078e09184b109350786252847a83b7006c7cc41d989b6395a0eac63700a219ca0e8c2df0c15073627a86bb0eca390a0e3c12715e506fe1f08474835b197c21e411d82c604720d5c09f1d0d069e1098d731b2a087467a41a592d21e840d28387072626020d2c38d12f1025e2488096832f131431b8ea6832b13746f78b94828712d439786bb0285064e1d287a882f3154401983ce8293189423740a78cb61974053411b9e0e00247b640ed8b060c92068c4bd01a100661e180110032) (q (ReplayFast.packedGroup 6 0x110e5118a25144e22cc25a84fb1d3511065328a0f1a3e299a21ec87710c6225c2e984d482c7058c6da44218842180221dc44908a219342c883ed1b9110862d38e2f0b96219c55042bf821e226415f8f4d1452113c2248abd1a3e2b1a15fc2bf14d20f1619482c6857f043c1bf863311b2113c55e82bf08a22aca15fc125113201b472986b70d7a1c3435583131f1a0b4415f82bb028e28a41d08f64821f3c9c08781851e9a3ac405d8dbf113228ac15d844f0892114455e8ac91a8e2ad2087cf2711be043c2108f27089e0aac7938ac50142188c5ca84dd01f20f1c70c86b9027a01ac4ef43bf958a2aec56884fb014201b425a8e28821f3c9c56d40cb821e19fc1c3810f003219fc065832d06d9032e333818f1bfa033c0c78413019637f419740cb91b620d4418818f1bfa227425e845b0a22188c4ed806b061a032c5178b3f0a1a0704636871301021afc1ea8599027a195407c8167093e11d46638f7f0dc5032e1d0898d019603345b88e66821f043c1538131070e0efc19683ba877f18dc25e818f04320efc750887d141e1ff43fd88c705760cbc31181970caa020454083c4877f08641df43c59de631c21dfc35b09ea21fc1978623032e110446442a780320a9c1df410f80320f141b18f27149a0cb41948a730c462b8427a88a111be04947a98abb07aa2b143cc89de8217042c0878efc88433c9c450441f8c7238bc6e08ec8878b3c9c1e244138cce10066d98ad4878b36cc56b43bf80322b521aac3d708e905fe0cd819d055903be1538ad480cb028452b401982fe03bc03283550032227c5618a3106df112468f8ace86ab113c07743438b92051a0bfc06505ea0d8c077817f089e3d3400c80651496267c44f8ac3061a1044538812708fa1124567417f80320194525817f08220c3200cc06500322b8a18ac4a7117d05fe03288dd02fe29c2122c7b702a105fe1ad824481df00643d9806580ca05fc18a834301de0d8c1b78355065628d21aac6331b62049c43c8451147e129c7758449148903be18a834301dd0c2e52a887f150a2a1c6d882c100de0c2c367431582fe006418a4343865a05fa18ac32d05550b7e2fc85ff092d07c631c8635115d05fe0f88375003207c40bf813083e3019400c82df11be22c41c184c11d12136426d81f106520d0a0f8c38508c6231c5ef86331b621b3438888b906ca1e1c189814703e20b444e242df80ca006416f817f93ca01940bf844f132a25746898451132505fe032817e85bf26844f183631eb20c345198a4d082229ca0bfc67f1339047611583c51e7e0042032c06508c605fc0c2832d023a1d5c1dd411d8256061472b84db02f61124228811d135605420bfc01902fe03bc155c363149905fe196806482332b1433f8ac080cb019408c817f06e90a7e0378f8c82ff05fc19483ba82ff114400c817f089e0eec1ad829e82ff113c228817e823304640328451089e235427c884511a622e405084a7079201bc714844911ad0466032801905560b7c22884630652046407f844f01020c54306846b0ea21a441df836306a90efe4e9811f11250c5631d839d089e130432a831506c60ca41aac9b91a2628fa18ac0ff13a62ac444982c100de319463385f518d10b7e194844f08a22b1416f88a11a6e2aea16fca411a2626ea155c33900ca113c00c845102fe0a7c1b1824514690a7e174824514ca298c68989bc848b141c25584551c4e04946f0863306fe082c35b86b90d761d4c1df85550e1a1e3c3a68e09062a0d54189417f855629ca099c48d093e1952032c01900ca04c433f838682630d6c54940658032019464180ce80cb019400c813101df19fc1b6406586520064067801900ca0ba4077813189f2228446f812513be3c7457040ef8cfe28bc46d8833105e03ba032c32900ca033e2008a7280cb0e840ad80cf0022063c14f81310266127c24683290a2201941bf867f1062236c77e80ff1c4e348c30682fb060200f432a89a5077a3d940bf8d6d13b50196008849f0926123446f8e270c1a39bc32a80650b2a0c341668f651542067c16f8244880319fc53743838cfe236a0e1c41f016903be1c186331bc2389c092835b0d6e1ae435d820b0e1a1e3c3a685551c120c4c0e180ee86ab15e407742d9877213ba077c6050956141c27c84550a4a184c32c877f0cda1c142d082d901de134a19ec0cf06350aae56288df157604943ad429f82ba0e84617420187ce1cf475d4019840200641b18a4a84030a7c193829f040200641de82f514e2197c104899f113e054c6d881270d9a1b3c35582ab158611245cb87a31ce90aae28484550896110c55c8acf094e0f9c61c82ca84ef129c13b4209830a3a5a100c41300320804538899f02a6049c1be833c84030064155829f05ea04ac1d28ed11e16064c0db80bb03de0b442e68a71146210041aa828113ba1bcc10082088827006456e440194e20dec51842ab80320c3415582f487cb0f9c4ac42b7945a0adc4ec435586aa0aec16089ae86ab21d415b8860853f0a7c00c839f05e90a7e00c88dd00320d5400c82f500320a7c2248b97036e17342278a31113e2b3c6838ac286ab267c7ac8a70853f006446e8355053e2dfc00c899f13c634a214fc35500320a7c4bd8dde853f0a7c536435583c2006417ac35b15210a7e7ac899a8433063c3f2420b89f23944712846883ff) (ReplayFast.packedGroup 6 0x9641288091178d01ce00c867d00e6036c0c289a102a622842278449158a0ee41de8ad10142030c5bc40db803219f406d80730261036e00c867d1a9e04bc03984fd0972006445080db0c5e29cc092844f08a211245628abb077e2b4479d83c70a0a379435c8471099a1b1464b40db80e6228441e812f01e2036c31282af09ba0f1c1eb8449077d04be00c8073025d036e0ae84fd0972142c22d82db026a0e7460880db0cc20b72097c67d11bd03c603980190c920d8c3d840ed859a2a8206dc0db0c8a03b2039c4fd0972116c227844908a20044039811501e2061423981110c4a187460e849d02920c9c0078e33025e0d6c1b4830b138504be2248011089e142c13d8b670c820c34457825681e300646a782a70c920cd2039c451089212e422784fd003219240288163030a03c40978b9717e218f4039412f803204bc0b98bbb0f460c441b186cf147e291452187430be105ce4cb8993132a35244b7412f90ae21f44498897111e2eec3d18631024e0f9c25984390be103c622884490972113c27e850b08b60e7c0978b750bb20fb40048013166e03c42d74163803219246a782a706650526224801108a212e422784fd0292307400780a680c329546d88982803300640298ad900c206fa086c63d17e1025e1d685e11eea04340b24061843201840b98dbf038e014c2278449158629c404b8185035a049c571847d159d025e02981c714e208640b9844f1586028422883bd1572237407581251cfa394a030c09700a605cc0e38b9700c228c4104899f02a6295c050844f1585025e0b98053172e025c104887502e6014c227889108921144139409780a605cc0e38b9700c313f403080971a9d01866df818702ba13f422d865f074a102c0b183330a1613f422d815d0cbe13b4206840f074a282c50284b905563b040128ed100c2372438a82af8c4a2f02075c06d01d50aae0898380838f071c0298b7f037e0d8c18684110f6109b6365873f1891071e0e3844f02e5071e1368053038e0bd2153c1350c860eac4d489ad09d61c5c0c1427380a62154446889502a604861f380c70242102450d426d80a628c410c8053158605cc029836e84cb174c191421980a6227a0b9c05302e60bd20fcc32700a105ce0298173073e06a20e3c39f15c505ce0b98053066106b6029899e82e706b40e38053054e04440b984f5133e06a45cb8a31064e29c46d886cf01b21aac3b0889f095a2e7455c80a10b0a2b0a0d6c053035a199c0d441ad80a62b8c0fc815d038e014c00c865f074a3b645cb81b70046282c24585df0176004456782a9113e34a40d681110576189428a8e41158507e60e3805300322b4c416882b15be12fc08883a511362e5c0db81ad145a0adc2e685df0c4a2b2c7208433157d071e0e380530f650476296853d0239071e02988dd02e6086402981f9038e0e7c27a899f0f0a2a4210cc053038e2dfc69441f98432071e0298334837f014c17a417380a62b72086c113021a3bf2065c637055e188c30c817280bf32fc0df40538032014c02f80cb06561124228832d089e09b40fc815306c6290c51a8a45038e28fa0fcc32d07f905ce31b80511e61043e0288cf68197353c1e280cb021e353c4cc815314d228a431983508197130474484db09b2353c06582c7063a09cc56d88270c42186c7198d60819713047378e8909b613646a7831d04e62b6c4138f450c6e195473c85950632032c197410f9a9e0f142608e8909b233dc26d8d4f021e2664535830d063a29a45ef81f91b6218cc60d8352821f130474484d919ee353c56d40db9b820d342a1405f80be0ca406d810f0cfe0aaa06dc32906d9017e029801900be05cc1b684f506c60b1c3f687eb146a36c406c8761095a28fc13286370592036c0cb41738316267433f89a110ae25f416481d507be25742f085df12de265c06b8d0481b70abc6a2405f80a6006419680db0cce017c20984bd0c4619fc5ef8153070a05bc36687110d76199c1868387113a236c53786331ca60c4c55b82d107aa2b044ff80f908de13644e540db857e2f7c07780db11be29cc57084b106fa126a06dc623097a2f7c06d8637059e065c0b982af1cde13d406587a70f763d4c40c42cf8c4612f406d8637032e05cc1578e6f01961e943dc87f9102e048c45e8db0857f26644d08623097a036c31b8173055e39bc3eb80ca855f12f430f85950ca9074e25e865482ef113455b405f80be2672087c39f0775032e723853917e1017e33f89a080a7032c00c8053030a36fc02f40538032032c0298177021d015615d805482ef0dd41c6844908a2113c1ad83bb150e2a14544862309f6028403684b509ba0f1c714413788b604da087c0190196017e18e8053857e13f472b82bf021e074c029844f08920ff41b18a43148a347c504405383a60b3c27e845b02ba130428883a1089e1144224872102ee18ec09a8e6501a23724066801f032a10fc1f6843b00be14c42108147016a172c029417783a60cba02fc61f0c3208ac27e844908a2371c22783a108b605742608511059a07e415782b300be05dc21d842083a70b3c0ae8f2709820ca43118b9509ba03e4089810d078e113c2288e6f1662112470181951bba020424f85290a5e009c0e985eb087a110416a88c311aa347c46b42d5824a110c16a8d1f1dd22754387878685ab2ac44e984b505a9))) (q (ReplayFast.packedGroup 6 0x100c443440b8a2606a42898011119a221c19484f504ce3c5452f440380da3a3425643ff80222a921fec011152d0fee00888cc87db00441af8a7e863b077c18e430b89fa0c2a1b2c63506c908662148218823b150408e43df8922107a170c59105c10f0608e8096844b08941e043db8ba605b21eccaad0022254a1ebc32d0351067e69a8da308ca369a010c19f033a008440041d38c46074a1eac3d5154d0e26093838909350f56008894e879f04441e7435589760d521e7c50107b10de62278a9a84d30e7c492416f8792129c1f3816e81d3031444486b70d7a1c3439e86ab06f23da413480e88403080439a43c58e9e133c20c413b8276082c03788a68787004454d4377894e0dda1ddc0c319461a9c1dd43bf894e01bc1bb43bb814631da1dbc12505ff12d417f83f4827704ec035820a87671cd43a243ad888e0e3a1d4c449071d0e761f384b30a12049c31886690f190e564a8839180222aaa1c7c94b00222a7a1c6c98f002223b2135c7cd04d50bd661a866b194505fe00882f480ab05fc02a8024870f262400888ea87032204008884c86f731c46a881eb1a7509ae1bd826b14c1058e0b18aac86fb263c1cb8a5e82c7058c4c7437b871e11b44bc43798c623a8a1bbc4f710d50dd62798cb284df0034021826e86df0c3408c4243848627f21b6c52706d902d62e380b4861b0c3416c436d8a62172a0ffc5ab0486159c0ff42af80220aba1b4c03f03750d9625e86190ca90d8e121855b0b5606742c88e2f1f3606e42a18e3b001606fc59a407f807e01fa155c2ab0b0d0d6e19481a886a316540d4407f9f5627ca02ec09104823d0202cc07f00b201721a6c03f160d0d16443806f152d0cee25e84c51bb50cce26c8edc864723f400889c88643004452f431f8316280a18ec5750a9a163469e8fa486271e8c4b74311943e28bc33f8a32861b0f24200425784ae2eba096c12d01010c2e25c801e85eb0d144a842dd910e227c33e88a085b3345455b42d58ebe23ca020c8fd008224f2167c93d12a21a044a74273833209ca163cec103050a0614088868233046454d42bf91c60594424407d80fa272215bc6550c760cba159c3a9162505ce0c28172856324f4157c94f0cfe254a156c935126624dc3ce89388427095410940ad81c602b2155c4890ca901f603e89dc8503227c340889c83f715f432981fa80fb1a044ed403b80b600ec03e427b833a3704725423d847a3cda139c56b045501f67ca807d07f6100c19042318ace09244b840ad806608c420a81791baa02b210cc5651dc5082e42388a300da23d20fdc64f00c507462ef8d60806f181401b417782ee0de4498837f124105de494893f0716248a0b9c12b03a105c642088cb00de22d2063c171072a0304063888482e3214c4c380c512d9059606080c3122903d607a84ec82c70e441c28a7e826332ec668846519a902962d986648107004427d8a9a80e7004404f80a5110501560fd82b314420ab2029c05310b601c4440405380da01ac4e340198c62049400c401182c60d6c008805500a62d040d44011802204ec029833480330dec189401182c601541c3801100aa014c5cb81a88023004402a807300320db451789db133a0c9c0a98c9314dd01ee16682b08023006433e83650021009e0ae80268023058c0988073028e020c03d8011075a015400c889d10622b3416685e1014e05942e380bb0c02165c4ed8bb3156d04c60b1813102e20c9c039417182620f6c02a8ae082df119c21a8e2c826304c402a838682630154537805501060e9432f830f0cea02ec2e685df1e1628bc0f7889d159a0dec15d843305022b0437b868f1eae05da041c05500a61eca039c05500321a0446d406589f213ec55e40619d96012c0a84055803219f403080550719018602a88a1172e006402a806500c2054c1b1887910ee0c9c43e86310d12218a032c019010612a422a80610a12054c16c88df073e2e5c2248bbb17be231c46b816f0c621b4c24183e708a2234a030c05500c20cec42b40619142015602a806500e62e5c1de816b08922dfc1ad806115121b3c061844f0d5639d4543407380aa020c16c88df06c62934193801900aa020c2278ac514e636c4366872f13be0fe410c406580aa01941de807308921e8c0a9813102e21b3c355835b04e60f3a098c377191d01ce1cf8bbb02a611243d181710d9e1aac22780731cea274a039cbbb02a61e8c0b886cf0d561b3438880191cea28946f38a6480cb01540a98a33089e01945624055810604c402a83ff064a2e5c1ad807280ab0154224844f08a205ca02ac055067600641ad83cf08922a24062827a80e701cc4648b7f14aa113c0928451170e082a139c449089e2a241398a8684f7114437a8a8484e7031473a4131934204c41de827311be3ac42278451089202ec5628abb1a8e2b42139c08301fe11442278abb0e962b1210cc4511575071e07c806902a1020e039889900e6020c0a9844f157a11240508ac701860ef445d408380e6014c041844f157a266456d83250892114451481c7158d07461db8e56838f352455940b997d20b0a01bc037063d00c601880b8823b0f0c08e40218cbe00820bcc41502f106fe33081d0835b13e423441638d020062029c64900a505262ec85d50bbe00442a1412f84620eca039c0731b7d03c665c896b01c227d206dc4fd0972) (q (ReplayFast.packedGroup 6 0x89c11a8c1888d700444a4422d845a08bc11a8c7a845b32941138c8482cb11ac116816488d705941198d3a88d3362c6bc81dd195907de21a80948117168c04581f684bf122c52740ef94ba008449140ab9d5e392412f403380661e0c23287290d4603bc0554079892a099a01ec03d029a01e2233c0a1110d118e2d5828088bb032c1f242d7881213fc2dc82d6888703dc01243fb87f622921f6ca7b002224b2163c20d02ba0b1a1acc3ed06b1110615782b100422a9a1acc3591279056618082f902b10d661ac892e84230844372425d84220972059c211016506d610881b484a308447c4414784a2051a0aac21102a910fe7b28146801f003c0a342f185e2051a1b6c21106d90516108814480ab01540a340b7842202da21ec2111915071610881c4887708444b841cb8422072a0e1c211038510e6108863e84f7084413d407b80f6051a06dc0db028d07c60f88146839b07340a341418282051a0dec2110379006e108801a840f0844103411b8422046a21ac211166910ce108872487a708441e943f987f2051a218c2111c9910be1088e4a885308442da442195f6051a20fc211161510661088a1c847f084411f441384222192208c2111f05103e1088dcc881b08446e2424d849a051a124c249028d09061208146848f091c0a3423b8476051a0fec1fd028d06e610881b88817170c0a342cd859a051a140c2110b950836108820c843f171c0a341b18362051a0dbcdbf1c2e2e5204bc097028d067e0cf822d045e33ec67f8465198506be0d7821e833f067c11c87aa835f06bc0db87aa81673b4c05942518502094204bc281012d0156140805486c70a041b1427b850209ea163c281058d0f8614083e081970a0406541f1850207c2162c2810589100e1408e2e804f0a0401340a78502029a1fcc281115d0f961408e7882bf0a040af43df850238ea1e7c2810bcd0e961408542804b0a04012439d873a35f410d8d9c873b08d41118d6887230e4411382351b490e466be822f1ae10dee1118d92832308ac0c840638a46018a1aac36112790cf62b186068637304c74f8b7681eb00bc07a430f8bfa095a15fc811057300443e841b59f0606d40228212855308cc6b4429f80a23bb2140c81300221f5213fca7914ea0f2453b42658e7a10ba12fc1251e7109663078df684ab363465781e51b5106060c7818084a306747a541ed9b1e077465841e7844634320e0c1c1046a08cc66941c1998a08e46a141b7842a32f42328ce8835f08b41108d2d08ca364a0bac175044e08d46a941759a7608bc6a141659996089c66241559c1e1bac12f411d857e059406288e881832514706401d9bce03040ba400f803a003c0cc819d166602c42e4825081cf0dec0738c6b03da3502088c0c30739042e258890b1b7209d2076c4230add039e1bd81e903ce31d2064cd2702ce335204bc25904aa06bc4d340218a260044201812b01ce042c07680c91c9e0c3c76c81b7017618f42e685df0042025c54d811d095e30ec54f8f6b0ec1025e0a58e448043032407681b70bbe039c08584df012e004401083a5014e144c2018111079e18941aa84528217032407681b70b9a144c085830f01760e7c5cb801101ce13d478582a91a5207bc252807d0572297c0e0827f0df2390a08ec0e70721042e0738513050103b604b801114fd039e20180e71e4e0326008881101910336081821c8193144c0d48011155a20a428981550816100c26384f50022221c132831b067a02ec54f80cd021603242cc844d0232102428a82b501da1cd439b873d0ec610c423c8c3a81db102405083651e56106c1e385b908ea180430f822a819305540088265019a144c2058403067a2a7c18d80bb147a0b6406487610e7a261408e40cd8022144c2058403067a2a7c18d80cd01760e8451e84c71b660cac0818f2912aa1d84306873d1cde0d9c0eb814701da17347ab8f6905b2113408c42658022221c289831104ca0f7c2898445023203243b586ad053e099a1efc44705b1099600885130622221c54f8265089a046466482b904cd0996289801105b209943b380c8823b100c19e8011153e116c18d80bb0742057408e84c70256144454b85f115360d9c28085e913de0f7c43380ec82ab0cb420140978022204404b40e7865a102a04bc33908160f940aa8513080613d40088111065a34ac1ca8097095e34a414083f907fa161454d807d0142039c2238a9e87f30554201832d0a2600441f282811a56025c694839501921d943b5872f0d5a0fe454d829f00f90fe6196840e87cb100c289833907ae102a16bcf4705ae0f920aac40d095e1924289815509ea004455281a908aa0a041fc83fd089a2a6c0508c3b0ec201f42238a9f0eb2039c32b8e711a51039e06282b901cd0fe620686490a260a040088aa501921d94397841115360fe403e44118c92103e62a807c881b1034201429f85720a7a132caad152e2a7c1328a1e85e30bc412c440d80220e541ae832d14790a9627a82a50959100e201840d0a26063c2018dfd0815103627a8011119a32342588011147a257c52f440b8022041413844038a26063c20587e50806004427a828106420fec0928f5307fa113454d879900f9100e205801109ea0c841fd812508060ffc311819707fa3d4c443440387f6102c07f84030c1a2552201c3fb01fe004427a819707fa) (ReplayFast.packedGroup 6 0xe3449e8a9f1536287c0a9836a806700bc228802b08920cb41c68aa5127a2a7c18988cd01fe04fa017c4510056113c7938ef1119a29fc552893d06261b1c54d402b889e18dc27e80d1032a0afc06540299082004441f400588de221a001c003048e094417c8045037214a41ac84e509c60d4c1a782870479000e001845b08c200a46108004805315ac6f5400588b600146ed800300521394271845f08c200ac03b802f05c608ec06a402988220922001c45b000a376c27284e306020be4181802b049200d400183530066059c008845b04420d7c5978029162900d62b382490372002c27284e303fe10d4143834e8067139422d80051bb6138c0f7835308b608845978b1516722ca423280328057135c272845b000a376c27184e1085601dc11d800306a600aa019c33f125500ae22d80051bb600cc0088a9b14fe1eb4015403388b600146ed8bdb125e00ae19f8c24800b001422d844d169d0016015830100560c0c0448035000a051c0018c1f0056085412681170332123c2428033011200d400281470006307c10a824d03321f041844089800a11347b88246806b00140a3800307de00d4609808916ee0f4439387770aaa09346db8c18806b00140a380030056066401a8215049a045c61f854f1b6e1dcc37481f516b2123c24287c1006502263918348806b15540028147000600ac0cc8215049a045c097803508ca167c05687c101122cf20a3c44d10d104be002802b0332117c1268241022e02b42028451025e016c0c88600825f123c248812f0b0e092a097c45f08b6052420040ad891e1214019c355080d0016002845b07fe2532002c485091e00cc203802b000a17fc18d4005856a0012019c02b006608c40978147063600160568005167104be01580330462116c0b383ff015b0c6c00280ac8067113422d80330022059c5528a9b015a0044233403388b62534015807707de00d409780ad09c600ac03b8491000a0c6c11d80030bee114433883d7006504be6228b3902f2154420a8005044a0c6c11d800280ef01dc0a38035025e08e459c414788b6253203bc16700ee04be01a8239015b2c542328b2e80ef116c1ff4033831e00ca015c0ad0f2202b401f8b2d03760d340e48147015a3a4c1bf82bd00ee00ac09741679716059c59c42bd890a02b474984910caa0cda097cb19174a2e7c15e812e815b02b4242848f0862101a056c485091e101c2fc80ac828f116c5bb8b250636307c17b8167123902b6242848f080e1fa40e4834d03760fbc22d8213062e051c05680310b321842056cb8b1622311459c8c5302ce02b20a3c45f0ac2164c0a343558be6164c125434d88b61184610848f090a0d342ff8406869b00fc749834d092212144f98336869b00fc03b8e69082606ec118834d08a208ec001803396322e945cf8415006506ee24784850f8a06ec3aa82470826101a0ddc045091e12140dd8ea886133114629855106a906ee2268f7110d2000c0cc87c116d60c5c7a88b6b008a06ec2a2835504020bdc5c2830916790c5e22d8b7706360c5a1bfc45b1706313c61e82f70c290d56629830916c90c5e60f82f7148d0c262cf808983ea1474378403388b62c645cf8bad16d2022401942ff86120bfc02e802d17490c262138f7085e70c24179820085ff2e9411a8b8c85eb35e41198cf882e305c43d1885685c3355c11c8cce857b2e7c5b4846517590aae21784ec83cf278411a81e6855331e41118c8483cf079c4f042818ace01240dc425984b2088410d8cdc84df16ac2b3828084b30aa4675424f857a1eaa115c22b0446086c6bc422b9ace08d46cc4201820e28f209bc22b0c0104d62278f70820f004448f40fb838a3a92071c6390555038625e845c80bf12f402f409d808a027206fcf9f015d02fe1b38354814b1824052403980722f2a05ec2bf05c10276174826e80830f2406f80e301c208043a2400788a2199c0bf844f002202744a1844909fa11bc283846b0f9e1f4c4a583e7020e0e3472b88a9096a01b4020892506fe18cc09282ff1ca60f2c1e686b70d7a1c3439e87530e620c5c71685f108ae11641fb85750b9e02fc05e8006808311bc2278011013a250c27e84b90892252c083838d1cae22a403687d108b6142c31d8329008204d409b830b11fa0344433891f07b6065448b861904560e9c07d859b0cd61352083c01105ea030c353898b11f902760088943089e11ac333817f002202744a640fb993e0d84166409d84b20ea425383c908de0274306824f0e9e03745d1409d881210b4008846f0fa61f3c3e884a7079213dc2608e6f11fa01bc1fa831506ee1cac39680bb020e030c05f80bd0136028c04e873d0e6e1d341c683fd1c5a105c127820f02e6180c2e785d10a9e03ec45442598022247c23780111a6e22a43e787d308e211244a58259071a05cc05d831500de23f212cc409094e0f2427b838516560bd406183bb0e8e1cac39a87490da60fcc20b824f04b210da238c3e7075103763a7873b0e921cf41e484f70e8a03742f8446f8022214206fc31501be0dda1fec3f9059a025a131c4d904c501060088040876b36fc5524107820e0e3a1a4c003042a088c60c413b80a6004409d431387fa250a0b8c1710625031e04080d7018e014c63141718f460ed2029c05302e102961a480a487370e6c71b446d88da2ee41178bc888db)))) (q (q (ReplayFast.packedGroup 6 0xe3c05d84470bc62a5c21081ab139101ce49e8f610d961b1403981e3154d01ce49e815306f224f4050816907690176224802b00a228f449e838f00ba2a9403988cd1bf60e7c082407380560e5449e8e770e9203643a68073071a054c4438ca304da3c5c1b885cd09a2049c52f40738412041202ec02b072a192451e893d017e0d7453f8449071e0174466839f14be03cc0c9838d046e0dc41c9843f143d017649e8209071a221c0168a9b08962a5c0888d6280a7000c09b404f8006185a025c0a109f609dc10783c9078900de0cc819d015d00b627d80a10d861a2c07c87350171000e027802d172e000a016c02d059a0c9c0dd402d805a0a141448287059a00dc025804f1cca061c05f820105b6097c72e8518809f0d641664037859a012c01b835b037500de01b802c809700b4143828b0006222c19a402d8bee00b2014c13b00a600a41c0801100e2082a016c2cd005a000c05f83590736080201bc28b056500b602782cc8007000c0258037030a076401640378096017416680370ac215ac001852f065e0cd40ac81b30982195424f802706b101762fe803700ba165419a405d80960324025844f059a3dc412b8287027e0a1414581491fb5012e2208002805b04ac0bd82931d59000e00181a9006e012c2b58567059a1e04001802d01120634197843305f201cc1ac805d069501ce170826b1cba0b94243842b0562004403981311549022601b804b0ac215ac1668003098e0cb432a8433082602b2025c04b00060b342fe812e8097012c01b82cd0b8a3dc2025c003006e14bc2948527009602241ef81a8811300dc025855d04020cbc001802d059a099c0d1814706c20df4556404b80060b3418f8003006e03ec1a8856e8007113c0168037059a17f42fb85ff08a211240258331066a3dc40018359027e0a3c12b817f05ba0a140b381dc8007113c19a8f710986149c2958647066211442ff85fd0a16000c0d9812d0111012e2ff85fd005a00dc166808b009606ec2278f7109820cb417c81871d120b8472e826a8097130432a84910ade1124228844f0a1606dc7b883590096095c1798099014a0d1c27685170381022e01b852f0a52149c1ef8190805b17f406a8335065e00b46a7844f006e18842ca828708a2022c7818256811703540168335065e13041d8828705f2098c744402d806e035419a832f0c420ec419c829505260a1c166818d005a17f450181a71ab2342c6ad843305f2022c69281091aa903562fe80d5059a037c128832d0075037e06a8293050e0b3409a81e70352099c196820106c2068c4c7888701863e4454f8fbd088e0d1415440d5850e00dc06a85fb0ac2095a06ac2cd03760ec4143832d01aa0be413181a9059a00dc2b3832d0112053c72d40d5850e0c3a01bc2cd0bee00dc027c3a306b100de02782cd087617fc06a85fd006e06a4044c78108a211240de844f02fe27240bf82dd03420c4c037858b18c208e4658404f8bfe17dc06a85fd009e00dc1668257051e02241438289050a04fc06f826b03520b742278451089205fc0ee833102cf059c78081c883bb05fc4e441c98342162c18941a1909e2a5454c8a9d077e2a8a0b3c1a902fe0bf472e8e5b029e27240a4c4d50cd60f6206fc1730881035601b80d5089e037a07dc423008e2c6a027c037066900ee09a81a8806f0b340c8804f006e00ec0a481ed03de03ec2fd85990102077207dc2cd0466086c07d81670bfa07220b3c2cd0bfa059a07dc1eb0102068422680fa8343068412c81df19c107be2fe81ee83cb13140f241ef850a0a1c14582cd046608d40d081ef0392020422680fb051e077c67241ef911616640298081196a38542344149939200ee0a480370342064402782cd0bfa17fc0f7867b09320e740ef821b046a072401d8d8283df07b42ff85fd006e068416682870392020422680fb077204fa0f6c32d0321077611a821b034219ec64d81fb03ba360a0f5c1eb1b02077464c41eb83d6077c64441e58caa0fa41ef41c9846a072414281ed03d6077c64841c9846a086c0d0839d03d6326a0b3c2851e661262064c451010100de0c882cd006e113c064845102ce1e040e5843b037a0cb402988871536028c3d68c5e82cf0b34228844f02ce072411c8221065a014c0408c8508c631e20e4c32d08a2014c0408c5a82cf113c06a40c9806e0044015800712a5027e0b388f2806f00dc4e4801103c900de0c882e90c920b340f28011013e07243c081cb087606e4024832d031e334462c8cbb05f20c0c0298ccd01920fbc01b41c9859a027c00881c91ee20d64553888714be0a4401082a5155a0e341898bed065a2a947a188cc813f004404f888683cb0b341ac829105610726196818f198906ee05f82008323080405f82cc82f30d8410041678022001c47f4149802223f20a3c22b1aee34fc142814f1abe079463f413f85ea08e411a8cda825f062c0e0411d8cbe06a206fc2cd011206a206acf710599034600581b8815b062c7824089972e0d6203bca9706ae2a1201ac357119100be06f85b10b4a02ba015c02f002200ac443402f90a200ae01780110c6e1144260844f00560f7422480351e4e0a446b0811d01ae2f6c1de85f71a3100d6017801108a200ac227844912860e3c5ed8031065a0ca4454892502760eda019c5f7059100be22784490c6e00bc019810f00a2) (q (ReplayFast.packedGroup 6 0x17622a81251bc606b2028c449071e00ac555805d057e13f415383c11cae221c52f8a1f060e2332022c93d003302241898011003224940228850803300440288313011201a44548449071e113c4a487d100320dcc3188125010e214403680e9122e0d5c1e08106810f0c4c1f38505129212cc4a68bdb08aa0c143a9864b1e1901a6224838f089e25240c281731b7e02ec428894d062a01a406e8244808b0eac008844916fe26b4043838f122e173402288a8811301dc00880510c920b3a042c2c51ee1008e01082ce80330224042802300a20044189894f10a209a400882091152064c168851b0d6e1c3400c8b97122d0226011868100a102160118011125d008e443831314fe008c104807781e62a9a011c1e100ee0e7c22480230176233452f82d3071d01de793839480df01bc1914051802201dc028895080ef00444a8801100ee0a6c492407780aa004418980330fa222a403b80cb01c212f419182fb1c820dd44a44077802222a4189894d09e232cc19140638312031a02ac32d0065010e196800a8083048c3648f16806f03fc025401f888200da006c3eb039e161a005c0030016007c00681bb0685007e00f800b05be007c0018201008200441b3835d14fe085c2fc81cc808300cc02082d50066027a020c01f008216644a140418016007c49e81790b3212840198129055e000c002806f058217e465080db17b5007e0dd800b00060afc00f81f1043e0d0c018821700ae0c8c02084c10caa010c19781db1c36098c2288dc7043204a40a580630c51010e00185ef0a69010601982b10402002c0018031042e015c04d8011154e00844c78041119a03f42588e811c7a3f02020c011003e08045538021131e00cc1ec834315360cac52f866f110d007e0058003001b01dc057400b8016000c0dd800d0082084c04d801f0066080415782b10802040c5538021094a140c06f401f801606ec00182bf097a007c2ca8591039a16a404281fd08ea18641d2401f857e12f4006800b0376000c30083650bc6014c13985e9036215b423a8253056e05347558452801b113c260800d089e002c0dd8003003e11440948042803f113c00581bb0006007c11480490162010e0208212803f113c260850b001606ec00180330402007c248862d0c6a18ec03b8141039a084c04e860108920adc04785cd0bae0544782804303b60bbc002851700aa024c1b88657071e00d4556866d0f261e543a186d118920e3203bc1bb0081007e260800b0376000c00f8041842e00c200fc141039a1952005c1bb043e0da4005400d89fa114400f400b837608041a18033001600d454d80310672144c04a824d0006096c32485a9165a1144024830b001a1a0c55287ad0f2e040c3748cc11a661d74697400d88a20c4c0198035013e00340024035800e0f62006c06f00062a6c49c84f7079211246508041126d002e0dd824d000600cc5968009001600fc15782b100622a9c010800d088e00140c58088801b0d0c0198119165a012400685a9012a080416c80cd080212f400f86b504c61f0c7bb403383aa0b2414f8033006a18dc15f80770caa0f942f68319065e02f41a080af036a073203bc2bf040200ac14f810f00623c9c01981d5019602ac0c5807681570d044fb833d015d01de06b81711a120bb41758d01168a340a028c0110056253a01ac0511b0a01dc26284c7097a128c0158201027200d203bc4c7097a128c015820100620e7c4668aa7154a34e452f403586e201dc1ab803501722a3454784f1043a2a1c2228a8910fe35fc4c180ab07562952064cd61017f065c2ec85d507bd018e22f853300c6125205cc357151a040401a40ad83c625e409281e31bbe0e1a053c15f088502963c084330422067a046c0ad0171022e05f825c809f196c0864045857605b2021c08d016227ac02282a3015d00ee11f8240806f062c0b2403184e200c407d401b80863dc4227801b063e00dc01d8f0b06b100a60c581748037010c0488145009e000c116846d02c210e4179801b1ee2113c01b8425089a029427583470256022c1938028814b109404880c9023a0982027c043012210e4179801b025a3dc42278207085210341a38425088a046c0ad818b05fe0a342764037806e010e0278496806f013c02180af01ea15bc048846d02c200dc21c8f710036070c1798425025a029c05284ed068e04ac194808a808717fc11f8599015e02440a2822d00860cac0144043847e02bc048804305e6006c2ca8f710b2209ec236816102560d1c130412d86320d04095c2e70a6e0832021c043047e0552093c011059d042670e81f2820b23341c188de819f033c52f40fb820a24f207ac423008e107a077c1bf0749037e157898e81ab09ac0bb8011004203bc554838b07d900be7a282791116037c06a85d91b0a16b401783df03a900be31b888b1e923d1407a802f0bea00ac0cb8655098e02040c78029052e05f40d28c7281eb0664053811703a903ce010893c81bf361432d888b1e8a035413c85d907f103567a283588193103c15540bf8a52072a056c22f044634b204cc0ad013102e669882151a69026604c8da6815b08bc10a8d9e8133088c6cb408b881e03d412e408981a603c2039caa7127a0f641c68073143e0e640f1407387b20e34091893d02a601cc0018163072e297c70987610ed603643568f171d8e) (ReplayFast.packedGroup 6 0xb3c008839507aa0c84257838d071229fa004c00100660c8c1948009005e0dc431b8005001e004c006801507aa0d6402783af07f60f3c2f0806b03a601ec05688e5018100560198b970192074403140139022003e15c8011000200cc194800d00120014191802f06e2253c4548925071a09f43cc810b0d6e252448b80d919462e5c2228af7151100360198ea1010e0062004c05500030abc55382b10042001400482b101be054c15781a900020c441ec80731e4a0414366832b0e22033c1338633180500261588021031500060d4800b000200241ea8043020a12c400683bd0652099c0678125001e046403d85cd0bc62a7c2268005062609d478e86b709920992007c1a900160ca4067826707aa010c00b8104801b06a40058329001a0f540098009000206a400580030c92033c00a800f0806074c200801b0a661774071805300f6079430685b9175604641b78313083a0c0c6d08d87063a35ba00dc3d5001206a40058013019e0054000800f0806074c20084f1024a0f7c32a84c506263d4c002401587aa004c00480010352002c00185270a56045c310821f012e03b400d401390762042006c3d5001200040d4819b002a033c009800d0037046413380178f320012009c1a9002a035400940158652002a009c3d5056200840f180de801f14dc2058052801b085c005800300f60d0c2eb85dd015e045c02340098352099c2cc831300160cb40828329019e0ac41ea84f5196500060d4800b001e067400b85ab000200e41ac40018002003c00b85ab033a06a40058003001a0f7c0998329065a006c0048013002a10d402380270b8a007c606805b000a07140c680f0803f01e40598fbd02c9006e0018001001a06a4005832903ae01e401e8359001e06740d4800b002e16ac1ef82670006011c2e28565023202dc35a8401000a028c127400d8002005c001836d084e007a000c00f002e16ac0ce81a90016000c00083630ace01240238403065a04cc129843b0bba00342c3803f0532090c0c04017801e06740d4800b0006006c01d80010b620a8c15085dd040600a40128329002e0024163400f8006003c057821303521e040e5856b013210cc35a808d08021194044400f8352000c00780490f021c8c14086b5035e1002007c1a90006003a024c1a90606002a01dc1a90016000c00d8601000208140144001833206a4005800300ca015c2c883630076000430d8359012d00060328057035200ec1b1800b0006000403a8049009a0182000c1a900160c04220806500ae06a42cc805f07c6099c1898199001606e40fe832d020a01c42c8800306c600ec04b845f0806000403382f90652194c305826b00b20ccc1b78caa80cf0ca41d840658352002c00181170ace15b42b5808b0866018635a819f0801015e0cc81a90016000c02b840300ca180402982a30542186c129813300c20be40c184eb0c1501960fb80d1012901860d4800b0332015c20181d3065a041413380030c02014c14e82a30542186c09983290caa0c0417c826b06761314189807100c201fc6558ca904aa319c186878a80c3020403340578a6e16ac02940178352002c1028029042e005c01f80090372159c2b586010266094c43d82a300cd00a60cc8561005100fe1018217040a066400580250a4e14cc0e5832d00a609bc22280d3011d00960cc83df008e0c0417c81330366029a00bc203042e08140cc81a9001600fc21d84190a4e15ac00b81330866057c01282f901ed00e62ad80298b22011a00bc1a90016005c1ef8217008e1e0421985670d6a10041e980a4801f02bc02b8065001e00a40058039065a100c02380610b22130432a82fd04c60d2c1d08e8880cb171405a40618016015c0078029065a100c023818f0b22177400680608073002c02b80af06b20d0c177832d0072063c2fc806186463a94073403980ae002c057835906860bbc196825b06520c8c75280390bf2125201cc057015e0d641a182ef1d4a0c8c260844903b6003c0f882e9000a075c4d28a210a6639bc0e982e708a2183475c8065007231ec6408c7918fa0ef419f827e807301846508ca7193a325401c85a3067e0422030c313077a07a4156806107f5003e21e800e808f0f7c20180ee805302bc02b85370a7614c4042840a8037125c057801b07a608b200dc4970036011c0aa401b803600a4057849701223dc421c8501012500a604d8029092e11347b8402986b211b405784970122000418983f10722027404f826102ba113c014409f8aba0d64330827b0b22189a04ecf71092d026e4bf822f12fe089c6bd4089811208541178d9a81270b0c503818f02e9023e0c480f1000902261bd8da2810f16640cb8637098a0a0c05f862103ca14c41f0406f82aa0bc2034c93d153600dc4664065800a01bc1894061878600dc1ff405d88a20062028c4510625011600c898f003201446a78005089e0114015831302a60ea40168a990222296432181f905950146224804500320c4c4c7838f000a113c0328051157a01bc78c4051800a113c54d80a10d160f241d9404580320c4c2278935089224dc20483e711ce00ac49d884b165604443a389230da60e7c5bf89291866244200cc04501121124227801900560c4c5558a9b071e12cc28283e700a22a943d6816f0b9a26b452f863100ba23340c28173064a01844f587c7110d))) (q (ReplayFast.packedGroup 4 0x1c0088017154e113c54d8449071e02841bb8069038e012a004c0070022005c553844f153611241c780050142020c1ca8e5708a2233418984b700da00dc7148aa5078e0b0c07c800907ee1ccc348811f0645002625c806d0812162400487410d521ce4716841b01d61734054400d8002001c00884510089001e003838d001a0f6400c84510001001e49e8015000e249400b894f005611242288395071e0c4c0888004801b004c49e4007800e24f41cf8014800f24f40038b7f0029001e003838d125e055c49e891700021124227838f129211440908312800f003449e8001000e1f941ec400d927a00341ec800f000e062a007c01b001d0036007800d071a006e0c28000801b05ac0c5801b125e24f4224844f071e00344a4401b84d2003c00b894f030a00ac002838d072a11241c7811100a1005e2898000802b0f64009c0070001003e000893d006a01740c3400d800a030c6e586cf0e8617c402840098d76050c76f813c8003003c004807d000200345cb8d29073e0e541678011131e054c6498a5e801f00240938076801b0f540048023002629fc009898f000a00240ab800d119a048c16783d509ea3d4c02083ad06250036009898f000a00241ca8031001a0c9c694800f14bd004e0048126801b00045bf800c801f007403e400d8012) (q (ReplayFast.packedGroup 2 0x5622784c109fa249c31184510226065408a8bff00dd004e008844f1536001405080c5161e1cfc3a387370d5a3cac22883130f5a13f472b80e51199003e007800480130014004800f800e004400b8aa7089e2a6c224838f071a1a2c01687351e5611443d64009800e004400b8aa7000a002427e8aa500a2) (ReplayFast.packedGroup 1 0x20144003801100120004006800f07b211241c78013143e000c0058015154a113c54d800501420b5c1bb81c700d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22201 : (runProg 6 (evenMask 217) (s22201,get4 s22201 0) p22201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h72 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4514 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R (R Z5497 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1879,Z6430,Z1879,Z1879⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4859 u72 72) u96 96),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1172,(R Z5716 u96 96),Z1172,Z1172⟩,⟨(R u43 Z2224 43),Z6786,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3283 64)⟩,⟨⟨Z475,(R Z5088 u78 78),Z475,Z475⟩,⟨(R u92 Z1347 92),Z6000,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2360 109),(R Z7037 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3550⟩,⟨⟨Z775,(R Z5258 u96 96),Z775,Z775⟩,⟨Z1580,Z6206,Z1580,Z1580⟩,⟨(R u113 Z2614 113),Z7496,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4644 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1103 30),(R Z5550 u96 96),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u104 Z1981 104),Z6488,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2987⟩,⟨⟨Z262,(R (R (R Z4903 u62 62) u72 72) u126 126),Z262,Z262⟩,⟨Z1189,(R Z5773 u96 96),Z1189,Z1189⟩,⟨(R u107 Z2241 107),Z6822,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨Z512,(R Z5127 u78 78),Z512,Z512⟩,⟨(R u92 Z1395 92),Z6050,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u49 Z2496 49),(R Z7177 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩,⟨⟨Z883,(R (R Z5312 u62 62) u126 126),Z883,Z883⟩,⟨Z1612,(R Z6268 u16 16),Z1612,Z1612⟩,⟨(R u49 Z2693 49),Z7668,(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4741 u72 72) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5624,Z1127,Z1127⟩,⟨Z2048,Z6640,Z2048,Z2048⟩,(R u107 Z3042 107)⟩,⟨⟨Z308,Z4972,Z308,Z308⟩,⟨Z1218,(R (R Z5830 u62 62) u126 126),Z1218,Z1218⟩,⟨(R u107 Z2274 107),Z6910,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3439⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5159 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1503,(R Z6108 u16 16),Z1503,Z1503⟩,⟨(R u113 Z2520 113),(R Z7302 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3683⟩,⟨⟨Z941,(R Z5368 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6320,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2763 120),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4796 u72 72) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,(R Z5671 u96 96),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6726,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z359,(R Z5058 u78 78),Z359,Z359⟩,⟨Z1301,(R (R Z5868 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u109 Z2322 109),Z6946,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R u109 Z664 109),Z5211,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1530 30),Z6158,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u113 Z2552 113),Z7406,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩,⟨⟨Z995,Z5424,Z995,Z995⟩,⟨Z1780,Z6374,Z1780,Z1780⟩,(R u120 Z2822 120),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4546 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,(R (R Z5519 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u45 Z1892 45),Z6440,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4867 u72 72) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1177,(R (R Z5736 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u107 Z2228 107),Z6793,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩,⟨⟨Z484,(R Z5096 u78 78),Z484,Z484⟩,⟨(R Z1358 u94 94),Z6014,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7057 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3560⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5271 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1584,Z6222,Z1584,Z1584⟩,⟨Z2628,Z7507,Z2628,Z2628⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5575 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1988,Z6518,Z1988,Z1988⟩,(R Z2994 u126 126)⟩,⟨⟨Z270,(R (R (R Z4919 u62 62) u78 78) u126 126),Z270,Z270⟩,⟨Z1193,(R Z5782 u96 96),Z1193,Z1193⟩,⟨(R u43 Z2245 43),Z6831,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3394⟩,⟨⟨(R u107 Z542 107),(R (R Z5138 u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1443 92),Z6058,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u113 Z2507 113),Z7191,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z906,(R Z5329 u84 84),Z906,Z906⟩,⟨Z1616,(R Z6282 u16 16),Z1616,Z1616⟩,⟨(R u113 Z2713 113),Z7810,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R (R Z4044 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4754 u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,(R (R Z5645 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6676,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,Z3052⟩,⟨⟨Z321,(R (R Z5010 u62 62) u126 126),Z321,Z321⟩,⟨(R Z1225 u56 56),Z5842,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 Z2299 45),(R Z6919 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3460⟩,⟨⟨Z602,(R (R (R Z5170 u62 62) u78 78) u126 126),Z602,Z602⟩,⟨Z1510,Z6116,Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z7325 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩,⟨⟨Z959,(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),Z959,Z959⟩,⟨Z1742,Z6334,Z1742,Z1742⟩,(R u120 Z2776 120),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4806 u72 72),Z141,Z141⟩,⟨Z1155,(R (R Z5696 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2177,Z6761,Z2177,Z2177⟩,(R u64 Z3213 64)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5066 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨(R u109 Z2326 109),Z6964,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R Z693 u16 16),Z5223,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1540 30),(R Z6170 u16 16),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u113 Z2556 113),Z7418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z1002,Z5456,Z1002,Z1002⟩,⟨(R u107 Z1818 107),Z6388,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2833,(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5531,Z1095,Z1095⟩,⟨Z1939,Z6464,Z1939,Z1939⟩,Z2962⟩,⟨⟨(R u65 Z226 65),(R Z4880 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5750 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u107 Z2233 107),Z6802,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3339⟩,⟨⟨Z501,(R (R Z5105 u78 78) u96 96),Z501,Z501⟩,⟨(R Z1382 u28 28),Z6022,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7083,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,(R Z6240 u16 16),Z1588,Z1588⟩,⟨(R u120 Z2659 120),Z7558,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4702 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z5584 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z2018 u40 40),Z6610,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4935 u62 62) u126 126),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1197,(R (R Z5794 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u43 Z2249 43),Z6874,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3415⟩,⟨⟨(R u107 Z551 107),(R Z5147 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),Z6076,(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨(R u113 Z2511 113),Z7223,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩,⟨⟨Z928,(R (R (R Z5338 u62 62) u84 84) u126 126),Z928,Z928⟩,⟨(R Z1621 u96 96),Z6294,(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2720 113),Z4080⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u94 94),Z5657,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u120 (R u104 Z2092 104) 120),Z6690,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,(R u92 Z3093 92)⟩,⟨⟨(R Z347 u72 72),Z5024,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,(R (R Z5852 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u45 Z2311 45),(R Z6925 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3465⟩,⟨⟨Z613,(R (R (R Z5190 u62 62) u78 78) u126 126),Z613,Z613⟩,⟨(R Z1516 u94 94),Z6126,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2528 49),(R Z7338 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3715⟩,⟨⟨(R Z983 u84 84),(R Z5391 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1755,Z6342,Z1755,Z1755⟩,Z2804,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z161,(R Z4815 u72 72),Z161,Z161⟩,⟨Z1159,(R (R Z5705 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2203,(R Z6767 u16 16),Z2203,Z2203⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z437 65),(R (R Z5077 u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5970,Z1317,Z1317⟩,⟨(R u45 Z2330 45),Z6975,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3525⟩,⟨⟨(R Z748 u16 16),Z5234,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,Z6180,Z1572,Z1572⟩,⟨Z2575,Z7429,Z2575,Z2575⟩,Z3800⟩,⟨⟨Z1063,Z5475,Z1063,Z1063⟩,⟨Z1853,Z6396,Z1853,Z1853⟩,(R u120 Z2870 120),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4614 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,(R Z5544 u96 96),Z1099,Z1099⟩,⟨(R Z1965 u40 40),Z6478,(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2975⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R Z5765 u96 96),Z1185,Z1185⟩,⟨(R u107 Z2237 107),Z6813,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3372⟩,⟨⟨(R Z508 u78 78),(R Z5116 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1387 92),(R Z6038 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2484 u128 128),Z7111,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1592,(R Z6250 u16 16),Z1592,Z1592⟩,⟨(R u120 Z2671 120),Z7608,(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4724 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1115 30),(R (R Z5606 u62 62) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u104 Z2029 104),Z6620,(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4950 u62 62) u84 84) u126 126),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1207,(R (R Z5814 u62 62) u126 126),Z1207,Z1207⟩,⟨(R u107 Z2269 107),(R Z6885 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩,⟨⟨Z559,(R (R Z5151 u78 78) u96 96),Z559,Z559⟩,⟨Z1466,Z6094,Z1466,Z1466⟩,⟨(R u113 Z2516 113),(R Z7294 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5350 u62 62) u84 84) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 (R u30 Z1629 30) 64),Z6302,(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,Z2734,Z4102⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4786 u72 72) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u94 94),(R Z5664 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z351 u72 72),(R (R Z5045 u62 62) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1279,(R (R Z5860 u62 62) u126 126),Z1279,Z1279⟩,⟨(R u109 Z2316 109),Z6934,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3491⟩,⟨⟨(R u109 Z657 109),(R Z5197 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1521 30),Z6142,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u49 Z2532 49),(R Z7392 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3733⟩,⟨⟨Z988,(R Z5409 u84 84),Z988,Z988⟩,⟨Z1774,Z6358,Z1774,Z1774⟩,(R u120 Z2818 120),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4836 u62 62) u72 72) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1166,(R Z5711 u96 96),Z1166,Z1166⟩,⟨(R u43 Z2212 43),Z6780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3263⟩,⟨⟨Z459,(R (R Z5082 u78 78) u84 84),Z459,Z459⟩,⟨(R u92 Z1335 92),Z5978,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2336 45),Z7012,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3543⟩,⟨⟨Z758,(R Z5248 u96 96),Z758,Z758⟩,⟨Z1576,Z6188,Z1576,Z1576⟩,⟨(R u49 Z2591 49),Z7464,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3817⟩,⟨⟨Z1070,(R (R Z5486 u62 62) u126 126),Z1070,Z1070⟩,⟨(R Z1863 u40 40),Z6418,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u120 (R u104 Z2878 104) 120),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4520,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1082,(R (R Z5501 u62 62) u126 126),Z1082,Z1082⟩,⟨(R u104 Z1881 104),Z6432,(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2893⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4860 u72 72) u96 96),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1173,Z5719,Z1173,Z1173⟩,⟨(R u43 Z2225 43),Z6788,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨Z478,(R Z5089 u78 78),Z478,Z478⟩,⟨(R u92 Z1348 92),Z6002,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3551⟩,⟨⟨Z776,(R (R Z5266 u62 62) u126 126),Z776,Z776⟩,⟨Z1581,Z6214,Z1581,Z1581⟩,⟨(R u113 Z2616 113),Z7497,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1104 30),(R (R Z5557 u62 62) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u104 Z1982 104),Z6502,(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2988⟩,⟨⟨Z263,(R (R Z4905 u78 78) u84 84),Z263,Z263⟩,⟨Z1190,(R Z5776 u96 96),Z1190,Z1190⟩,⟨Z2242,Z6824,Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u43 Z519 43),(R (R Z5128 u78 78) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,Z6052,Z1397,Z1397⟩,⟨(R u49 Z2499 49),(R Z7180 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3635⟩,⟨⟨Z894,(R (R (R Z5325 u62 62) u84 84) u126 126),Z894,Z894⟩,⟨Z1613,(R Z6276 u16 16),Z1613,Z1613⟩,⟨(R u49 Z2694 49),Z7669,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4745 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5630 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u104 Z2077 104),Z6642,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u107 Z3044 107)⟩,⟨⟨Z309,(R (R Z4977 u62 62) u126 126),Z309,Z309⟩,⟨Z1222,(R (R Z5835 u62 62) u126 126),Z1222,Z1222⟩,⟨(R u107 Z2275 107),Z6913,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3451⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5163 u62 62) u78 78) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1506,Z6110,Z1506,Z1506⟩,⟨(R u113 Z2521 113),(R Z7303 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩,⟨⟨Z954,(R (R (R Z5371 u62 62) u84 84) u126 126),Z954,Z954⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6322,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2764 120),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1152,(R (R Z5678 u62 62) u126 126),Z1152,Z1152⟩,⟨Z2155,(R Z6732 u16 16),Z2155,Z2155⟩,(R u109 Z3151 109)⟩,⟨⟨Z365,(R Z5059 u78 78),Z365,Z365⟩,⟨Z1304,(R (R Z5872 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z6947,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R Z665 u78 78),Z5214,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1531 30),Z6160,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u113 Z2553 113),Z7408,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩,⟨⟨Z996,(R (R Z5429 u62 62) u126 126),Z996,Z996⟩,⟨Z1781,Z6382,Z1781,Z1781⟩,(R u120 Z2823 120),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4548 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z5521,Z1091,Z1091⟩,⟨(R u109 Z1918 109),Z6442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2942⟩,⟨⟨(R u1 Z206 1),(R Z4870 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1178,Z5740,Z1178,Z1178⟩,⟨(R u107 Z2229 107),Z6794,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3326⟩,⟨⟨Z489,(R Z5099 u78 78),Z489,Z489⟩,⟨Z1360,Z6016,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3561⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z5272 u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1585,Z6226,Z1585,Z1585⟩,⟨Z2648,Z7542,Z2648,Z2648⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4698,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5576,Z1108,Z1108⟩,⟨Z1994,Z6522,Z1994,Z1994⟩,(R Z2997 u126 126)⟩,⟨⟨Z272,Z4923,Z272,Z272⟩,⟨Z1194,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1194,Z1194⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3395⟩,⟨⟨(R u107 Z545 107),(R Z5142 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1449 92),Z6070,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3652⟩,⟨⟨Z908,(R Z5331 u84 84),Z908,Z908⟩,⟨Z1617,(R Z6284 u16 16),Z1617,Z1617⟩,(R u113 Z2714 113),(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,(R (R Z5650 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u104 Z2086 104),Z6678,(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u64 Z3063 64)⟩,⟨⟨Z340,(R Z5012 u96 96),Z340,Z340⟩,⟨(R Z1227 u56 56),Z5844,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z2306 45),(R Z6920 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3462⟩,⟨⟨(R u92 Z603 92),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1513 u94 94),Z6118,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2525 49),(R Z7327 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨Z960,(R (R Z5381 u84 84) u96 96),Z960,Z960⟩,⟨Z1743,Z6336,Z1743,Z1743⟩,(R Z2785 u126 126),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4810 u72 72),Z158,Z158⟩,⟨Z1156,Z5697,Z1156,Z1156⟩,⟨Z2178,(R Z6764 u16 16),Z2178,Z2178⟩,(R u64 Z3220 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5067 u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u30 Z1312 30),Z5960,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2327 109),Z6966,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨Z724,Z5224,Z724,Z724⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6172 u16 16),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u113 Z2557 113),Z7419,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z1005,(R (R Z5462 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u107 Z1830 107),Z6390,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2839,(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5532 u96 96),Z1096,Z1096⟩,⟨Z1943,Z6466,Z1943,Z1943⟩,(R Z2968 u62 62)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4881 u62 62) u72 72) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1182,(R (R Z5752 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u107 Z2234 107),Z6803,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩,⟨⟨Z505,(R Z5107 u78 78),Z505,Z505⟩,⟨(R Z1383 u28 28),Z6032,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2435,Z7095,Z2435,Z2435⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5283 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,(R Z6242 u16 16),Z1589,Z1589⟩,⟨(R u120 Z2660 120),Z7571,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4703 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1112 30),(R (R Z5586 u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2020 u40 40),Z6612,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z296 u72 72),(R Z4938 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1198,(R (R Z5805 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u43 Z2250 43),Z6875,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3417⟩,⟨⟨(R u107 Z556 107),(R (R Z5148 u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u92 Z1462 92) u96 96),Z6084,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u113 Z2512 113),Z7231,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3660⟩,⟨⟨Z929,(R Z5343 u84 84),Z929,Z929⟩,⟨(R Z1622 u96 96),Z6296,(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u113 Z2725 113),Z4088⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4774 u72 72) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z5658,Z1144,Z1144⟩,⟨(R u104 (R Z2097 u72 72) 104),Z6694,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,(R u92 Z3098 92)⟩,⟨⟨(R Z348 u72 72),(R (R Z5027 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1275,Z5854,Z1275,Z1275⟩,⟨(R u45 Z2312 45),(R Z6928 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3467⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1517 u94 94),Z6128,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2529 49),(R Z7339 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5395 u62 62) u84 84) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,Z2807,(R (R (R Z4183 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z162,(R (R Z4816 u72 72) u96 96),Z162,Z162⟩,⟨Z1160,(R (R Z5707 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2204,(R Z6771 u16 16),Z2204,Z2204⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1324 30),Z5972,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3539⟩,⟨⟨(R Z749 u16 16),Z5236,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,Z6182,Z1573,Z1573⟩,⟨(R u49 Z2576 49),Z7430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3810⟩,⟨⟨Z1064,Z5478,Z1064,Z1064⟩,⟨(R Z1858 u40 40),Z6402,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u120 (R u104 Z2872 104) 120),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4616 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1100 30),(R Z5546 u96 96),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1967 u40 40),Z6480,(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2976⟩,⟨⟨Z247,(R Z4895 u72 72),Z247,Z247⟩,⟨Z1186,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1186,Z1186⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3373⟩,⟨⟨Z509,(R Z5119 u78 78),Z509,Z509⟩,⟨(R u92 Z1388 92),(R Z6040 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2490 49),Z7115,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3603⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5304,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1609,(R Z6252 u16 16),Z1609,Z1609⟩,⟨(R Z2678 u84 84),Z7614,(R Z2678 u84 84),(R Z2678 u84 84)⟩,(R (R Z3979 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4730 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R Z5609 u96 96),Z1122,Z1122⟩,⟨(R u104 Z2032 104),Z6624,(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u107 Z3035 107)⟩,⟨⟨Z300,Z4957,Z300,Z300⟩,⟨Z1209,(R (R Z5816 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u107 Z2270 107),(R Z6901 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨Z565,(R (R Z5154 u78 78) u96 96),Z565,Z565⟩,⟨(R u30 Z1467 30),Z6096,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u113 Z2517 113),(R Z7295 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R Z933 u84 84),(R Z5351 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u64 Z1634 64),Z6304,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R (R Z2756 u56 56) u62 62),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4789 u72 72) u84 84) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5665 u96 96),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6716,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z352,(R (R Z5049 u62 62) u126 126),Z352,Z352⟩,⟨Z1281,(R (R Z5862 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u109 Z2317 109),Z6938,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3493⟩,⟨⟨(R u109 Z659 109),(R (R Z5198 u84 84) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1522 30),Z6150,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2549 113),(R Z7393 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3735⟩,⟨⟨Z990,(R (R (R Z5410 u62 62) u84 84) u126 126),Z990,Z990⟩,⟨Z1775,Z6360,Z1775,Z1775⟩,(R u120 Z2819 120),(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4839 u72 72) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1167,(R Z5712 u96 96),Z1167,Z1167⟩,⟨(R u43 Z2214 43),Z6781,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3270 64)⟩,⟨⟨Z463,(R (R Z5083 u78 78) u84 84),Z463,Z463⟩,⟨(R u92 Z1336 92),Z5984,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2338 45),Z7018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3545⟩,⟨⟨Z772,Z5255,Z772,Z772⟩,⟨Z1577,Z6190,Z1577,Z1577⟩,⟨(R u113 Z2602 113),Z7470,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3823⟩,⟨⟨Z1071,Z5487,Z1071,Z1071⟩,⟨(R u104 Z1870 104),Z6420,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u120 Z2879 120),(R (R Z4506 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1083,(R (R Z5506 u62 62) u126 126),Z1083,Z1083⟩,⟨(R u104 Z1882 104),Z6434,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z194,(R (R Z4861 u72 72) u96 96),Z194,Z194⟩,⟨Z1175,(R (R Z5723 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u107 Z2226 107),Z6789,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3317⟩,⟨⟨Z480,(R Z5090 u78 78),Z480,Z480⟩,⟨(R u92 Z1349 92),Z6010,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7054 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3553⟩,⟨⟨Z810,Z5267,Z810,Z810⟩,⟨Z1582,Z6218,Z1582,Z1582⟩,⟨(R u113 Z2617 113),Z7504,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4668 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5564 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u104 Z1984 104),Z6506,(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2992⟩,⟨⟨Z267,(R (R Z4911 u78 78) u96 96),Z267,Z267⟩,⟨Z1191,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1191,Z1191⟩,⟨(R u43 Z2243 43),Z6825,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3388⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,Z6054,Z1412,Z1412⟩,⟨(R u49 Z2505 49),(R Z7184 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨Z904,(R Z5327 u84 84),Z904,Z904⟩,⟨Z1614,(R Z6278 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2708 113),Z7678,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5636 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u120 (R u104 Z2078 104) 120),Z6646,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R u107 Z3045 107)⟩,⟨⟨Z310,(R (R Z4989 u62 62) u126 126),Z310,Z310⟩,⟨(R Z1223 u56 56),(R (R Z5837 u62 62) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2276 107),(R Z6917 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3452⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5166 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1507,Z6112,Z1507,Z1507⟩,⟨Z2522,(R Z7320 u16 16),Z2522,Z2522⟩,Z3686⟩,⟨⟨Z957,(R Z5372 u84 84),Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6330,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2772 120),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4799 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,(R (R Z5685 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2175,Z6752,Z2175,Z2175⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5061 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1305,Z5953,Z1305,Z1305⟩,⟨(R u109 Z2324 109),Z6955,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨(R u30 Z679 30),(R (R Z5220 u62 62) u126 126),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1533 30),Z6162,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u113 Z2554 113),Z7411,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3760⟩,⟨⟨Z999,(R (R Z5441 u62 62) u126 126),Z999,Z999⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,Z2828,(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z5522 u96 96),Z1093,Z1093⟩,⟨(R u109 Z1924 109),Z6444,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),(R Z4873 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,(R (R Z5741 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u107 Z2230 107),Z6798,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3328⟩,⟨⟨Z495,(R (R (R Z5100 u62 62) u78 78) u126 126),Z495,Z495⟩,⟨Z1371,Z6018,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7069,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3572⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z5274 u96 96),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1586,(R Z6234 u16 16),Z1586,Z1586⟩,⟨(R Z2650 u56 56),Z7544,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4700,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1109 30),Z5578,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1996,Z6524,Z1996,Z1996⟩,Z2999⟩,⟨⟨Z273,(R Z4927 u96 96),Z273,Z273⟩,⟨Z1195,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1195,Z1195⟩,⟨(R u43 Z2247 43),Z6859,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3399⟩,⟨⟨(R u107 Z547 107),(R Z5143 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1455 92),Z6072,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3653⟩,⟨⟨Z926,(R Z5333 u84 84),Z926,Z926⟩,⟨Z1618,(R Z6286 u16 16),Z1618,Z1618⟩,(R u113 Z2718 113),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4759 u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R Z5652 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6680,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,Z3080⟩,⟨⟨Z343,(R (R (R Z5019 u62 62) u96 96) u126 126),Z343,Z343⟩,⟨(R u120 Z1231 120),(R (R Z5845 u62 62) u126 126),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z2308 45),(R Z6921 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3463⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1514 u94 94),Z6120,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2526 49),(R Z7328 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨Z962,(R Z5384 u84 84),Z962,Z962⟩,⟨Z1744,Z6338,Z1744,Z1744⟩,Z2787,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4811 u62 62) u72 72) u126 126),Z159,Z159⟩,⟨Z1157,Z5699,Z1157,Z1157⟩,⟨Z2201,(R Z6765 u16 16),Z2201,Z2201⟩,Z3237⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1313 30),Z5962,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2328 109),Z6967,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3521⟩,⟨⟨(R Z746 u16 16),(R Z5225 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u30 Z1544 30) u62 62),Z6174,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u113 Z2558 113),Z7426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨Z1008,Z5463,Z1008,Z1008⟩,⟨Z1833,Z6392,Z1833,Z1833⟩,(R u120 Z2867 120),(R (R Z4464 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4600,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1097 30),(R (R Z5540 u62 62) u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1962,Z6468,Z1962,Z1962⟩,Z2970⟩,⟨⟨(R u65 Z232 65),(R Z4886 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1183,(R Z5758 u96 96),Z1183,Z1183⟩,⟨(R u107 Z2235 107),Z6806,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3355⟩,⟨⟨(R Z506 u78 78),(R Z5108 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1384 u28 28),Z6034,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7103,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3598⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5290 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,(R Z6244 u16 16),Z1590,Z1590⟩,⟨(R u120 Z2665 120),Z7574,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4704 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1113 30),(R (R Z5596 u62 62) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2021 u40 40),Z6616,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4942 u84 84) u96 96),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1201,Z5806,Z1201,Z1201⟩,⟨(R u43 Z2251 43),Z6878,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3418⟩,⟨⟨(R u107 Z557 107),(R (R Z5149 u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),Z6088,(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨(R u113 Z2513 113),Z7234,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩,⟨⟨(R Z930 u84 84),(R Z5345 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1623 u96 96),Z6298,(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u113 Z2726 113),Z4092⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4781 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u94 94),(R (R Z5661 u62 62) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6696,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z349 u72 72),(R (R Z5034 u62 62) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1276,(R (R Z5855 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u109 Z2313 109),(R Z6930 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨(R u45 Z628 45),(R Z5194 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,Z6138,Z1518,Z1518⟩,⟨(R u49 Z2530 49),(R Z7349 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5401 u62 62) u84 84) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1768,Z6352,Z1768,Z1768⟩,(R u120 Z2815 120),(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4823 u72 72),Z164,Z164⟩,⟨Z1161,(R Z5708 u96 96),Z1161,Z1161⟩,⟨Z2205,(R Z6774 u16 16),Z2205,Z2205⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z5079 u78 78) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1325 30),Z5974,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2333 45),Z6978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3540⟩,⟨⟨Z750,(R (R Z5245 u62 62) u126 126),Z750,Z750⟩,⟨Z1574,Z6184,Z1574,Z1574⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3813⟩,⟨⟨Z1065,(R (R Z5479 u62 62) u126 126),Z1065,Z1065⟩,⟨(R Z1859 u40 40),Z6404,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u120 Z2873 120),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5548 u96 96),Z1101,Z1101⟩,⟨(R Z1969 u40 40),Z6484,(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2982⟩,⟨⟨Z260,(R (R (R Z4896 u62 62) u72 72) u126 126),Z260,Z260⟩,⟨Z1187,(R Z5771 u96 96),Z1187,Z1187⟩,⟨(R u107 Z2239 107),Z6818,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3375⟩,⟨⟨(R Z510 u78 78),(R Z5121 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1391 92),Z6044,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u49 Z2491 49),(R Z7173 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3604⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5305 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R Z6264 u16 16),Z1610,Z1610⟩,⟨(R u49 Z2682 49),Z7623,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4732 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1124,Z1124⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,(R u107 Z3037 107)⟩,⟨⟨Z304,(R (R Z4964 u62 62) u126 126),Z304,Z304⟩,⟨Z1213,(R (R Z5826 u62 62) u126 126),Z1213,Z1213⟩,⟨(R u107 Z2271 107),Z6904,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3436⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1468 30),Z6102,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u113 Z2518 113),(R Z7296 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩,⟨⟨Z934,(R (R (R Z5361 u62 62) u84 84) u126 126),Z934,Z934⟩,⟨(R u64 (R u30 Z1640 30) 64),Z6306,(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,(R Z2757 u56 56),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4791 u72 72) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,(R Z5667 u96 96),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6719,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z354,(R (R Z5054 u62 62) u126 126),Z354,Z354⟩,⟨Z1284,(R (R Z5866 u62 62) u126 126),Z1284,Z1284⟩,⟨(R u109 Z2320 109),Z6941,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1525 30),Z6152,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2550 113),Z7399,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3737⟩,⟨⟨Z992,(R (R (R Z5415 u62 62) u84 84) u126 126),Z992,Z992⟩,⟨Z1778,Z6370,Z1778,Z1778⟩,(R u120 Z2820 120),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4847 u62 62) u72 72) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1168,(R Z5714 u96 96),Z1168,Z1168⟩,⟨(R u43 Z2216 43),Z6782,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3271 64)⟩,⟨⟨Z471,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z471,Z471⟩,⟨(R u92 Z1337 92),Z5986,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2356 109),Z7027,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3546⟩,⟨⟨Z773,(R (R Z5256 u62 62) u126 126),Z773,Z773⟩,⟨Z1578,Z6202,Z1578,Z1578⟩,⟨(R u113 Z2605 113),Z7479,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3830⟩,⟨⟨Z1072,(R (R Z5492 u62 62) u126 126),Z1072,Z1072⟩,⟨(R u104 Z1875 104),Z6422,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (R u104 Z2882 104) 120),(R (R Z4508 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4532,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1089,(R (R Z5508 u62 62) u126 126),Z1089,Z1089⟩,⟨Z1887,Z6438,Z1887,Z1887⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1176,(R (R Z5730 u62 62) u126 126),Z1176,Z1176⟩,⟨(R u107 Z2227 107),Z6790,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3322⟩,⟨⟨Z483,(R Z5094 u78 78),Z483,Z483⟩,⟨Z1353,Z6012,Z1353,Z1353⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3557⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z5270 u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1583,Z6220,Z1583,Z1583⟩,⟨Z2626,Z7505,Z2626,Z2626⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4688 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1106 30),(R (R Z5570 u62 62) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z1985 104),Z6514,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R Z2993 u126 126)⟩,⟨⟨Z268,(R Z4912 u78 78),Z268,Z268⟩,⟨Z1192,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1192,Z1192⟩,⟨(R u43 Z2244 43),Z6826,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3392⟩,⟨⟨(R u43 Z531 43),(R Z5137 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1442 92),Z6056,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2506 113),(R Z7186 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨Z905,(R Z5328 u84 84),Z905,Z905⟩,⟨Z1615,(R Z6280 u16 16),Z1615,Z1615⟩,⟨(R u113 Z2712 113),Z7683,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R (R (R Z4042 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R (R Z5641 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u120 (R u104 Z2081 104) 120),Z6674,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,Z3047⟩,⟨⟨Z320,(R (R Z5000 u62 62) u126 126),Z320,Z320⟩,⟨(R Z1224 u56 56),(R (R Z5841 u62 62) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u107 Z2278 107),(R Z6918 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3454⟩,⟨⟨(R u92 Z599 92),(R Z5169 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1509,Z6114,Z1509,Z1509⟩,⟨(R u49 Z2523 49),(R Z7321 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3688⟩,⟨⟨Z958,(R (R Z5373 u84 84) u96 96),Z958,Z958⟩,⟨Z1731,Z6332,Z1731,Z1731⟩,(R u120 Z2773 120),(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4802 u72 72),Z139,Z139⟩,⟨Z1154,(R (R Z5691 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2176,Z6756,Z2176,Z2176⟩,Z3211⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5063 u78 78) u96 96),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1306,Z5956,Z1306,Z1306⟩,⟨(R u109 Z2325 109),Z6959,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u30 Z688 30),Z5221,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1536 30),Z6164,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3761⟩,⟨⟨Z1001,(R (R Z5452 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z6386,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2831,(R (R Z4415 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4572 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,(R (R Z5530 u62 62) u126 126),Z1094,Z1094⟩,⟨(R u109 Z1925 109),Z6452,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2956⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,(R (R Z5745 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u107 Z2232 107),Z6801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3337⟩,⟨⟨Z500,(R Z5101 u78 78),Z500,Z500⟩,⟨(R Z1381 u28 28),Z6020,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7078,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3574⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z5275 u62 62) u96 96) u126 126),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1587,(R Z6236 u16 16),Z1587,Z1587⟩,⟨(R Z2651 u56 56),Z7557,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4701 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1110 30),(R (R Z5579 u62 62) u126 126),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2017 u40 40),Z6604,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4930,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1196,Z5790,Z1196,Z1196⟩,⟨(R u43 Z2248 43),Z6861,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3412⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6074,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u113 Z2510 113),Z7220,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3654⟩,⟨⟨Z927,(R Z5337 u84 84),Z927,Z927⟩,⟨(R Z1619 u96 96),(R Z6288 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u113 Z2719 113),Z4054⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u72 72) u78 78),Z88,Z88⟩,⟨(R Z1142 u94 94),(R Z5653 u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u120 (R u104 Z2089 104) 120),Z6682,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,(R u92 Z3087 92)⟩,⟨⟨Z346,Z5023,Z346,Z346⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z5850 u62 62) u126 126),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2310 45),(R Z6924 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩,⟨⟨(R u92 Z608 92),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1515 u94 94),Z6124,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2527 49),(R Z7330 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3712⟩,⟨⟨Z981,(R (R (R Z5388 u62 62) u84 84) u126 126),Z981,Z981⟩,⟨Z1754,Z6340,Z1754,Z1754⟩,Z2801,(R (R (R Z4181 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z160,(R Z4813 u72 72),Z160,Z160⟩,⟨Z1158,(R (R Z5700 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2202,(R Z6766 u16 16),Z2202,Z2202⟩,Z3252⟩,⟨⟨(R u1 Z423 1),(R (R Z5075 u78 78) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1314 30),(R Z5968 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2329,Z6969,Z2329,Z2329⟩,Z3524⟩,⟨⟨(R Z747 u16 16),(R (R Z5233 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u30 Z1545 30) u62 62),Z6178,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨Z2574,Z7427,Z2574,Z2574⟩,Z3773⟩,⟨⟨Z1042,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1042,Z1042⟩,⟨Z1837,Z6394,Z1837,Z1837⟩,(R u120 (R u104 Z2869 104) 120),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z5541,Z1098,Z1098⟩,⟨(R Z1964 u40 40),Z6476,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R Z2971 u62 62)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1184,Z1184⟩,⟨(R u107 Z2236 107),Z6810,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3357⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5113 u62 62) u78 78) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1385 u28 28),Z6036,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u104 Z2476 104),Z7110,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3601⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5296 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R Z6248 u16 16),Z1591,Z1591⟩,⟨(R u120 Z2666 120),Z7576,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3887⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5600,Z1114,Z1114⟩,⟨Z2022,Z6618,Z2022,Z2022⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z298 u78 78),(R Z4946 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1206,(R (R Z5809 u62 62) u126 126),Z1206,Z1206⟩,⟨(R u43 Z2252 43),Z6884,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3432⟩,⟨⟨(R u107 Z558 107),(R (R Z5150 u78 78) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),Z6092,(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u113 Z2515 113),Z7246,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R Z931 u84 84),(R Z5346 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u30 Z1627 30),Z6300,(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2731,Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1146 u94 94),Z5662,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6702,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3105⟩,⟨⟨(R Z350 u72 72),(R (R Z5040 u62 62) u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1278,Z5856,Z1278,Z1278⟩,⟨(R u109 Z2314 109),Z6933,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨(R u45 Z634 45),(R Z5195 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1520 30),Z6140,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2531 49),(R Z7373 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3724⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,Z6356,Z1771,Z1771⟩,(R u120 Z2817 120),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R (R Z4824 u62 62) u72 72) u126 126),Z176,Z176⟩,⟨Z1164,(R Z5709 u96 96),Z1164,Z1164⟩,⟨Z2206,Z6779,Z2206,Z2206⟩,(R Z3262 u128 128)⟩,⟨⟨Z455,(R (R Z5080 u78 78) u84 84),Z455,Z455⟩,⟨(R u30 Z1326 30),Z5976,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2334 45),Z6980,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3542⟩,⟨⟨Z755,Z5247,Z755,Z755⟩,⟨Z1575,Z6186,Z1575,Z1575⟩,⟨(R u49 Z2588 49),Z7463,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3816⟩,⟨⟨Z1068,Z5485,Z1068,Z1068⟩,⟨(R Z1862 u40 40),Z6406,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u120 (R u104 Z2876 104) 120),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R (R (R Z5549 u62 62) u96 96) u126 126),Z1102,Z1102⟩,⟨(R u104 Z1973 104),Z6486,(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2986⟩,⟨⟨Z261,(R (R (R Z4901 u62 62) u72 72) u126 126),Z261,Z261⟩,⟨Z1188,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1188,Z1188⟩,⟨(R u107 Z2240 107),Z6821,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3376⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1394 92),Z6048,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u49 Z2495 49),(R Z7175 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5310 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z6266 u16 16),Z1611,Z1611⟩,⟨(R u49 Z2688 49),Z7628,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4733 u72 72) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R (R Z5623 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2041,Z6638,Z2041,Z2041⟩,(R u107 Z3041 107)⟩,⟨⟨Z307,Z4970,Z307,Z307⟩,⟨Z1215,Z5829,Z1215,Z1215⟩,⟨(R u107 Z2272 107),Z6905,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩,⟨⟨(R Z587 u16 16),(R (R Z5156 u78 78) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1471 30),Z6104,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2519 113),(R Z7299 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3682⟩,⟨⟨Z936,(R (R Z5363 u84 84) u96 96),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6318,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2760 u56 56) u62 62),Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4793 u72 72) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1150,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6724,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z356,(R (R Z5056 u62 62) u126 126),Z356,Z356⟩,⟨Z1287,Z5867,Z1287,Z1287⟩,⟨(R u109 Z2321 109),Z6942,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R u109 Z663 109),(R Z5207 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1527 30),Z6154,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u113 Z2551 113),Z7403,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩,⟨⟨Z993,(R (R (R Z5417 u62 62) u84 84) u126 126),Z993,Z993⟩,⟨Z1779,Z6372,Z1779,Z1779⟩,(R u120 Z2821 120),(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4857 u62 62) u72 72) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1171,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1171,Z1171⟩,⟨(R u43 Z2223 43),Z6785,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3274 64)⟩,⟨⟨Z472,(R (R Z5087 u78 78) u84 84),Z472,Z472⟩,⟨Z1342,Z5998,Z1342,Z1342⟩,⟨(R u109 Z2357 109),Z7032,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3547⟩,⟨⟨Z774,Z5257,Z774,Z774⟩,⟨Z1579,Z6204,Z1579,Z1579⟩,⟨(R u113 Z2613 113),Z7480,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3842⟩,⟨⟨Z1076,Z5496,Z1076,Z1076⟩,⟨(R u104 Z1876 104),Z6424,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (R u104 Z2885 104) 120),Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22201 ok22201)
