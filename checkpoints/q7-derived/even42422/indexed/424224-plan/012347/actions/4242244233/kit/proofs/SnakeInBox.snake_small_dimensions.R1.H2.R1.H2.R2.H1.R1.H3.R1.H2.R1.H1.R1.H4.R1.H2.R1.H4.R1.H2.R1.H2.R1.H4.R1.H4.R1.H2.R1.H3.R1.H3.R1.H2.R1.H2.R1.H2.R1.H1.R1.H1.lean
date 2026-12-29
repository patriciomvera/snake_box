import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33766 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17625670865112) (lf 11704338502692) (lf 3589)) (node (lf 7614993) (lf 14592999467062) (lf 7614993) (lf 7614993)) (node (lf 13081309170838) (lf 7261196016713758) (lf 13081309170838) (lf 13081309170838)) (node (lf 60999) (lf 14526162438192) (lf 60999) (lf 60999))) (node (node (lf 4758337233296296964) (lf 202005) (lf 16377544472614) (lf 4758337233296296964)) (node (lf 14107824649) (lf 6415394811697168) (lf 14107824649) (lf 14107824649)) (node (lf 11122667827517468) (lf 28499290156) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 52837) (lf 9016838268655624) (lf 52837) (lf 52837))) (node (node (lf 7258857692533894) (lf 217409) (lf 16241715605554) (lf 7258857692533894)) (node (lf 14911036967) (lf 23393754136) (lf 14911036967) (lf 14911036967)) (node (lf 34410429616) (lf 34139077686) (lf 34410429616) (lf 34410429616)) (node (lf 17073763371208) (lf 9018488072980492) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 8139287) (lf 213375) (lf 8319482677219408) (lf 8139287)) (node (lf 15450533427) (lf 17065815596060) (lf 15450533427) (lf 15450533427)) (node (lf 11687544482203660) (lf 14519711049742) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 33870385) (lf 6203875992292366) (lf 33870385) (lf 33870385)))) (node (node (node (lf 83595) (lf 6886012574026480702) (lf 8597240898675748) (lf 83595)) (node (lf 5263726381306497570) (lf 17480969944128) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8739121705) (lf 12805191785512) (lf 8739121705) (lf 8739121705)) (node (lf 31765077) (lf 28371355704) (lf 31765077) (lf 31765077))) (node (node (lf 11279883) (lf 200999) (lf 22832771114) (lf 11279883)) (node (lf 6556273527833738) (lf 8949356815739920) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17062196783) (lf 6768204634420270) (lf 17062196783) (lf 17062196783)) (node (lf 118435) (lf 8314800089090056) (lf 118435) (lf 118435))) (node (node (lf 12853773) (lf 215375) (lf 34393323576) (lf 12853773)) (node (lf 25682075303) (lf 25809682456) (lf 25682075303) (lf 25682075303)) (node (lf 14595424355460) (lf 28504533056) (lf 14595424355460) (lf 14595424355460)) (node (lf 65918635) (lf 9018900389843980) (lf 65918635) (lf 65918635))) (node (node (lf 7656975881) (lf 13424765463576) (lf 7656975881) (lf 7656975881)) (node (lf 92725) (lf 48788508) (lf 92725) (lf 92725)) (node (lf 32132404879) (lf 14523739169812) (lf 32132404879) (lf 32132404879)) (node (lf 16271074901) (lf 8319473818849294) (lf 16271074901) (lf 16271074901)))) (node (node (node (lf 43324037) (lf 131713) (lf 17614231336996) (lf 43324037)) (node (lf 5298136284355380230) (lf 66684542) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8202774043) (lf 17479207775272) (lf 8202774043) (lf 8202774043)) (node (lf 63069) (lf 32804497468) (lf 63069) (lf 63069))) (node (node (lf 4829408839209325572) (lf 198961) (lf 8600952555753514) (lf 4829408839209325572)) (node (lf 8200149541) (lf 13214557419544) (lf 8200149541) (lf 8200149541)) (node (lf 25684700847) (lf 6556824327711796) (lf 25684700847) (lf 25684700847)) (node (lf 64344805) (lf 13074970472456) (lf 64344805) (lf 64344805))) (node (node (lf 14313150027912) (lf 215387) (lf 17623895038008) (lf 14313150027912)) (node (lf 6697148857535630) (lf 13215362726940) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5911824443228325896) (lf 34146942036) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29150799) (lf 13075507345420) (lf 29150799) (lf 29150799))) (node (node (lf 15481371) (lf 17948) (lf 15481371) (lf 15481371)) (node (lf 15718443541) (lf 12803044298782) (lf 15718443541) (lf 15718443541)) (node (lf 21271057) (lf 14525353983012) (lf 21271057) (lf 21271057)) (node (lf 16868812368052) (lf 12251946837012) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 39654023) (lf 198921) (lf 12116923801638) (lf 39654023)) (node (lf 14103629349) (lf 11976528377872) (lf 14103629349) (lf 14103629349)) (node (lf 17205419664554) (lf 17070915889192) (lf 17205419664554) (lf 17205419664554)) (node (lf 17209452237978) (lf 16383609986128) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 4865508142411944966) (lf 220471) (lf 16241447172144) (lf 4865508142411944966)) (node (lf 23801973389) (lf 12802238992408) (lf 23801973389) (lf 23801973389)) (node (lf 98881) (lf 34138553396) (lf 98881) (lf 98881)) (node (lf 61198023) (lf 9776971914252) (lf 61198023) (lf 61198023))) (node (node (lf 4973805503337735172) (lf 218023) (lf 16386939738172) (lf 4973805503337735172)) (node (lf 8737018385) (lf 34124353564) (lf 8737018385) (lf 8737018385)) (node (lf 8177644761352328) (lf 16246152157192) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17486886575278) (lf 8319473550413836) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 8138255) (lf 51206188) (lf 8138255) (lf 8138255)) (node (lf 93751) (lf 23395327006) (lf 93751) (lf 93751)) (node (lf 12504566293) (lf 16795915839526) (lf 12504566293) (lf 12504566293)) (node (lf 127609) (lf 8599300335509524) (lf 127609) (lf 127609))))) (node (node (node (node (lf 9739) (lf 33355323) (lf 8315216164049956) (lf 9739)) (node (lf 19799807113240) (lf 17480967322678) (lf 19799807113240) (lf 19799807113240)) (node (lf 16930540702870) (lf 7472852006637598) (lf 16930540702870) (lf 16930540702870)) (node (lf 111303) (lf 16795918460976) (lf 111303) (lf 111303))) (node (node (lf 20573393541) (lf 215325) (lf 8176265649489958) (lf 20573393541)) (node (lf 7931188747) (lf 6415532250651664) (lf 7931188747) (lf 7931188747)) (node (lf 8740697631) (lf 6415948594047022) (lf 8740697631) (lf 8740697631)) (node (lf 58983) (lf 9776435043336) (lf 58983) (lf 58983))) (node (node (lf 7259959083209862) (lf 202053) (lf 16241715607602) (lf 7259959083209862)) (node (lf 6319525391) (lf 6767926803721240) (lf 6319525391) (lf 6319525391)) (node (lf 67207856) (lf 25818595386) (lf 67207856) (lf 67207856)) (node (lf 33347194056) (lf 8174200575511564) (lf 33347194056) (lf 33347194056))) (node (node (lf 14429703) (lf 221567) (lf 8601235755161704) (lf 14429703)) (node (lf 5516420955041973266) (lf 14592710305820) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 106063) (lf 14523469160462) (lf 106063) (lf 106063)) (node (lf 12956659812966448) (lf 8314938333350926) (lf 12956659812966448) (lf 12956659812966448)))) (node (node (node (lf 6836920372497540) (lf 34560931519) (lf 14315683868708) (lf 6836920372497540)) (node (lf 24338844293) (lf 52528712) (lf 24338844293) (lf 24338844293)) (node (lf 16255314457) (lf 17478134029352) (lf 16255314457) (lf 16255314457)) (node (lf 31765017) (lf 31999188024) (lf 31765017) (lf 31765017))) (node (node (lf 53287563) (lf 208167) (lf 16790399774762) (lf 53287563)) (node (lf 8245948290253962) (lf 25807585296) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 17062194719) (lf 8949635720180782) (lf 17062194719) (lf 17062194719)) (node (lf 124611) (lf 11425702497288) (lf 124611) (lf 124611))) (node (node (lf 4902734445166467080) (lf 211285) (lf 16380765699128) (lf 4902734445166467080)) (node (lf 32128197295) (lf 7473263518194712) (lf 32128197295) (lf 32128197295)) (node (lf 101959) (lf 8740319682144328) (lf 101959) (lf 101959)) (node (lf 55915) (lf 7330462833860620) (lf 55915) (lf 55915))) (node (node (lf 14955017) (lf 42807320) (lf 14955017) (lf 14955017)) (node (lf 15718443571) (lf 17480549957660) (lf 15718443571) (lf 15718443571)) (node (lf 16383207117966) (lf 14526155098132) (lf 16383207117966) (lf 16383207117966)) (node (lf 6705586425683814452) (lf 11289874155540) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 51714693) (lf 33878593) (lf 8317827504185380) (lf 51714693)) (node (lf 5299825684776764422) (lf 6062176698642448) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16524273195) (lf 48788520) (lf 16524273195) (lf 16524273195)) (node (lf 63003) (lf 15971288404030) (lf 63003) (lf 63003))) (node (node (lf 19364385924) (lf 199987) (lf 12255703884848) (lf 19364385924)) (node (lf 14645748269) (lf 10878088920088) (lf 14645748269) (lf 14645748269)) (node (lf 34275686063) (lf 7050092735397940) (lf 34275686063) (lf 34275686063)) (node (lf 62245573) (lf 17610473238536) (lf 62245573) (lf 62245573))) (node (node (lf 13380115) (lf 197987) (lf 16380765699132) (lf 13380115)) (node (lf 8386960790473870) (lf 41434140) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31327621831) (lf 14518904167432) (lf 31327621831) (lf 31327621831)) (node (lf 29138479) (lf 16236615333900) (lf 29138479) (lf 29138479))) (node (node (lf 49102491) (lf 34134096924) (lf 49102491) (lf 49102491)) (node (lf 15717386773) (lf 14589757509662) (lf 15717386773) (lf 15717386773)) (node (lf 54891153) (lf 16383598451748) (lf 54891153) (lf 54891153)) (node (lf 31780407) (lf 19879981076) (lf 31780407) (lf 31780407)))) (node (node (node (lf 43851399) (lf 199949) (lf 8315628749348902) (lf 43851399)) (node (lf 7661178377) (lf 17061789054992) (lf 7661178377) (lf 7661178377)) (node (lf 8809174868251802) (lf 17488066179112) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 47645) (lf 16798746208360) (lf 47645) (lf 47645))) (node (node (lf 21378702983) (lf 210235) (lf 8176266991667248) (lf 21378702983)) (node (lf 16241464267940) (lf 14588952203288) (lf 16241464267940) (lf 16241464267940)) (node (lf 8740696625) (lf 8738530559816758) (lf 8740696625) (lf 8740696625)) (node (lf 62770855) (lf 6202638773266444) (lf 62770855) (lf 62770855))) (node (node (lf 28635900563) (lf 203659) (lf 17624968783932) (lf 28635900563)) (node (lf 5478632320136138768) (lf 13766999693340) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 40523) (lf 14522126453772) (lf 40523) (lf 40523)) (node (lf 29153873) (lf 8390117173024780) (lf 29153873) (lf 29153873))) (node (node (lf 25677344399) (lf 13217511014446) (lf 25677344399) (lf 25677344399)) (node (lf 8470687271) (lf 24200636446) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 28364535850) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271069753) (lf 9023436949084180) (lf 16271069753) (lf 16271069753))))) (node (node (node (node (lf 75397) (lf 66975467) (lf 12116655366180) (lf 75397)) (node (lf 26147) (lf 48842298) (lf 26147) (lf 26147)) (node (lf 7664855577) (lf 28495620126) (lf 7664855577) (lf 7664855577)) (node (lf 126675) (lf 14526162962482) (lf 126675) (lf 126675))) (node (node (lf 10464723799172) (lf 200993) (lf 9023164487094310) (lf 10464723799172)) (node (lf 5372024290913567754) (lf 8948807059921936) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17062723127) (lf 8738117169211438) (lf 17062723127) (lf 17062723127)) (node (lf 118501) (lf 8313700577454088) (lf 118501) (lf 118501))) (node (node (lf 6581132813) (lf 213321) (lf 8316592432643122) (lf 6581132813)) (node (lf 14910508559) (lf 6768201681630232) (lf 14910508559) (lf 14910508559)) (node (lf 104131) (lf 27697650746) (lf 104131) (lf 104131)) (node (lf 29152811) (lf 6204150601765900) (lf 29152811) (lf 29152811))) (node (node (lf 48050839) (lf 13426105548816) (lf 9023997979191400) (lf 48050839)) (node (lf 25146254995) (lf 13218583964700) (lf 25146254995) (lf 25146254995)) (node (lf 6020121941324106766) (lf 14525348215822) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32302643) (lf 6697144399978510) (lf 32302643) (lf 32302643)))) (node (node (node (lf 18092549) (lf 34291445439) (lf 16789594468388) (lf 18092549)) (node (lf 15692245060258) (lf 55658068) (lf 15692245060258) (lf 15692245060258)) (node (lf 16255308313) (lf 14592710305832) (lf 16255308313) (lf 16255308313)) (node (lf 56994457) (lf 28369779772) (lf 56994457) (lf 56994457))) (node (node (lf 44906123) (lf 203051) (lf 14316489177130) (lf 44906123)) (node (lf 6588487181) (lf 33323806736) (lf 6588487181) (lf 6588487181)) (node (lf 25954186911) (lf 26889195566) (lf 25954186911) (lf 25954186911)) (node (lf 27576869) (lf 11700579357704) (lf 27576869) (lf 27576869))) (node (node (lf 23794622089) (lf 218453) (lf 15970863194168) (lf 23794622089)) (node (lf 32123999911) (lf 28494047256) (lf 32123999911) (lf 32123999911)) (node (lf 60658375) (lf 8953899817431112) (lf 60658375) (lf 60658375)) (node (lf 31871060140) (lf 12250873095180) (lf 31871060140) (lf 31871060140))) (node (node (lf 20574709896) (lf 23128201244) (lf 20574709896) (lf 20574709896)) (node (lf 7126927893) (lf 54041628) (lf 7126927893) (lf 7126927893)) (node (lf 21274185) (lf 16383594257428) (lf 21274185) (lf 21274185)) (node (lf 32947153589) (lf 6203876797598740) (lf 32947153589) (lf 32947153589)))) (node (node (node (lf 6907426824589445) (lf 67498689) (lf 8390120394250276) (lf 6907426824589445)) (node (lf 12530342511750) (lf 6554757911556112) (lf 12530342511750) (lf 12530342511750)) (node (lf 5660817894048289818) (lf 17068231524392) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128733) (lf 14527778299972) (lf 128733) (lf 128733))) (node (node (lf 23123270276) (lf 208179) (lf 13080339181616) (lf 23123270276)) (node (lf 14641547789) (lf 6766277536267288) (lf 14641547789) (lf 14641547789)) (node (lf 34275683999) (lf 8950048842350644) (lf 34275683999) (lf 34275683999)) (node (lf 60132005) (lf 8175849306094600) (lf 60132005) (lf 60132005))) (node (node (lf 47000211) (lf 207203) (lf 15970863194172) (lf 47000211)) (node (lf 12869161) (lf 24441802780) (lf 12869161) (lf 12869161)) (node (lf 28104297097) (lf 14523467587592) (lf 28104297097) (lf 28104297097)) (node (lf 34288293551) (lf 8175849842965516) (lf 34288293551) (lf 34288293551))) (node (node (lf 3899402765) (lf 42810398) (lf 3899402765) (lf 3899402765)) (node (lf 32930883237) (lf 8737565265909790) (lf 32930883237) (lf 32930883237)) (node (lf 58963) (lf 28363485222) (lf 58963) (lf 58963)) (node (lf 65400551) (lf 13488899520532) (lf 65400551) (lf 65400551)))) (node (node (node (lf 6977933276680327) (lf 208141) (lf 13078997004326) (lf 6977933276680327)) (node (lf 6587435529) (lf 6132957760207888) (lf 6587435529) (lf 6587435529)) (node (lf 8202775069) (lf 24472742956) (lf 8202775069) (lf 8202775069)) (node (lf 48671) (lf 5005819820644360) (lf 48671) (lf 48671))) (node (node (lf 27824824975) (lf 199997) (lf 8388197859500080) (lf 27824824975)) (node (lf 16241464264844) (lf 6133920906631192) (lf 16241464264844) (lf 16241464264844)) (node (lf 17070649) (lf 8738942876680246) (lf 17070649) (lf 17070649)) (node (lf 119401) (lf 5851894561392652) (lf 119401) (lf 119401))) (node (node (lf 28635900549) (lf 215971) (lf 8319480261300286) (lf 28635900549)) (node (lf 25950509713) (lf 17477865592860) (lf 25950509713) (lf 25950509713)) (node (lf 21272133) (lf 28356669452) (lf 21272133) (lf 21272133)) (node (lf 29151793) (lf 9023985631160332) (lf 29151793) (lf 29151793))) (node (node (lf 25543126158) (lf 45696558) (lf 25543126158) (lf 25543126158)) (node (lf 5588619561984091158) (lf 24469072926) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 7755433910044820) (lf 15971283161130) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6777925770117427256) (lf 11429459545124) (lf 6777925770117427256) (lf 6777925770117427256))))) (node (node (node (node (lf 75399) (lf 17488499299514) (lf 12254093272100) (lf 75399)) (node (lf 91811) (lf 50364451) (lf 91811) (lf 91811)) (node (lf 16257413687) (lf 17065547159592) (lf 16257413687) (lf 16257413687)) (node (lf 126615) (lf 16383602121778) (lf 126615) (lf 126615))) (node (node (lf 13764334260868) (lf 204069) (lf 8174891796815914) (lf 13764334260868)) (node (lf 31587130027) (lf 8949219376785424) (lf 31587130027) (lf 31587130027)) (node (lf 8471211567) (lf 7471617203530798) (lf 8471211567) (lf 8471211567)) (node (lf 117411) (lf 11288262494216) (lf 117411) (lf 117411))) (node (node (lf 21242383) (lf 212301) (lf 31165806648) (lf 21242383)) (node (lf 23802500775) (lf 8949632767390744) (lf 23802500775) (lf 23802500775)) (node (lf 19171845) (lf 34140126266) (lf 19171845) (lf 19171845)) (node (lf 62248619) (lf 6696731814679564) (lf 62248619) (lf 62248619))) (node (node (lf 48053911) (lf 42803216) (lf 9023998784497774) (lf 48053911)) (node (lf 8527424343074466) (lf 47737884) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132931275) (lf 14521860114452) (lf 32132931275) (lf 32132931275)) (node (lf 64874163) (lf 16236883767310) (lf 64874163) (lf 64874163)))) (node (node (node (lf 18098693) (lf 17626477227198) (lf 15964957603876) (lf 18098693)) (node (lf 85543) (lf 65111672) (lf 85543) (lf 85543)) (node (lf 95803) (lf 13218583964712) (lf 95803) (lf 95803)) (node (lf 65385161) (lf 31165818428) (lf 65385161) (lf 65385161))) (node (node (lf 6047408653) (lf 210223) (lf 17615036643370) (lf 6047408653)) (node (lf 14641550885) (lf 20411594776) (lf 14641550885) (lf 14641550885)) (node (lf 34276212407) (lf 8951422426589230) (lf 34276212407) (lf 34276212407)) (node (lf 30722629) (lf 12112897269768) (lf 30722629) (lf 30722629))) (node (node (lf 28089588361) (lf 217431) (lf 16248963387448) (lf 28089588361)) (node (lf 25681546895) (lf 34131213336) (lf 25681546895) (lf 25681546895)) (node (lf 8106588688450694) (lf 33340059726) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245036) (lf 16236615331852) (lf 62245036) (lf 62245036))) (node (node (lf 29031214216) (lf 26221245468) (lf 29031214216) (lf 29031214216)) (node (lf 8202250773) (lf 66649116) (lf 8202250773) (lf 8202250773)) (node (lf 21274129) (lf 14522669618212) (lf 21274129) (lf 21274129)) (node (lf 17075377129684) (lf 11702191019028) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 6036999) (lf 205711) (lf 11704606938150) (lf 6036999)) (node (lf 8104935922943110) (lf 8947295231422480) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33738815147) (lf 52465704) (lf 33738815147) (lf 33738815147)) (node (lf 108187) (lf 16795923703876) (lf 108187) (lf 108187))) (node (node (lf 10615529999) (lf 213303) (lf 16791205081136) (lf 10615529999)) (node (lf 31856089771) (lf 21246262296) (lf 31856089771) (lf 31856089771)) (node (lf 8950050334534814) (lf 27696077876) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27577895) (lf 9023572777425928) (lf 27577895) (lf 27577895))) (node (node (lf 7121154581) (lf 205711) (lf 16248963387452) (lf 7121154581)) (node (lf 8737020457) (lf 27669319708) (lf 8737020457) (lf 8737020457)) (node (lf 31327621769) (lf 14525346642952) (lf 31327621769) (lf 31327621769)) (node (lf 34288279215) (lf 8316999649232908) (lf 34288279215) (lf 34288279215))) (node (node (lf 16005645) (lf 28505319464) (lf 16005645) (lf 16005645)) (node (lf 32796664996) (lf 6556271619103774) (lf 32796664996) (lf 32796664996)) (node (lf 124627) (lf 14527770435622) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 16787446986772) (lf 66973415) (lf 66973415)))) (node (node (node (lf 9808654857) (lf 213265) (lf 16789862903846) (lf 9808654857)) (node (lf 14103628297) (lf 8947707548285968) (lf 14103628297) (lf 14103628297)) (node (lf 8201198109) (lf 26888671276) (lf 8201198109) (lf 8201198109)) (node (lf 57782480) (lf 9638995040264) (lf 57782480) (lf 57782480))) (node (node (lf 23529856647) (lf 209815) (lf 8390122004863024) (lf 23529856647)) (node (lf 6589011471) (lf 8948670694709272) (lf 6589011471) (lf 6589011471)) (node (lf 17331155505) (lf 27696602166) (lf 17331155505) (lf 17331155505)) (node (lf 16267907625) (lf 11288800413708) (lf 16267907625) (lf 16267907625))) (node (node (lf 7471476828873860) (lf 201607) (lf 8319481066606660) (lf 7471476828873860)) (node (lf 25816292496) (lf 13217510218780) (lf 25816292496) (lf 25816292496)) (node (lf 21269005) (lf 15971275296780) (lf 21269005) (lf 21269005)) (node (lf 28627537) (lf 11289068849166) (lf 28627537) (lf 28627537))) (node (node (lf 17055261) (lf 17066632212532) (lf 17055261) (lf 17055261)) (node (lf 25683650199) (lf 7471889933956126) (lf 25683650199) (lf 25683650199)) (node (lf 45639) (lf 17620550615082) (lf 45639) (lf 45639)) (node (lf 9024343486091480) (lf 8385310030842916) (lf 9024343486091480) (lf 9024343486091480)))))) (node (node (node (node (node (lf 5637) (lf 17625670340824) (lf 6696735035905060) (lf 5637)) (node (lf 17054233) (lf 14594749278262) (lf 17054233) (lf 17054233)) (node (lf 16930540709030) (lf 7472302250819614) (lf 16930540709030) (lf 16930540709030)) (node (lf 60951) (lf 14527773057072) (lf 60951) (lf 60951))) (node (node (lf 20573393543) (lf 213273) (lf 17614499772454) (lf 20573393543)) (node (lf 5335924988247821320) (lf 23123220496) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 97855) (lf 8951422158153772) (lf 97855) (lf 97855)) (node (lf 58981) (lf 5780013451320328) (lf 58981) (lf 58981))) (node (node (lf 7259957204161670) (lf 219457) (lf 16379155083314) (lf 7259957204161670)) (node (lf 8468585999) (lf 6767789364766744) (lf 8468585999) (lf 8468585999)) (node (lf 67207870) (lf 7050093540704314) (lf 67207870) (lf 67207870)) (node (lf 33347194084) (lf 6203875723856908) (lf 33347194084) (lf 33347194084))) (node (node (lf 14430743) (lf 215423) (lf 8389851421921360) (lf 14430743)) (node (lf 5514450355327091730) (lf 45636636) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 11688643993831436) (lf 14521858541582) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 27566641) (lf 11426506755086) (lf 27566641) (lf 27566641)))) (node (node (node (lf 99979) (lf 6886012573489609790) (lf 9019453366887460) (lf 99979)) (node (lf 5263725831013024772) (lf 14595423774792) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8739121689) (lf 13217510218792) (lf 8739121689) (lf 8739121689)) (node (lf 23374361) (lf 28374507576) (lf 23374361) (lf 23374361))) (node (node (lf 37558923) (lf 202023) (lf 13491852308522) (lf 37558923)) (node (lf 8245948290520738) (lf 6768200607888400) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17062196767) (lf 7471892081439790) (lf 17062196767) (lf 17062196767)) (node (lf 124651) (lf 9018487536109576) (lf 124651) (lf 124651))) (node (node (lf 21242381) (lf 216399) (lf 14319173532728) (lf 21242381)) (node (lf 23802498703) (lf 8950045084254232) (lf 23802498703) (lf 23802498703)) (node (lf 15694935983236) (lf 33336389696) (lf 15694935983236) (lf 15694935983236)) (node (lf 61707947) (lf 12113433092108) (lf 61707947) (lf 61707947))) (node (node (lf 6564361) (lf 13425302336536) (lf 6564361) (lf 6564361)) (node (lf 8202250803) (lf 17479744648220) (lf 8202250803) (lf 8202250803)) (node (lf 32132402831) (lf 28358766612) (lf 32132402831) (lf 32132402831)) (node (lf 16271067733) (lf 8601223675566094) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 51712645) (lf 33881721) (lf 8175853064191012) (lf 51712645)) (node (lf 5299825684777029154) (lf 10464695169040) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16524801587) (lf 13219120837672) (lf 16524801587) (lf 16524801587)) (node (lf 42571) (lf 34415116348) (lf 42571) (lf 42571))) (node (node (lf 23257750155) (lf 201009) (lf 9023165023965226) (lf 23257750155)) (node (lf 6588484109) (lf 14588952197144) (lf 6588484109) (lf 6588484109)) (node (lf 25684700831) (lf 8738255413472308) (lf 25684700831) (lf 25684700831)) (node (lf 61196997) (lf 15961199505416) (lf 61196997) (lf 61196997))) (node (node (lf 14317311564940) (lf 218459) (lf 17624968783928) (lf 14317311564940)) (node (lf 8386960926004390) (lf 13765120637980) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5912387943877872648) (lf 34156379256) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150767) (lf 13487825778700) (lf 29150767) (lf 29150767))) (node (node (lf 15482395) (lf 83484) (lf 15482395) (lf 15482395)) (node (lf 8201194005) (lf 13215362732062) (lf 8201194005) (lf 8201194005)) (node (lf 54894281) (lf 14527769911332) (lf 54894281) (lf 54894281)) (node (lf 17075373451444) (lf 8315763772384276) (lf 17075373451444) (lf 17075373451444)))) (node (node (node (lf 43848327) (lf 201993) (lf 6697147621204006) (lf 43848327)) (node (lf 7663276583) (lf 12526286288912) (lf 7663276583) (lf 7663276583)) (node (lf 17205419664538) (lf 55617576) (lf 17205419664538) (lf 17205419664538)) (node (lf 113245) (lf 16795926849616) (lf 113245) (lf 113245))) (node (node (lf 21378702987) (lf 198969) (lf 16791205083184) (lf 21378702987)) (node (lf 31856089765) (lf 13214557425688) (lf 31856089765) (lf 31856089765)) (node (lf 8740698681) (lf 6768205708162102) (lf 8740698681) (lf 8740698681)) (node (lf 61197991) (lf 6905913903422476) (lf 61197991) (lf 61197991))) (node (node (lf 4974933053049678340) (lf 219505) (lf 16799258171452) (lf 4974933053049678340)) (node (lf 17064489) (lf 11980286482460) (lf 17064489) (lf 17064489)) (node (lf 8177645701663880) (lf 16383591111688) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17486885526702) (lf 8389842295115788) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 16530959) (lf 12530341407790) (lf 16530959) (lf 16530959)) (node (lf 8470687283) (lf 6415946446563358) (lf 8470687283) (lf 8470687283)) (node (lf 15725791765) (lf 14523476500522) (lf 15725791765) (lf 15725791765)) (node (lf 16271600185) (lf 8389843368857620) (lf 16271600185) (lf 16271600185))))) (node (node (node (node (lf 4650039322884967428) (lf 32302651) (lf 9018903611069476) (lf 4650039322884967428)) (node (lf 18979) (lf 13426116558906) (lf 18979) (lf 18979)) (node (lf 8668436843023510) (lf 8739489411272734) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 28366630962) (lf 126681) (lf 126681))) (node (node (lf 27015844485) (lf 215327) (lf 8317827772620838) (lf 27015844485)) (node (lf 5370334616419582986) (lf 6556269740055568) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062723131) (lf 6556686083450926) (lf 17062723131) (lf 17062723131)) (node (lf 58987) (lf 8313288260590600) (lf 58987) (lf 58987))) (node (node (lf 74257) (lf 204101) (lf 16379155085362) (lf 74257)) (node (lf 14910510631) (lf 7471614250740760) (lf 14910510631) (lf 14910510631)) (node (lf 35395) (lf 8950049647657018) (lf 35395) (lf 35395)) (node (lf 33347193032) (lf 8314938064915468) (lf 33347193032) (lf 33347193032))) (node (node (lf 40185491) (lf 13420736819216) (lf 9023448223373416) (lf 40185491)) (node (lf 25146780339) (lf 47212572) (lf 25146780339) (lf 25146780339)) (node (lf 14919441935) (lf 14523737596942) (lf 14919441935) (lf 14919441935)) (node (lf 12956659544530992) (lf 11701385712654) (lf 12956659544530992) (lf 12956659544530992)))) (node (node (node (lf 3412485) (lf 34560929519) (lf 15964957601828) (lf 3412485)) (node (lf 30783396517) (lf 17481641819208) (lf 30783396517) (lf 30783396517)) (node (lf 8739115545) (lf 12531118139432) (lf 8739115545) (lf 8739115545)) (node (lf 111317) (lf 32804497464) (lf 111317) (lf 111317))) (node (node (lf 40705675) (lf 216361) (lf 17615036641322) (lf 40705675)) (node (lf 88621) (lf 26881331216) (lf 88621) (lf 88621)) (node (lf 17062190623) (lf 7261198164197422) (lf 17062190623) (lf 17062190623)) (node (lf 124579) (lf 8174200038640648) (lf 124579) (lf 124579))) (node (node (lf 19499129481) (lf 212309) (lf 16793084132408) (lf 19499129481)) (node (lf 32124526223) (lf 8739900922829848) (lf 32124526223) (lf 32124526223)) (node (lf 20746823) (lf 28506630216) (lf 20746823) (lf 20746823)) (node (lf 55909) (lf 8174887770284044) (lf 55909) (lf 55909))) (node (node (lf 5047131659050690568) (lf 51195928) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8201201189) (lf 17069305270300) (lf 8201201189) (lf 8201201189)) (node (lf 16383207115918) (lf 14527765717012) (lf 16383207115918) (lf 16383207115918)) (node (lf 13096848483985460) (lf 8314801699702804) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 43330181) (lf 67501817) (lf 8388196248887332) (lf 43330181)) (node (lf 24607805063) (lf 6132545443344400) (lf 24607805063) (lf 24607805063)) (node (lf 5658706694147429402) (lf 17479744648232) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 6237280849675981850) (lf 16246166313022) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 11839114384516) (lf 202035) (lf 8315767530480688) (lf 11839114384516)) (node (lf 14642600461) (lf 6062590089247768) (lf 14642600461) (lf 14642600461)) (node (lf 34275686047) (lf 7472305203609652) (lf 34275686047) (lf 34275686047)) (node (lf 62245541) (lf 15961199507464) (lf 62245541) (lf 62245541))) (node (node (lf 13381139) (lf 200035) (lf 14319978842172) (lf 13381139)) (node (lf 90673) (lf 17475986537500) (lf 90673) (lf 90673)) (node (lf 28104298121) (lf 14519709476872) (lf 28104298121) (lf 28104298121)) (node (lf 17074789935) (lf 16374054811660) (lf 17074789935) (lf 17074789935))) (node (node (lf 49100435) (lf 34142485532) (lf 49100435) (lf 49100435)) (node (lf 5550549658663143444) (lf 17063668109342) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 28105609360) (lf 14522670142502) (lf 28105609360) (lf 28105609360)) (node (lf 33353271) (lf 16237689073684) (lf 33353271) (lf 33353271)))) (node (node (node (lf 52240007) (lf 203021) (lf 9019316196368422) (lf 52240007)) (node (lf 14107824679) (lf 37763088) (lf 14107824679) (lf 14107824679)) (node (lf 8740173365) (lf 66649128) (lf 8740173365) (lf 8740173365)) (node (lf 113365) (lf 16386966215788) (lf 113365) (lf 113365))) (node (node (lf 23526186631) (lf 212283) (lf 8317004481071152) (lf 23526186631)) (node (lf 8315629705185420) (lf 17062862802968) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 17071673) (lf 25012237366) (lf 17071673) (lf 17071673)) (node (lf 64868007) (lf 10189288777740) (lf 64868007) (lf 64868007))) (node (node (lf 24333593221) (lf 211321) (lf 7331843934292030) (lf 24333593221)) (node (lf 25950510765) (lf 14179318126620) (lf 25950510765) (lf 25950510765)) (node (lf 61710027) (lf 14522663326732) (lf 61710027) (lf 61710027)) (node (lf 29153841) (lf 8601223407130636) (lf 29153841) (lf 29153841))) (node (node (lf 21381065870) (lf 13767291998254) (lf 21381065870) (lf 21381065870)) (node (lf 8470160935) (lf 6556821374921758) (lf 8470160935) (lf 8470160935)) (node (lf 29718055573) (lf 14525355555882) (lf 29718055573) (lf 29718055573)) (node (lf 17345860153) (lf 9023986704902164) (lf 17345860153) (lf 17345860153))))) (node (node (node (node (lf 83589) (lf 66975419) (lf 8174890991509540) (lf 83589)) (node (lf 84643) (lf 51213370) (lf 84643) (lf 84643)) (node (lf 16255315509) (lf 33327476766) (lf 16255315509) (lf 16255315509)) (node (lf 108183) (lf 14527773581362) (lf 108183) (lf 108183))) (node (node (lf 13763258682500) (lf 198949) (lf 12117459623978) (lf 13763258682500)) (node (lf 5372024291182003210) (lf 6415944567515152) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740691487) (lf 24204830766) (lf 8740691487) (lf 8740691487)) (node (lf 120549) (lf 5851894024521736) (lf 120549) (lf 120549))) (node (node (lf 4464137) (lf 214345) (lf 9020692196526130) (lf 4464137)) (node (lf 5444222897855681574) (lf 7049676660438040) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 100933) (lf 28502960186) (lf 100933) (lf 100933)) (node (lf 62773995) (lf 6274519346467852) (lf 62773995) (lf 62773995))) (node (node (lf 41758355) (lf 17064345530384) (lf 8601373730987116) (lf 41758355)) (node (lf 32664021683) (lf 13768341875740) (lf 32664021683) (lf 32664021683)) (node (lf 6020685853485732878) (lf 15971275821070) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64875251) (lf 12251141530638) (lf 64875251) (lf 64875251)))) (node (node (node (lf 5511685) (lf 34291441343) (lf 17614231334948) (lf 5511685)) (node (lf 15691169481860) (lf 55674452) (lf 15691169481860) (lf 15691169481860)) (node (lf 5622748059043647512) (lf 17066620905512) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 111305) (lf 25526303804) (lf 111305) (lf 111305))) (node (node (lf 53302923) (lf 204075) (lf 15965762910250) (lf 53302923)) (node (lf 14642600491) (lf 8953892301238288) (lf 14642600491) (lf 14642600491)) (node (lf 34276212411) (lf 7473266470984750) (lf 34276212411) (lf 34276212411)) (node (lf 30726757) (lf 8174474916549640) (lf 30726757) (lf 30726757))) (node (node (lf 28089589385) (lf 210263) (lf 16245742149688) (lf 28089589385)) (node (lf 25681548943) (lf 8951419473799192) (lf 25681548943) (lf 25681548943)) (node (lf 52792967) (lf 34143796296) (lf 52792967) (lf 52792967)) (node (lf 31871060140) (lf 9019450145661964) (lf 31871060140) (lf 31871060140))) (node (node (lf 14863981684872) (lf 26218093596) (lf 14863981684872) (lf 14863981684872)) (node (lf 15717393957) (lf 55617564) (lf 15717393957) (lf 15717393957)) (node (lf 41551) (lf 16795911120916) (lf 41551) (lf 41551)) (node (lf 33484556981) (lf 11427312061460) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 69127) (lf 34560667840) (lf 8601226628356132) (lf 69127)) (node (lf 15829952974498) (lf 6765864145661968) (lf 15829952974498) (lf 15829952974498)) (node (lf 25684698795) (lf 50364456) (lf 25684698795) (lf 25684698795)) (node (lf 113307) (lf 15971289976900) (lf 113307) (lf 113307))) (node (node (lf 73231) (lf 212277) (lf 15966568214576) (lf 73231)) (node (lf 14645746189) (lf 7047752515075096) (lf 14645746189) (lf 14645746189)) (node (lf 34275679903) (lf 8739492364062772) (lf 34275679903) (lf 34275679903)) (node (lf 8601235784829092) (lf 8319473013542920) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 47001235) (lf 209251) (lf 16245742149692) (lf 47001235)) (node (lf 8737021457) (lf 24979722268) (lf 8737021457) (lf 8737021457)) (node (lf 31325522569) (lf 14523736024072) (lf 31325522569) (lf 31325522569)) (node (lf 32139746991) (lf 8316587332369420) (lf 32139746991) (lf 32139746991))) (node (node (lf 8194897429) (lf 51199006) (lf 8194897429) (lf 8194897429)) (node (lf 32930883221) (lf 23126890526) (lf 32930883221) (lf 32930883221)) (node (lf 42515) (lf 28363487270) (lf 42515) (lf 42515)) (node (lf 65400503) (lf 14313536387092) (lf 65400503) (lf 65400503)))) (node (node (node (lf 70153) (lf 197903) (lf 14315952304166) (lf 70153)) (node (lf 14105727525) (lf 6414432739015696) (lf 14105727525) (lf 14105727525)) (node (lf 8202770973) (lf 25009615916) (lf 8202770973) (lf 8202770973)) (node (lf 67484369) (lf 5779876012365832) (lf 67484369) (lf 67484369))) (node (node (lf 27829019279) (lf 203069) (lf 8319478382252080) (lf 27829019279)) (node (lf 89647) (lf 6415395885439000) (lf 89647) (lf 89647)) (node (lf 17070641) (lf 25817546806) (lf 17070641) (lf 17070641)) (node (lf 31773257) (lf 5992632050796556) (lf 31773257) (lf 31773257))) (node (node (lf 12389946041476) (lf 217465) (lf 8177094309748804) (lf 12389946041476)) (node (lf 25816292524) (lf 12392873352220) (lf 25816292524) (lf 25816292524)) (node (lf 28615243) (lf 28356671500) (lf 28615243) (lf 28615243)) (node (lf 33873457) (lf 5851894829828110) (lf 33873457) (lf 33873457))) (node (node (lf 13078081645710) (lf 51207214) (lf 13078081645710) (lf 13078081645710)) (node (lf 5588619149531696150) (lf 8949358694788126) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 8600134121530516) (lf 16246161070122) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770114281528) (lf 11429460593700) (lf 6777925770114281528) (lf 6777925770114281528))))) (node (node (node (node (lf 83591) (lf 130687) (lf 12254094320676) (lf 83591)) (node (lf 84517) (lf 50415168) (lf 84517) (lf 84517)) (node (lf 7664849433) (lf 45111336) (lf 7664849433) (lf 7664849433)) (node (lf 16934037458070) (lf 17620552712242) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 71179) (lf 207141) (lf 8315629286219818) (lf 71179)) (node (lf 25144153739) (lf 6556819495873552) (lf 25144153739) (lf 25144153739)) (node (lf 8471211551) (lf 8738254608165934) (lf 8471211551) (lf 8471211551)) (node (lf 120551) (lf 11288263542792) (lf 120551) (lf 120551))) (node (node (lf 10884489743) (lf 216397) (lf 31703726136) (lf 10884489743)) (node (lf 25682075307) (lf 7261195211407384) (lf 25682075307) (lf 25682075307)) (node (lf 22317573) (lf 26893914176) (lf 22317573) (lf 22317573)) (node (lf 65920747) (lf 7330050516997132) (lf 65920747) (lf 65920747))) (node (node (lf 48049799) (lf 37783056) (lf 48049799) (lf 48049799)) (node (lf 8527149196461202) (lf 17479207775260) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32132931271) (lf 14522128550932) (lf 32132931271) (lf 32132931271)) (node (lf 65922739) (lf 15962004813838) (lf 65922739) (lf 65922739)))) (node (node (node (lf 18106885) (lf 17626477223102) (lf 16239836559396) (lf 18106885)) (node (lf 7394316839) (lf 17488075881592) (lf 7394316839) (lf 7394316839)) (node (lf 8471737907) (lf 14592978742312) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 31193878588) (lf 56988313) (lf 56988313))) (node (node (lf 7610893) (lf 216367) (lf 8316591358901290) (lf 7610893)) (node (lf 8199099917) (lf 11840162641944) (lf 8199099917) (lf 8199099917)) (node (lf 25954180767) (lf 33331671086) (lf 25954180767) (lf 25954180767)) (node (lf 30722597) (lf 8174887233413128) (lf 30722597) (lf 30722597))) (node (node (lf 28097979021) (lf 218455) (lf 16798721298488) (lf 28097979021)) (node (lf 32128196263) (lf 21216902172) (lf 32128196263) (lf 32128196263)) (node (lf 102985) (lf 8953900622737486) (lf 102985) (lf 102985)) (node (lf 122479) (lf 16374054809612) (lf 122479) (lf 122479))) (node (node (lf 29031213192) (lf 26222821404) (lf 29031213192) (lf 29031213192)) (node (lf 15719494197) (lf 11978407432222) (lf 15719494197) (lf 15719494197)) (node (lf 41545) (lf 14523743364132) (lf 41545) (lf 41545)) (node (lf 17075377129652) (lf 12114507882516) (lf 17075377129652) (lf 17075377129652)))) (node (node (node (lf 10231303) (lf 206083) (lf 8174478943081510) (lf 10231303)) (node (lf 6587436581) (lf 10877012555792) (lf 6587436581) (lf 6587436581)) (node (lf 25145726619) (lf 14596199980072) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 17620557430852) (lf 128715) (lf 128715))) (node (node (lf 10611334667) (lf 214327) (lf 13080339183664) (lf 10611334667)) (node (lf 23264578189) (lf 8947708622027800) (lf 23264578189) (lf 23264578189)) (node (lf 8950050334530718) (lf 28501387316) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 29150759) (lf 5780013988191244) (lf 29150759) (lf 29150759))) (node (node (lf 11416121877) (lf 211313) (lf 16386402865212) (lf 11416121877)) (node (lf 12868137) (lf 28476198940) (lf 12868137) (lf 12868137)) (node (lf 8177645701663940) (lf 14526151952392) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17486886587598) (lf 9020687096252428) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 8194894349) (lf 83496) (lf 8194894349) (lf 8194894349)) (node (lf 32796664980) (lf 6767377853209630) (lf 32796664980) (lf 32796664980)) (node (lf 108179) (lf 15971282112550) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 17612083853332) (lf 66973367) (lf 66973367)))) (node (node (node (lf 4757210232804084740) (lf 216337) (lf 17614499770406) (lf 4757210232804084740)) (node (lf 7663276553) (lf 12388846817296) (lf 7663276553) (lf 7663276553)) (node (lf 5694805928496355356) (lf 8950597524426796) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 67221720) (lf 9638996088840) (lf 67221720) (lf 67221720))) (node (node (lf 27824823943) (lf 211265) (lf 8601228238968880) (lf 27824823943)) (node (lf 14911036971) (lf 6345164579691544) (lf 14911036971) (lf 14911036971)) (node (lf 5769115597764849712) (lf 28501911606) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 6489412817325690920) (lf 7329638200133644) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14592727393412) (lf 213919) (lf 8389849811308612) (lf 14592727393412)) (node (lf 25816291472) (lf 13767268129820) (lf 25816291472) (lf 25816291472)) (node (lf 28615181) (lf 16246153205772) (lf 28615181) (lf 28615181)) (node (lf 28627505) (lf 6696319766251534) (lf 28627505) (lf 28627505))) (node (node (lf 8139281) (lf 17068649934900) (lf 8139281) (lf 8139281)) (node (lf 33201942195) (lf 25005945886) (lf 33201942195) (lf 33201942195)) (node (lf 61017) (lf 14523746509872) (lf 61017) (lf 61017)) (node (lf 17625670871272) (lf 9018628733160484) (lf 17625670871272) (lf 17625670871272)))))) (node (node (node (node (node (lf 5639) (lf 128635) (lf 7330053738222628) (lf 5639)) (node (lf 17054225) (lf 47793718) (lf 17054225) (lf 17054225)) (node (lf 16930540709014) (lf 25811255326) (lf 16930540709014) (lf 16930540709014)) (node (lf 6165082517612825622) (lf 16246162642992) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 27015844487) (lf 218393) (lf 8175853332626470) (lf 27015844487)) (node (lf 87595) (lf 8948669620967440) (lf 87595) (lf 87595)) (node (lf 8740697655) (lf 33331146796) (lf 8740697655) (lf 8740697655)) (node (lf 51779) (lf 5850382196022280) (lf 51779) (lf 51779))) (node (node (lf 7259959083474570) (lf 220481) (lf 16791473516594) (lf 7259959083474570)) (node (lf 14914708015) (lf 8738114216421400) (lf 14914708015) (lf 14914708015)) (node (lf 34410429616) (lf 7261199774810170) (lf 34410429616) (lf 34410429616)) (node (lf 31333140680) (lf 11426238319628) (lf 31333140680) (lf 31333140680))) (node (node (lf 14429715) (lf 217471) (lf 8390126299830352) (lf 14429715)) (node (lf 5516420955310679586) (lf 17478134029340) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 11688645606020108) (lf 14522126978062) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 12956659814027312) (lf 6696457205206030) (lf 12956659814027312) (lf 12956659814027312)))) (node (node (node (lf 83603) (lf 6885977045520137278) (lf 22027464740) (lf 83603)) (node (lf 5263726380768838660) (lf 17069324955720) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16257413685) (lf 17065815596072) (lf 16257413685) (lf 16257413685)) (node (lf 31765065) (lf 31193878584) (lf 31765065) (lf 31765065))) (node (node (lf 40704651) (lf 204071) (lf 15965762908202) (lf 40704651)) (node (lf 8245123388097674) (lf 8738525459543056) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8470158879) (lf 8738529486074926) (lf 8470158879) (lf 8470158879)) (node (lf 120515) (lf 6203875186985992) (lf 120515) (lf 120515))) (node (node (lf 10884489741) (lf 218447) (lf 15968447265848) (lf 10884489741)) (node (lf 32124526247) (lf 8739488605966360) (lf 32124526247) (lf 32124526247)) (node (lf 8036632260609156) (lf 34141699136) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8812479994762410) (lf 12113434140684) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14955029) (lf 13426107645976) (lf 14955029) (lf 14955029)) (node (lf 7664330277) (lf 14594320924700) (lf 7664330277) (lf 7664330277)) (node (lf 16383207118022) (lf 28358768660) (lf 16383207118022) (lf 16383207118022)) (node (lf 16271059509) (lf 6274108103346196) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 39131781) (lf 17347441217) (lf 8316590553594916) (lf 39131781)) (node (lf 5299825134215644166) (lf 5569595485728784) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16524801579) (lf 13768878748712) (lf 16524801579) (lf 16524801579)) (node (lf 63059) (lf 14526166108222) (lf 63059) (lf 63059))) (node (node (lf 23257750149) (lf 207153) (lf 8601227433662506) (lf 23257750149)) (node (lf 14642600485) (lf 17062862796824) (lf 14642600485) (lf 14642600485)) (node (lf 34275686071) (lf 24474840116) (lf 34275686071) (lf 34275686071)) (node (lf 61196965) (lf 16236078460936) (lf 61196965) (lf 61196965))) (node (node (lf 14317311564936) (lf 207763) (lf 15968447265852) (lf 14317311564936)) (node (lf 8385998717799566) (lf 14589757504540) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5912387943877871624) (lf 28366126640) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33349199) (lf 14312462645260) (lf 33349199) (lf 33349199))) (node (node (lf 41760403) (lf 34332) (lf 41760403) (lf 41760403)) (node (lf 15719492133) (lf 13765120643102) (lf 15719492133) (lf 15719492133)) (node (lf 28105872017) (lf 15971281588260) (lf 28105872017) (lf 28105872017)) (node (lf 126583) (lf 8597238751192084) (lf 126583) (lf 126583)))) (node (node (node (lf 52236935) (lf 206089) (lf 7330466323521574) (lf 52236935)) (node (lf 6587436553) (lf 12801165244432) (lf 6587436553) (lf 6587436553)) (node (lf 17205419660442) (lf 17483234322472) (lf 17205419660442) (lf 17205419660442)) (node (lf 47701) (lf 16248990390376) (lf 47701) (lf 47701))) (node (node (lf 23526186635) (lf 202041) (lf 8316592164207664) (lf 23526186635)) (node (lf 31855037069) (lf 13764315336728) (lf 31855037069) (lf 31855037069)) (node (lf 8740698673) (lf 7049680686969910) (lf 8740698673) (lf 8740698673)) (node (lf 64872167) (lf 8172551308057612) (lf 64872167) (lf 64872167))) (node (node (lf 24333593235) (lf 202101) (lf 17623895038012) (lf 24333593235)) (node (lf 12866065) (lf 12530044393500) (lf 12866065) (lf 12866065)) (node (lf 8177645701662856) (lf 16795907975176) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29153897) (lf 8600948529221644) (lf 29153897) (lf 29153897))) (node (node (lf 5155429569463331854) (lf 12530316241966) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664854567) (lf 6767790170073118) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523140) (lf 14523744937002) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17345866345) (lf 8390118246766612) (lf 17345866345) (lf 17345866345))))) (node (node (node (node (lf 69253) (lf 32298555) (lf 6274934884556836) (lf 69253)) (node (lf 20003) (lf 13770116599866) (lf 20003) (lf 20003)) (node (lf 8739122741) (lf 26885001246) (lf 8739122741) (lf 8739122741)) (node (lf 111255) (lf 28366633010) (lf 111255) (lf 111255))) (node (node (lf 27017941637) (lf 217375) (lf 8319477040074790) (lf 27017941637)) (node (lf 5372024291182269986) (lf 8737700825816080) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8740695599) (lf 6767792317556782) (lf 8740695599) (lf 8740695599)) (node (lf 58947) (lf 5991532002289672) (lf 58947) (lf 58947))) (node (node (lf 2285640201) (lf 209221) (lf 16791473518642) (lf 2285640201)) (node (lf 14910510607) (lf 8738251655375896) (lf 14910510607) (lf 14910510607)) (node (lf 101059) (lf 26892341306) (lf 101059) (lf 101059)) (node (lf 120427) (lf 8385306809617420) (lf 120427) (lf 120427))) (node (node (lf 41759383) (lf 26210220048) (lf 8601373194116200) (lf 41759383)) (node (lf 24609384083) (lf 17478939338780) (lf 24609384083) (lf 24609384083)) (node (lf 10622897679) (lf 28357193742) (lf 10622897679) (lf 10622897679)) (node (lf 124531) (lf 8315213211259918) (lf 124531) (lf 124531)))) (node (node (node (lf 5509637) (lf 34560929471) (lf 16239836557348) (lf 5509637)) (node (lf 30783392389) (lf 54085198) (lf 30783392389) (lf 30783392389)) (node (lf 16257413673) (lf 13218315528232) (lf 16257413673) (lf 16257413673)) (node (lf 56994505) (lf 34415116344) (lf 56994505) (lf 56994505))) (node (node (lf 44899979) (lf 197931) (lf 13079533877290) (lf 44899979)) (node (lf 6588487205) (lf 27686640656) (lf 6588487205) (lf 6588487205)) (node (lf 25954186935) (lf 25815449646) (lf 25954186935) (lf 25954186935)) (node (lf 8530729332999330) (lf 8314937528044552) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23794622093) (lf 214357) (lf 15969252575288) (lf 23794622093)) (node (lf 25681548967) (lf 27688737816) (lf 25681548967) (lf 25681548967)) (node (lf 27038279) (lf 8951425916250184) (lf 27038279) (lf 27038279)) (node (lf 55853) (lf 8315625259687948) (lf 55853) (lf 55853))) (node (node (lf 20574972553) (lf 17480959458328) (lf 20574972553) (lf 20574972553)) (node (lf 8201201173) (lf 52465692) (lf 8201201173) (lf 8201201173)) (node (lf 16383071587470) (lf 15971277393940) (lf 16383071587470) (lf 16383071587470)) (node (lf 33484564181) (lf 8596276678510612) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 51718789) (lf 34560930497) (lf 8319476771639332) (lf 51718789)) (node (lf 31052357287) (lf 6343651677450256) (lf 31052357287) (lf 31052357287)) (node (lf 5660817894048293930) (lf 14182002491432) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113363) (lf 16383605267518) (lf 113363) (lf 113363))) (node (node (lf 23123270282) (lf 205107) (lf 8597242509288496) (lf 23123270282)) (node (lf 8199096845) (lf 6344065068055576) (lf 8199096845) (lf 8199096845)) (node (lf 25683648159) (lf 8738942608244788) (lf 25683648159) (lf 25683648159)) (node (lf 64342725) (lf 16236078462984) (lf 64342725) (lf 64342725))) (node (node (lf 39660179) (lf 202083) (lf 16244131530812) (lf 39660179)) (node (lf 8737021481) (lf 23365963804) (lf 8737021481) (lf 8737021481)) (node (lf 31325523593) (lf 14522125405192) (lf 31325523593) (lf 31325523593)) (node (lf 6597710727469374510) (lf 16786373244940) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 49100427) (lf 14594742986782) (lf 49100427) (lf 49100427)) (node (lf 5552520258781471764) (lf 41439262) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 108115) (lf 14523475451942) (lf 108115) (lf 108115)) (node (lf 65400563) (lf 16787446984724) (lf 65400563) (lf 65400563)))) (node (node (node (lf 43855495) (lf 204045) (lf 12254362756134) (lf 43855495)) (node (lf 14103629321) (lf 17474107488272) (lf 14103629321) (lf 14103629321)) (node (lf 8740173357) (lf 23398997036) (lf 8740173357) (lf 8740173357)) (node (lf 48719) (lf 16799283079276) (lf 48719) (lf 48719))) (node (node (lf 27821153927) (lf 215355) (lf 8177091625394224) (lf 27821153927)) (node (lf 16241464267916) (lf 39866392) (lf 16241464267916) (lf 16241464267916)) (node (lf 17071665) (lf 8949636793922614) (lf 17071665) (lf 17071665)) (node (lf 60657319) (lf 8313701114325004) (lf 60657319) (lf 60657319))) (node (node (lf 28628560517) (lf 213369) (lf 8387375104821310) (lf 28628560517)) (node (lf 23802501777) (lf 14591636559900) (lf 23802501777) (lf 23802501777)) (node (lf 54367883) (lf 14523468636172) (lf 54367883) (lf 54367883)) (node (lf 33873513) (lf 9023435875342348) (lf 33873513) (lf 33873513))) (node (node (lf 25543128214) (lf 14594747181102) (lf 25543128214) (lf 25543128214)) (node (lf 5586648824694721558) (lf 6767927609027614) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32939281045) (lf 14526160865322) (lf 32939281045) (lf 32939281045)) (node (lf 6777925770117435480) (lf 5992772710976548) (lf 6777925770117435480) (lf 6777925770117435480))))) (node (node (node (node (lf 99973) (lf 65922747) (lf 8315628480913444) (lf 99973)) (node (lf 85667) (lf 17480968371258) (lf 85667) (lf 85667)) (node (lf 8739122729) (lf 8953894180286494) (lf 8739122729) (lf 8739122729)) (node (lf 126663) (lf 15971285258290) (lf 126663) (lf 126663))) (node (node (lf 13764332424324) (lf 199973) (lf 12117460672554) (lf 13764332424324)) (node (lf 25144679083) (lf 8738113142679568) (lf 25144679083) (lf 25144679083)) (node (lf 17062723119) (lf 6556823522405422) (lf 17062723119) (lf 17062723119)) (node (lf 124645) (lf 5992631513925640) (lf 124645) (lf 124645))) (node (node (lf 6581132809) (lf 216393) (lf 8388198127935538) (lf 6581132809)) (node (lf 5444222897855681550) (lf 8738526533284888) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 22319685) (lf 8951424037201978) (lf 22319685) (lf 22319685)) (node (lf 65919723) (lf 11701116228620) (lf 65919723) (lf 65919723))) (node (node (lf 48049811) (lf 17068640497680) (lf 9023586199198828) (lf 48049811)) (node (lf 25146779283) (lf 14592978742300) (lf 25146779283) (lf 25146779283)) (node (lf 6020685853485730830) (lf 16246153730062) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65923827) (lf 13075775778830) (lf 65923827) (lf 65923827)))) (node (node (node (lf 9705989) (lf 34290392767) (lf 13078728570916) (lf 9705989)) (node (lf 15692243223684) (lf 17483252431956) (lf 15692243223684) (lf 15692243223684)) (node (lf 5624718865320142888) (lf 47212584) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 127705) (lf 28371355708) (lf 127705) (lf 127705))) (node (node (lf 7118946179815563) (lf 207147) (lf 16240641865770) (lf 7118946179815563)) (node (lf 8199099941) (lf 34129116176) (lf 8199099941) (lf 8199099941)) (node (lf 25954184879) (lf 27694505006) (lf 25954184879) (lf 25954184879)) (node (lf 28625477) (lf 8315212405953544) (lf 28625477) (lf 28625477))) (node (node (lf 28097979023) (lf 213335) (lf 16383181627448) (lf 28097979023)) (node (lf 32128196267) (lf 33325903896) (lf 32128196267) (lf 32128196267)) (node (lf 60661447) (lf 28508203086) (lf 60661447) (lf 60661447)) (node (lf 62248108) (lf 18806239244) (lf 62248108) (lf 62248108))) (node (node (lf 29031214228) (lf 26220194844) (lf 29031214228) (lf 29031214228)) (node (lf 15717393941) (lf 65073180) (lf 15717393941) (lf 15717393941)) (node (lf 21274129) (lf 17620544847892) (lf 21274129) (lf 21274129)) (node (lf 33484548789) (lf 9018626585676820) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 3936775) (lf 201987) (lf 9023439096567844) (lf 3936775)) (node (lf 15828877395078) (lf 8736188997316624) (lf 15828877395078) (lf 15828877395078)) (node (lf 25684698779) (lf 14595394670632) (lf 25684698779) (lf 25684698779)) (node (lf 108235) (lf 16246167885892) (lf 108235) (lf 108235))) (node (node (lf 6316368399) (lf 219445) (lf 16241447170096) (lf 6316368399)) (node (lf 23801976485) (lf 7258858749180952) (lf 23801976485) (lf 23801976485)) (node (lf 6768549873409182) (lf 26890768436) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 118375) (lf 9023160460562440) (lf 118375) (lf 118375))) (node (node (lf 7400970914441363) (lf 209257) (lf 16383181627452) (lf 7400970914441363)) (node (lf 17064495) (lf 25786601500) (lf 17064495) (lf 17064495)) (node (lf 31329723081) (lf 28355620872) (lf 31329723081) (lf 31329723081)) (node (lf 34288291535) (lf 7331837223405580) (lf 34288291535) (lf 34288291535))) (node (node (lf 7612941) (lf 23396637736) (lf 7612941) (lf 7612941)) (node (lf 32930876053) (lf 8948671500015646) (lf 32930876053) (lf 32930876053)) (node (lf 109267) (lf 14525354507302) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 16237689075732) (lf 66973427) (lf 66973427)))) (node (node (node (lf 9804456457) (lf 206095) (lf 15965226037286) (lf 9804456457)) (node (lf 7661177353) (lf 6766276462525456) (lf 7661177353) (lf 7661177353)) (node (lf 8740170269) (lf 25814925356) (lf 8740170269) (lf 8740170269)) (node (lf 67482321) (lf 5850244757067784) (lf 67482321) (lf 67482321))) (node (node (lf 23529856651) (lf 205117) (lf 8389847126954032) (lf 23529856651)) (node (lf 6589011495) (lf 7259820821862424) (lf 6589011495) (lf 6589011495)) (node (lf 33849917) (lf 8950049110786102) (lf 33849917) (lf 33849917)) (node (lf 31773225) (lf 6203738284902412) (lf 31773225) (lf 31773225))) (node (node (lf 14588969297028) (lf 219513) (lf 8317831799152708) (lf 14588969297028)) (node (lf 23802239120) (lf 12530312829980) (lf 23802239120) (lf 23802239120)) (node (lf 28612165) (lf 14526153000972) (lf 28612165) (lf 28612165)) (node (lf 29139505) (lf 5992632319232014) (lf 29139505) (lf 29139505))) (node (node (lf 8141337) (lf 17478143769646) (lf 8141337) (lf 8141337)) (node (lf 5588619561984085014) (lf 6768202486936606) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8599858840176788) (lf 16383600024618) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925769845846072) (lf 8174203796737060) (lf 6777925769845846072) (lf 6777925769845846072))))) (node (node (node (node (lf 99975) (lf 6886012574028586078) (lf 8315765919867940) (lf 99975)) (node (lf 7125357093) (lf 50366016) (lf 7125357093) (lf 7125357093)) (node (lf 16255315497) (lf 12392873352232) (lf 16255315497) (lf 16255315497)) (node (lf 111193) (lf 55343160) (lf 111193) (lf 111193))) (node (node (lf 3938827) (lf 208165) (lf 12254899627050) (lf 3938827)) (node (lf 31590275755) (lf 8738250581634064) (lf 31590275755) (lf 31590275755)) (node (lf 17062196791) (lf 24473267246) (lf 17062196791) (lf 17062196791)) (node (lf 124647) (lf 6696318960945160) (lf 124647) (lf 124647))) (node (node (lf 4463113) (lf 210255) (lf 31972685880) (lf 4463113)) (node (lf 23802500751) (lf 7472301445513240) (lf 23802500751) (lf 23802500751)) (node (lf 5840189336398889988) (lf 27699223616) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62772939) (lf 8174475453420556) (lf 62772939) (lf 62772939))) (node (node (lf 6414433838244998) (lf 51191824) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8527424074368146) (lf 13219120837660) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 28105870991) (lf 14522665423892) (lf 28105870991) (lf 28105870991)) (node (lf 8813030826419378) (lf 16236883769358) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 37032581) (lf 17626476174526) (lf 16377276037156) (lf 37032581)) (node (lf 13838864935) (lf 17488084270200) (lf 13838864935) (lf 13838864935)) (node (lf 8471737899) (lf 17066889341992) (lf 8471737899) (lf 8471737899)) (node (lf 65385113) (lf 31730751548) (lf 65385113) (lf 65385113))) (node (node (lf 11805197) (lf 219439) (lf 8317828309491754) (lf 11805197)) (node (lf 14645746219) (lf 12389920552984) (lf 14645746219) (lf 14645746219)) (node (lf 34276212399) (lf 8953896327770158) (lf 34276212399) (lf 34276212399)) (node (lf 26511909) (lf 8315624722817032) (lf 26511909) (lf 26511909))) (node (node (lf 28097979017) (lf 210267) (lf 17623358165048) (lf 28097979017)) (node (lf 32123997839) (lf 11840967949340) (lf 32123997839) (lf 32123997839)) (node (lf 14112033289) (lf 34145369166) (lf 14112033289) (lf 14112033289)) (node (lf 29152847) (lf 16786373242892) (lf 29152847) (lf 29152847))) (node (node (lf 79387) (lf 28496930844) (lf 79387) (lf 79387)) (node (lf 7664323093) (lf 12390725865502) (lf 7664323093) (lf 7664323093)) (node (lf 21271057) (lf 28362960932) (lf 21271057) (lf 21271057)) (node (lf 17075377121460) (lf 8174888844025876) (lf 17075377121460) (lf 17075377121460)))) (node (node (node (lf 18619911) (lf 209815) (lf 8315216432485414) (lf 18619911)) (node (lf 7661178405) (lf 19337852944) (lf 7661178405) (lf 7661178405)) (node (lf 33737762475) (lf 54041640) (lf 33737762475) (lf 33737762475)) (node (lf 104091) (lf 15971293122640) (lf 104091) (lf 104091))) (node (node (lf 10611334663) (lf 217399) (lf 13492657616944) (lf 10611334663)) (node (lf 31855040165) (lf 12389920559128) (lf 31855040165) (lf 31855040165)) (node (lf 8950050333482142) (lf 33333243956) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62771943) (lf 5850382732893196) (lf 62771943) (lf 62771943))) (node (node (lf 11422413333) (lf 215409) (lf 16798721298492) (lf 11422413333)) (node (lf 17064493) (lf 33317474332) (lf 17064493) (lf 17064493)) (node (lf 7614145052117128) (lf 14527762571272) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17486886587566) (lf 8317824282959884) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 5119330265992800268) (lf 99880) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16791892478100) (lf 7259959066123294) (lf 16791892478100) (lf 16791892478100)) (node (lf 109141) (lf 16246160021542) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 8386957150813204) (lf 64868023) (lf 64868023)))) (node (node (node (lf 4758336132710927364) (lf 220433) (lf 15965226039334) (lf 4758336132710927364)) (node (lf 14107828777) (lf 13763241594896) (lf 14107828777) (lf 14107828777)) (node (lf 11122667829094444) (lf 27693980716) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 67221712) (lf 8172413332232200) (lf 67221712) (lf 67221712))) (node (node (lf 27829026447) (lf 213313) (lf 9023578146135088) (lf 27829026447)) (node (lf 8468586023) (lf 7471064494922776) (lf 8468586023) (lf 8468586023)) (node (lf 34544647857) (lf 8951423500331062) (lf 34544647857) (lf 34544647857)) (node (lf 33481412297) (lf 8174063136557068) (lf 33481412297) (lf 33481412297))) (node (node (lf 14592728181380) (lf 210303) (lf 9023168513626180) (lf 14592728181380)) (node (lf 91699) (lf 14179586563100) (lf 91699) (lf 91699)) (node (lf 28609037) (lf 16383592160268) (lf 28609037) (lf 28609037)) (node (lf 33872433) (lf 8174063404992526) (lf 33872433) (lf 33872433))) (node (node (lf 17055257) (lf 47269428) (lf 17055257) (lf 17055257)) (node (lf 25683644055) (lf 8949633572697118) (lf 25683644055) (lf 25683644055)) (node (lf 45591) (lf 28366106672) (lf 45591) (lf 45591)) (node (lf 17625670871256) (lf 6204153822991396) (lf 17625670871256) (lf 17625670871256)))))) (node (node (node (node (node (lf 9735) (lf 33355371) (lf 8174478674646052) (lf 9735)) (node (lf 17052177) (lf 51211318) (lf 17052177) (lf 17052177)) (node (lf 16929599868054) (lf 8950045889560606) (lf 16929599868054) (lf 16929599868054)) (node (lf 111315) (lf 16383601597488) (lf 111315) (lf 111315))) (node (node (lf 27017941639) (lf 212253) (lf 8316590822030374) (lf 27017941639)) (node (lf 7931189803) (lf 6345163505949712) (lf 7931189803) (lf 7931189803)) (node (lf 8740697647) (lf 34136456236) (lf 8740697647) (lf 8740697647)) (node (lf 54887) (lf 6202225919532040) (lf 54887) (lf 54887))) (node (node (lf 7259959083474566) (lf 222127) (lf 13080607619122) (lf 7259959083474566)) (node (lf 14911036943) (lf 24199063576) (lf 14911036943) (lf 14911036943)) (node (lf 34410429616) (lf 7472306008916026) (lf 34410429616) (lf 34410429616)) (node (lf 17073763371208) (lf 11426239368204) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14433815) (lf 219519) (lf 8390129521055848) (lf 14433815)) (node (lf 5516420680164066322) (lf 13218315528220) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 11688645606017036) (lf 14522663851022) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 12956659814015024) (lf 6907563439311886) (lf 12956659814015024) (lf 12956659814015024)))) (node (node (node (lf 99987) (lf 34560931567) (lf 13078728568868) (lf 99987)) (node (lf 5263726381305709572) (lf 52512328) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16255314473) (lf 45636648) (lf 16255314473) (lf 16255314473)) (node (lf 23368217) (lf 31730751544) (lf 23368217) (lf 23368217))) (node (node (lf 44898955) (lf 207143) (lf 16240641863722) (lf 44898955)) (node (lf 8245948021818506) (lf 25002275856) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17062194735) (lf 25010140206) (lf 17062194735) (lf 17062194735)) (node (lf 120483) (lf 11425701448712) (lf 120483) (lf 120483))) (node (node (lf 12853769) (lf 221519) (lf 16243326221368) (lf 12853769)) (node (lf 25682075279) (lf 26883428376) (lf 25682075279) (lf 25682075279)) (node (lf 15696546595972) (lf 27701320776) (lf 15696546595972) (lf 15696546595972)) (node (lf 121453) (lf 6908250365648908) (lf 121453) (lf 121453))) (node (node (lf 7656974857) (lf 14594741413912) (lf 7656974857) (lf 7656974857)) (node (lf 7664330261) (lf 50364444) (lf 7664330261) (lf 7664330261)) (node (lf 14321487285390) (lf 14525349788692) (lf 14321487285390) (lf 14321487285390)) (node (lf 13096848487663668) (lf 11289873106964) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 43326085) (lf 33881665) (lf 8598065532402724) (lf 43326085)) (node (lf 5299825683971458054) (lf 10464698314768) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471209515) (lf 14593515615272) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 15968447276606) (lf 63051) (lf 63051))) (node (node (lf 11839114384516) (lf 197939) (lf 9023439901874218) (lf 11839114384516)) (node (lf 8200149517) (lf 39860248) (lf 8200149517) (lf 8200149517)) (node (lf 25684696735) (lf 25011713076) (lf 25684696735) (lf 25684696735)) (node (lf 64346853) (lf 16785836371976) (lf 64346853) (lf 64346853))) (node (node (lf 14317311563912) (lf 220075) (lf 16243326221372) (lf 14317311563912)) (node (lf 8386960926004366) (lf 17063668104220) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 27030030985) (lf 14518635730952) (lf 27030030985) (lf 27030030985)) (node (lf 33349167) (lf 15961736378380) (lf 33349167) (lf 33349167))) (node (node (lf 41760395) (lf 99868) (lf 41760395) (lf 41760395)) (node (lf 15719492117) (lf 14177439076382) (lf 15719492117) (lf 15719492117)) (node (lf 54894225) (lf 16246159497252) (lf 54894225) (lf 54894225)) (node (lf 33354359) (lf 9019451219403796) (lf 33354359) (lf 33354359)))) (node (node (node (lf 39657095) (lf 198925) (lf 8174891259944998) (lf 39657095)) (node (lf 14105727527) (lf 13213483677712) (lf 14105727527) (lf 14105727527)) (node (lf 17205014647962) (lf 65073192) (lf 17205014647962) (lf 17205014647962)) (node (lf 24422941) (lf 16386429344872) (lf 24422941) (lf 24422941))) (node (node (lf 27821153931) (lf 205113) (lf 8386960908909616) (lf 27821153931)) (node (lf 12117892221068) (lf 14176633770008) (lf 12117892221068) (lf 12117892221068)) (node (lf 17071677) (lf 7471893155181622) (lf 17071677) (lf 17071677)) (node (lf 62770887) (lf 8313288797461516) (lf 62770887) (lf 62770887))) (node (node (lf 28628560531) (lf 205173) (lf 17624163474492) (lf 28628560531)) (node (lf 17064465) (lf 12804923349020) (lf 17064465) (lf 17064465)) (node (lf 104011) (lf 14519710525452) (lf 104011) (lf 104011)) (node (lf 33873517) (lf 9023160997433356) (lf 33873517) (lf 33873517))) (node (node (lf 25677346447) (lf 12805219316782) (lf 25677346447) (lf 25677346447)) (node (lf 15986880051) (lf 8738115021727774) (lf 15986880051) (lf 15986880051)) (node (lf 6128138514200037396) (lf 28364533802) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17345866297) (lf 8601224480872468) (lf 17345866297) (lf 17345866297))))) (node (node (node (node (lf 71301) (lf 66975475) (lf 12116654317604) (lf 71301)) (node (lf 22051) (lf 14594750326842) (lf 22051) (lf 22051)) (node (lf 7664855593) (lf 27690310686) (lf 7664855593) (lf 7664855593)) (node (lf 108231) (lf 14525357653042) (lf 108231) (lf 108231))) (node (node (lf 27017945737) (lf 218399) (lf 8389845784776742) (lf 27017945737)) (node (lf 5372023466279846922) (lf 23391656976) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740695583) (lf 7471479764576302) (lf 8740695583) (lf 8740695583)) (node (lf 6381115388755739682) (lf 10188751906824) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4464141) (lf 211273) (lf 17616110385202) (lf 4464141)) (node (lf 8468057615) (lf 24467500056) (lf 8468057615) (lf 8468057615)) (node (lf 102083) (lf 7473268081597498) (lf 102083) (lf 102083)) (node (lf 28628523) (lf 9018625511934988) (lf 28628523) (lf 28628523))) (node (node (lf 40185479) (lf 13425300239376) (lf 9023585662327912) (lf 40185479)) (node (lf 32662973107) (lf 12806265531420) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485732934) (lf 28357195790) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30729779) (lf 12113701527566) (lf 30729779) (lf 30729779)))) (node (node (node (lf 9703941) (lf 34560925375) (lf 16377276035108) (lf 9703941)) (node (lf 12392634598532) (lf 54101582) (lf 12392634598532) (lf 12392634598532)) (node (lf 16257413657) (lf 13768073439272) (lf 16257413657) (lf 16257413657)) (node (lf 65385173) (lf 25523158076) (lf 65385173) (lf 65385173))) (node (node (lf 53288587) (lf 199979) (lf 13491852310570) (lf 53288587)) (node (lf 8200149547) (lf 28491950096) (lf 8200149547) (lf 8200149547)) (node (lf 25954186927) (lf 8950048037044270) (lf 25954186927) (lf 25954186927)) (node (lf 117349) (lf 9018624975064072) (lf 117349) (lf 117349))) (node (node (lf 28089589389) (lf 217429) (lf 17618526308408) (lf 28089589389)) (node (lf 23533014671) (lf 8740313239693336) (lf 23533014671) (lf 23533014671)) (node (lf 54366919) (lf 33338486856) (lf 54366919) (lf 54366919)) (node (lf 62248164) (lf 8597100238495756) (lf 62248164) (lf 62248164))) (node (node (lf 29165431433) (lf 51138588) (lf 29165431433) (lf 29165431433)) (node (lf 15719492147) (lf 17070110579740) (lf 15719492147) (lf 15719492147)) (node (lf 107089) (lf 16246155302932) (lf 107089) (lf 107089)) (node (lf 33484564149) (lf 9018489146722324) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 51726981) (lf 67501761) (lf 9023164218658852) (lf 51726981)) (node (lf 31050256007) (lf 6414020422152208) (lf 31050256007) (lf 31050256007)) (node (lf 5660817894048293914) (lf 14594320924712) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113355) (lf 16795922131006) (lf 113355) (lf 113355))) (node (node (lf 23122482308) (lf 207155) (lf 23638077488) (lf 23122482308)) (node (lf 14645746213) (lf 6414433812757528) (lf 14645746213) (lf 14645746213)) (node (lf 34275684015) (lf 25817022516) (lf 34275684015) (lf 34275684015)) (node (lf 64342693) (lf 17610473240584) (lf 64342693) (lf 64342693))) (node (node (lf 40708755) (lf 204131) (lf 17618526308412) (lf 40708755)) (node (lf 6589010449) (lf 24172843036) (lf 6589010449) (lf 6589010449)) (node (lf 31327621829) (lf 14522662278152) (lf 31327621829) (lf 31327621829)) (node (lf 34288293583) (lf 17611010111500) (lf 34288293583) (lf 34288293583))) (node (node (lf 12803069781130) (lf 41436702) (lf 12803069781130) (lf 12803069781130)) (node (lf 24340417173) (lf 17475986542622) (lf 24340417173) (lf 24340417173)) (node (lf 43603) (lf 14523743888422) (lf 43603) (lf 43603)) (node (lf 66974455) (lf 17612083851284) (lf 66974455) (lf 66974455)))) (node (node (node (lf 52252295) (lf 206093) (lf 22295900198) (lf 52252295)) (node (lf 7663276581) (lf 10877015178256) (lf 7663276581) (lf 7663276581)) (node (lf 8740173341) (lf 24204306476) (lf 8740173341) (lf 8740173341)) (node (lf 65119) (lf 17624990548084) (lf 65119) (lf 65119))) (node (node (lf 23529857679) (lf 198973) (lf 8317829114798128) (lf 23529857679)) (node (lf 16241060825228) (lf 17475181236248) (lf 16241060825228) (lf 16241060825228)) (node (lf 8740172337) (lf 7261199237939254) (lf 8740172337) (lf 8740172337)) (node (lf 8671741968485542) (lf 9017388561344524) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28635902613) (lf 214393) (lf 8388199738548286) (lf 28635902613)) (node (lf 25950510737) (lf 45111324) (lf 25950510737) (lf 25950510737)) (node (lf 16108059722890) (lf 14523737072652) (lf 16108059722890) (lf 16108059722890)) (node (lf 29151825) (lf 9023573314296844) (lf 29151825) (lf 29151825))) (node (node (lf 25543128206) (lf 17065826906158) (lf 25543128206) (lf 25543128206)) (node (lf 5588619561984091174) (lf 8738252460682270) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8600134121530564) (lf 14527771484202) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6777925770117435448) (lf 6203878945082404) (lf 6777925770117435448) (lf 6777925770117435448))))) (node (node (node (node (lf 71303) (lf 65918651) (lf 8597103459721252) (lf 71303)) (node (lf 87715) (lf 14182002492992) (lf 87715) (lf 87715)) (node (lf 8739122713) (lf 34132786206) (lf 8739122713) (lf 8739122713)) (node (lf 102039) (lf 16246163167282) (lf 102039) (lf 102039))) (node (node (lf 13764334260870) (lf 202021) (lf 6697148158074922) (lf 13764334260870)) (node (lf 23533541003) (lf 24196966416) (lf 23533541003) (lf 23533541003)) (node (lf 17062723103) (lf 6767929756511278) (lf 17062723103) (lf 17062723103)) (node (lf 117443) (lf 6203737748031496) (lf 117443) (lf 117443))) (node (node (lf 12853775) (lf 211277) (lf 25517652024) (lf 12853775)) (node (lf 5444222897855679502) (lf 25004373016) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 26513989) (lf 33334816826) (lf 26513989) (lf 26513989)) (node (lf 62248651) (lf 11701117277196) (lf 62248651) (lf 62248651))) (node (node (lf 41758343) (lf 37766672) (lf 9023998516062316) (lf 41758343)) (node (lf 6556824359486610) (lf 17066889341980) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6020685853350202382) (lf 16383592684558) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64349875) (lf 15962004811790) (lf 64349875) (lf 64349875)))) (node (node (node (lf 18094597) (lf 17626477227246) (lf 14315683870756) (lf 18094597)) (node (lf 8034429470852228) (lf 65095288) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5624718865319612440) (lf 12806265531432) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 111257) (lf 28374507580) (lf 111257) (lf 111257))) (node (node (lf 72205) (lf 208171) (lf 16790399776810) (lf 72205)) (node (lf 6051088909) (lf 10878086297624) (lf 6051088909) (lf 6051088909)) (node (lf 25954184863) (lf 28499814446) (lf 25954184863) (lf 25954184863)) (node (lf 28625445) (lf 12112896221192) (lf 28625445) (lf 28625445))) (node (node (lf 23794621065) (lf 214359) (lf 16795500060728) (lf 23794621065)) (node (lf 32123999887) (lf 8953893374980120) (lf 32123999887) (lf 32123999887)) (node (lf 54365831) (lf 8951426721556558) (lf 54365831) (lf 54365831)) (node (lf 31871060140) (lf 15961736376332) (lf 31871060140) (lf 31871060140))) (node (node (lf 14863981684872) (lf 25007256604) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202250789) (lf 17488066179100) (lf 8202250789) (lf 8202250789)) (node (lf 21274185) (lf 14522132745252) (lf 21274185) (lf 21274185)) (node (lf 32943483573) (lf 11702189970452) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 10228231) (lf 203659) (lf 6204154091426854) (lf 10228231)) (node (lf 15829951136902) (lf 20438855696) (lf 15829951136902) (lf 15829951136902)) (node (lf 25684694683) (lf 17069305270312) (lf 25684694683) (lf 25684694683)) (node (lf 128723) (lf 16383606840388) (lf 128723) (lf 128723))) (node (node (lf 10611335695) (lf 210231) (lf 16378886647856) (lf 10611335695)) (node (lf 23801976461) (lf 8736602387921944) (lf 23801976461) (lf 23801976461)) (node (lf 8950050334534830) (lf 8739904680926260) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 29151847) (lf 8390116636153864) (lf 29151847) (lf 29151847))) (node (node (lf 76309) (lf 201071) (lf 16795500060732) (lf 76309)) (node (lf 12869137) (lf 26862440476) (lf 12869137) (lf 12869137)) (node (lf 29180138121) (lf 28355622920) (lf 29180138121) (lf 29180138121)) (node (lf 34288291503) (lf 8176262159829004) (lf 34288291503) (lf 34288291503))) (node (node (lf 16005653) (lf 28496930856) (lf 16005653) (lf 16005653)) (node (lf 24340154516) (lf 6415534129699870) (lf 24340154516) (lf 24340154516)) (node (lf 108227) (lf 14526159816742) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 16375128553492) (lf 64874167) (lf 64874167)))) (node (node (node (lf 9808650761) (lf 211217) (lf 16240104992806) (lf 9808650761)) (node (lf 14107824677) (lf 21244165136) (lf 14107824677) (lf 14107824677)) (node (lf 8740166173) (lf 8739491290320940) (lf 8740166173) (lf 8740166173)) (node (lf 34417520848) (lf 6202088480577544) (lf 34417520848) (lf 34417520848))) (node (node (lf 27824823947) (lf 207165) (lf 9023165829271600) (lf 27824823947)) (node (lf 8468586027) (lf 23125317656) (lf 8468586027) (lf 8468586027)) (node (lf 17068593) (lf 26891292726) (lf 17068593) (lf 17068593)) (node (lf 27562537) (lf 11288799365132) (lf 27562537) (lf 27562537))) (node (node (lf 14592728181394) (lf 199555) (lf 8388200543854660) (lf 14592728181394)) (node (lf 13217941772432) (lf 12805191785500) (lf 13217941772432) (lf 13217941772432)) (node (lf 28615237) (lf 14527763619852) (lf 28615237) (lf 28615237)) (node (lf 33872489) (lf 11289067800590) (lf 33872489) (lf 33872489))) (node (node (lf 8141329) (lf 17480965225518) (lf 8141329) (lf 8141329)) (node (lf 25683650215) (lf 7260783699850270) (lf 25683650215) (lf 25683650215)) (node (lf 8600133718083732) (lf 16795916888106) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34559355625) (lf 8314941286140964) (lf 34559355625) (lf 34559355625))))) (node (node (node (node (lf 75403) (lf 6886012574028577854) (lf 8386134664569892) (lf 75403)) (node (lf 5262036981152760836) (lf 51216448) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16255315481) (lf 12530312829992) (lf 16255315481) (lf 16255315481)) (node (lf 23374409) (lf 28369779768) (lf 23374409) (lf 23374409))) (node (node (lf 11278859) (lf 197927) (lf 8315766725174314) (lf 11278859)) (node (lf 25144678027) (lf 24465402896) (lf 25144678027) (lf 25144678027)) (node (lf 8471207455) (lf 8949360842271790) (lf 8471207455) (lf 8471207455)) (node (lf 118467) (lf 8174062599686152) (lf 118467) (lf 118467))) (node (node (lf 6581131785) (lf 213327) (lf 32779565112) (lf 6581131785)) (node (lf 32124526251) (lf 8738938850148376) (lf 32124526251) (lf 32124526251)) (node (lf 15696547384002) (lf 8951012525644864) (lf 15696547384002) (lf 15696547384002)) (node (lf 62772907) (lf 8315212942824460) (lf 62772907) (lf 62772907))) (node (node (lf 78361) (lf 26212317208) (lf 78361) (lf 78361)) (node (lf 8527424342803602) (lf 17067426214940) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132931215) (lf 14523470733332) (lf 32132931215) (lf 32132931215)) (node (lf 125557) (lf 8599299530203150) (lf 125557) (lf 125557)))) (node (node (node (lf 39129733) (lf 17557085609150) (lf 16789594470436) (lf 39129733)) (node (lf 13838868007) (lf 66668158) (lf 13838868007) (lf 13838868007)) (node (lf 8202774059) (lf 47737896) (lf 8202774059) (lf 8202774059)) (node (lf 47691) (lf 31999188028) (lf 47691) (lf 47691))) (node (node (lf 11811341) (lf 220463) (lf 8319477576945706) (lf 11811341)) (node (lf 14641550861) (lf 12802238986264) (lf 14641550861) (lf 14641550861)) (node (lf 34276212383) (lf 34136980526) (lf 34276212383) (lf 34276212383)) (node (lf 62247653) (lf 18269368328) (lf 62247653) (lf 62247653))) (node (node (lf 12114126772360) (lf 212315) (lf 16799258171448) (lf 12114126772360)) (node (lf 32128196239) (lf 12528165338140) (lf 32128196239) (lf 32128196239)) (node (lf 5912387943877872708) (lf 33341632596) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29152815) (lf 17611010109452) (lf 29152815) (lf 29152815))) (node (node (lf 8141339) (lf 28505319452) (lf 8141339) (lf 8141339)) (node (lf 15718443557) (lf 12528165343262) (lf 15718443557) (lf 15718443557)) (node (lf 41489) (lf 28362962980) (lf 41489) (lf 41489)) (node (lf 8742593090398388) (lf 8315626333429780) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 37556871) (lf 220075) (lf 12116922753062) (lf 37556871)) (node (lf 5513169417) (lf 11839088900112) (lf 5513169417) (lf 5513169417)) (node (lf 13081846043802) (lf 17482429013032) (lf 13081846043802) (lf 13081846043802)) (node (lf 128667) (lf 16246171031632) (lf 128667) (lf 128667))) (node (node (lf 10615537167) (lf 219447) (lf 15966568216624) (lf 10615537167)) (node (lf 31855040141) (lf 12527360036888) (lf 31855040141) (lf 31855040141)) (node (lf 8949980942916766) (lf 8953897133076532) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 64869095) (lf 6202226456402956) (lf 64869095) (lf 64869095))) (node (node (lf 11422415381) (lf 216433) (lf 17623358165052) (lf 11422415381)) (node (lf 12868113) (lf 20508) (lf 12868113) (lf 12868113)) (node (lf 8177095005538440) (lf 15971274248200) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16455422287022) (lf 8388193027661836) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 81439) (lf 45172268) (lf 81439) (lf 81439)) (node (lf 32796657812) (lf 7471065300229150) (lf 32796657812) (lf 32796657812)) (node (lf 11967695381) (lf 16383598976038) (lf 11967695381) (lf 11967695381)) (node (lf 8953906156129462) (lf 8388194101403668) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 4758337232222555140) (lf 198933) (lf 16240104994854) (lf 4758337232222555140)) (node (lf 14105727497) (lf 37769232) (lf 14105727497) (lf 14105727497)) (node (lf 11122461266434076) (lf 8951009841290284) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 67219664) (lf 8313150821636104) (lf 67219664) (lf 67219664))) (node (node (lf 6132957785691270) (lf 215361) (lf 23906512946) (lf 6132957785691270)) (node (lf 6589009423) (lf 8737701899557912) (lf 6589009423) (lf 6589009423)) (node (lf 50691248) (lf 33333768246) (lf 50691248) (lf 50691248)) (node (lf 33481411273) (lf 8314800625960972) (lf 33481411273) (lf 33481411273))) (node (node (lf 77335) (lf 211867) (lf 9023580830489668) (lf 77335)) (node (lf 7933291059) (lf 14591904996380) (lf 7933291059) (lf 7933291059)) (node (lf 11688645606020164) (lf 16795909023756) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 28615217) (lf 8314800894396430) (lf 28615217) (lf 28615217))) (node (node (lf 17055249) (lf 51210292) (lf 17055249) (lf 17055249)) (node (lf 33201942183) (lf 7050089782607902) (lf 33201942183) (lf 33201942183)) (node (lf 42567) (lf 28366108720) (lf 42567) (lf 42567)) (node (lf 17144231350488) (lf 11704337454116) (lf 17144231350488) (lf 17144231350488)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x982cdea3f964d71c5a4d5981cf9e41c6603265a4d197fc31a0f583720da81c697f636383385028d865ff0b2a5d145fd20e45f65fb11d87e997dd30a45dd2c245d4be72ea8be597ce5d63f864030b882d201448070e483e5200c80230c8805457d15e90086d197bc32297acc620da65e73288ca623164c3262a4c1978cb3e08265df329a52d976c11e8de65d78dd92d9974c1120418051973cc760da65cb22791b2971d2f647565c32e78a2a2f265bf01e819546bd2fe46b4ea33a8a5b596ee51e4b552674bf926630265b73ea8fb2356520b483920996cd30a491d2c249163473e488268d142971f787ea0a5871196bcc320f665ab1bf8375969c9968d34be70b78be5968cc4a3798fe594dccde255a535967c7161ed659b3718e09965c15201465933e98ff9963cd8a118658b25ba58a02f83e1962c96e94ca4ce961c38a0146583258a34d8eccbaa8ec657f0e383d595ec3d695dc2660dc51b74b891b595ccfa23e68d59936e4da4be52cb4b492c995bc97e41c8cbe0f6656b408901e356656702282e6958c03e067655f409899641f655b2ea8be52f7cbaa2f765570a8872d04cc32e2998c3504bc12e0068131954cdba953cd7e382654b3a88eae35665473d78f6635665431c588bd94fc6fe883653b31e836994dce8e410653325ba52f0cc83d994acc7a93765270e381c60f551c348391c1948ce32152651f4bf92f9946cfa60cca5171c58809944ccde3e5892240f650f3378f96254903d941cc5e335a505942ca5e2b165074288cf5940ca8a495d25693fd2f648864fb31ea4e593dc9860cca34d93cd2f64c0510749592f644164ef4098f9e426896641c64eb31a90723288cf5939c31a0da64e336e906d937c3220da511f4a3911d443d2f644364db4bf91f5935c3223ed8809934c31a8d364cf0e383d9111c07611164cb2b6a369376cdda3758c35931ce3e3ae64c3409a4bf3ed9071401c42a376900592ec08a067510b4a3910992dc14e06364b335f8e0592bcd7e39964ab16ca3c5929c25a063646f3638e6d90dc16233063a7053a3a5068c43291b419b066801e06863bb100886544be43644b513f31c8c35340cdd238fa3ba12c448330c836d000c41647191ce4bb92b244f913212184823408002112649710ca495928cd9a3dd649f1918dc6901583b60f983a1c5984147ad2b247a649b0fb9581925c2a21e9a3a9184c142184851d924c9fa1bc648f00682e5921c15a921648b4569125921c63a15264830ec8181298ca622b1647f16b854d91eca162f18a392f5cbd60bd647710c8d3635184b200c873d91cc3b691a646f00b803e12c8d3a1cf646b04e822206064673168c35918cd82382500703784ad38ec09a38e4ff73fd8c16401645f0e68396014645b107887a272a3dd915c0a601450d34bc90d1914cd46397644f09086d1912cd463ae644708886d1910cdba905643f10687ca1c2643b44f92ee46086d190dd2d247964330f481fd90bc08e067642b053819d463d2ee46364270ec88f5908c242060641f3868e5d906c0de30d64174178eb9904cdba382640f36e8e05485d2164b3d2b24b3640b8f688f9293ca1a293640703484a9900d2f246163ff12884a600b8d3615463fb4bb913d8fdc4260278da211a514736e8fee38150af42b91454a9d16e42ecd1e42e92a58fcca1e0358b463738a718fbce1e14663eb450a3e74bc915d8efc42618ca3e61198d22349a3bd8f9c01a00784aa34d85498f8cdc6381519b0a4870542cd0b246663df0ed813e15d88f6145a3db45691dd8f5d15a43363d3286809e3688a458f3ca1a0278da229263cb286809e3688a4d456d2ee45663c738c8e65464d2f246463c3108800e029870e1f084ad8efc4aa8eec02e15263b73068811437d28a43763b33358be58ebc9e25d352134b492118eacf2e1ce63a718d85418e8c4260278da211963334b4912d4a6d0ae4a68d1d39cccd63158cf139ace6a3498e71083c41e02d8612122420b082802e0836327216883221795bd8c8c83a21896118c6e31a8c9a3123b3a3218c6e3268c658ef2dd8de68c0583360c8dee63b63278c98eee3b2a3318c9e3263b6a32d605c15a38c85515e2d2de4b891fd385ce165e28dea605639f4b9922b4b092295e5cc662e48cf1385cdee3799795384ce163488e118e6cbaa3158c358e5ce3e3af6393229873e35185518e3ce42152638b233a38740b902a35663838d683e62b2c38e0144abf2b28c122af4e3b2868bda3668a4d38dce3a38d8cc18dfcc760db637b31d83718ddd2f6495525b0e38169492d25a4b8911142fd0be492637314a88c98dbca5e2d5636b2978b862d3636740990758d8dd4a75b84d675d635f38f85513b1cd3a3518f363af907d3b0cec634d8ec1230cc7a0dc43770e088e222743630dd8c1a0d848bf2308cbe22f635b0c9838a0f9635719e84b18d4cd82380634f0e483d98d2c81a242a3471bf87e18d0c6fe23587998cfcede3b4a2b1054c14a0548cc18cec2a21cd63370228191) (ReplayFast.packedGroup 6 0x9f2e5d63f667a3489926e2a182fe9e867c749a92e99f0cd828d4a7bf34e8f759eecd9a28f67b7425a6459eccf2a3dd67af0c781259ead02641f67a70c8a7a303983719e7ca5e2d2679b0c883719e5cdea2138fe99e4c66e8e5678f2b492753cecf9a3ce448330584819e2c0922906787295a499076c1da014678307a81f2014528f034928d9dfcdf299a677b3e7906d9ddc2ae039836198ccc1298c677330c83719dbc31a0dc676b39d907d9d9ca263cf8bdd9d8c9a20f6675f491930a411650328a8cca9408bcd97ce5f22f4675b33783063e5926a4c390399d5cb1e96c9039065c14606567530cc8fb626888099d3cfb6268907d9cecf8e9ce674b265a74740990719d0d246446673f3a390419cece8a40e673730a90019cccc8e40e453f14f88c933bcc5633b502f40ba4859cbc03e0b9672b2a292574958bc99aae6aa2f24b4338d8b422b7666720fa6659c9ca562c867230218a410cdcc2e2d3432b0cd83299c7c1ce932671b96c8b1d9c5ca2a2f38afe9c4d236497670f0d19d899c2cb2a96c90419a4ccca28aa6922f352c742f92c593fca7e93f8afd9c1c29e0f567030c980519bfc3d60e489ad9bed0a633f66f73668a453e1e5d62f24f7b3e18d2a3de66f30c982a9221c88649d528342d92819add01240f66b33618a45988ceca2c7658b9628fd9987cde62a24da30278da211b658b3008a7d926cad22c764931c5880191fd23a2c7645b0268a458ffce8e25390458fbce8a2c763df3e98ffd8f0c07e0218be18e9c3368e4c0ca30d4cef3358ced0cac32a014522f2bf8b1e48e922d8d5cc629ac6343421a61d8c8c33296252ff10aa3c14bdc41e8f752f33e5a6214bbc3f692652e317ba4594b7c4328e452d3206a3414b0c78e9ad444735e84454acc42e8ff52ab16ba3a54a8c42e91f46131068611340c42e340529f194a4914a5c85a8c8519b10891994a4c41e8fb528f10aa3551c3c4221c3470b10887091c4c4221c447071088705122c41a12244931068491121c41a121451f107851d145c41e14545231078521146c41e1464527107852528eca1628e44431058441113c4161134b233368b212f4cb9e2f44bcb2e78bc940fccde40f43cb33883c9410ccde410503b3379039412ccde4124b2f3368b2d2caccda2ca4b1f3368b1d2c9ccda2c9444b105844910fc41610f527b4a3927949ad28e49a40174b48015440d2d244050c74b490c5472d2d2472527f4bc927d478d2f2478512b4bc912948dd2c248d50f74b090f5455d2c2455526f4b8926d4a2d2e24b752734bd927148cd2f648c51a74bd91a549dd2fe49d51d34bf91d145cd2fe45c51f347c92a9486d1f248650eb4a290e9432d28a43251cf4ac91cd4a1d2ee4a150e74bb90e5347d29e34752874a48d1d4a0d2a2347527f4a58d1d325d282325527b4a18c9549dd27a325527349f8c95302d272302526f49b8c0949ad27630250ab49a8c09005d0aa005448f106848d9bbc8a61518d46150803e1ce66eb0c683d9411ccde411667731ea675955c432955648710ba485901c42a901581710b98158eac4328ea638f10ba38d8d7c42e8d7446f109846d11ac42611a4a3f2868a3d292ca1a2924f3b2ec8f390aacbb60aa44631098461119c426119445f109845d12bc42a12b44b310a84b1150c42e15044ab10a84a9129c42a12944a310a84a12fbcbaa2fb4be32ea8be12facbaa2fa4adf2888add290ca1a290414b052a335291ca1a2914a732878a71154c42e154454710b8545153c42e153454b10b85491cec4321ce473f10c873d1cdc4321cd472f10c872d1ccc4321cc633b10ca3399b9c322230649f10aa49d8efc5aa8ef66e33198cf59b7cc6a33d66db94980519b5c1de9b4c39226383dd9b3c07a04866cb268a5dd9b1cd823dca6c334e8e05938cfb293866bf30c83699aeca5e30d66b71e0879281266b30da83720b3a5d19abc0e69aaca262ae66a72f19c119a8cc9e33c669f1b28f119a6c11e0c6a379970cc3e97064ff93f92319a5c3220db66934958a7d071c1c607480519a3cc2e2b1668b0b7a5ed963c426963668793689f59a0cdea88c667f1b189f5489d2e248952fb3f992d64bf8cde4be903d465d2d246564f34048cde24e8f9640f51d793c91d599ec0e623066773e9900199cd01224ea5a999bc28a0f58106044838a2b2666b20ea6673e48fe5998c9a292f60e711da0e5997d23a487665b07ea36d2f3cb9e2f366574ad8f11994ca562a14f173c592de4b892b9993c4261ec664b4008dc230d66473e78ff9990ca2a29f66371eca6361ed50b7005928a42d64d7262a4d598fcd7e356663b1409d4598dc096119663330b836598bc176781662b079a369989cfe63a2a61398492e5498d28e498520f31b8cf543ed20e43e40d7035820548ed2fe48e65770c6a575987ccde3e3a61d986e61a3c4652310ba521988c94e97e661f3a38f12411a61b94792b52fecbfa2fd87e9985cb9e31082be3d28cce2f466133c492bf4b092bd983cc1a30c8ff9)) (q (ReplayFast.packedGroup 6 0x3dc48832208885a9ccd763c78f4da9bc92e24889165f5689fa278181a9ac03a3566a674378181a98c0aea906a5f37484a9a96c88e1f18709a95c7d21216a53388851da93c0be0816a4b0318051a91c35203d6a4336d848953ace22a0454a752994ea0fa94cda8fc15a8d76a3b1f2987da8dc34a55c6a33050aa2f17ca813a0486d1a8acdd29015da301a843d74ecc7a4004c071dc877a81f47df1f784ee13a9da11f7e0861409d391f6c7de30187d9a89c15a1978549a04e8121476a2319b8549a87c13e17a851da32c976a326a1b4288cfe09e8a11a85ce964106a133e3908640e6a0f1b789fd8d4cf2e1cd4f5b34e8f5a8d467e7352a9469f98eb50f4c3d2283694f01e8256a53603ba83877a1d3a039a83e05a1d8a201a82ce2639769c7030835aa714aa72a98d860218a49a81cd7e3638ff1a80c29e05580519cfd0129cf69ff0348fb1a7ec33225b83e1a7dce8a8fb8f969d769f331881120b68365a7bde4a80885a287069eb151855205385e1a79cf1e90f69e30218d862a98a45a77ce3236585ba399642f16da42da76c476253a0e1a43cf8ea4369d737a883a11da0e9a74c63e15269cfa72a0567fa84d274f69cba7284ba13a9d55a72dd8612fa0e9a5ccdea5ab5d4b379985d74bdd2e13984ce13f9d2574bdd2e13c84c27525d2fa5c9d2d60cd83637a9831a71c07e04a69c31efa9bf0a8873da6ecbc663069b70f18e15a61e9b6a619e2e15c9df1a61c57ea6169b77a4a07615ba169a6ce9b215d859a80469b378f856a77f69af15fa2a5a6ac25a09d8b4da69c01a00c82e9a68e18615aa09d7a0c04600a819d78cde8278ca17615d9ea578cc57a1699e317a0e28e856857e7a0699f0e78cc1a66c082a65cd96119699379a8fd67a7598719884a5615d98637a9855a63cd9e118698b05f817a5326987168a001a60c08e11761472f1a145a5fc662a5d697b18fa97738f8545a5cc4da7f7696f00f82f5a5acbde0bd69673658461a58c08a0bd695f334817e0ee528f374928da56ccd63158cf536fcdbe3ef502f0e488c622f902e0f7695702680519adcf8e9ad41ef07d81ee0146953024a94f0518191a52c0960278be1a51cd3e3528ebda50cd320098d560b98f76956693f36e8e02a4ecd263af4fb312c8fb2374907da4dce5a63769333238b1da4bd30a491a3eda48cc56335a91e3cba33aa48692b3638f75a49cc56335a91b2f7a91a95669233dd8d9a2f8691f9568bde0a8a91b02682e5a45cca232988c9a44c52a174690f3f8a5ba40e690b0068191a41cdda12c4adb30b832e2d38ada0146903253a719a3fc08a0248be19c6ce962958ad29c69049071e8e207168fb4918c09071c1c6a3de8e20f883de0cb8ac9a3ce5b641e41cb07281d60146857023a855a3bc1460814ea341c8ea241d68eb0e483dda39cc1a30b8ac1a38c38a0c983d99bcc38a9bc68df24d830e46a838646f911e0f268db25883dd99cc326960479b98582be23886fe1e651d799c91d693c68d701e8191a34cad22c968cf14a88bd9c5cf361cd67030cba7018fbcb762b48a568fb66232dd8ad2988a715a32c1de0f768c70fa9825972c6fe24da5ca46a68c32e38cf995bd09e95b68bf0c1830259f68bb3e48f8e5cd5a6f69b8e9265c656f96b8cf63058c1a95b67c79f18fe5a2dcc662e48ac5a2cd08655a65af3298ca225fa5ae25f9071a2bc9760f868ab100952da29cc662e48cfda28c1fa0f751ab0c391a9a07cade330634706fa81e0f251ab24da345084c2122e381fd1e6d1aa1e6689f8cc90d5a26cf923e39a01a25cc1a33d688ba22a89aa25a12a1669e21a26c55a161858278b689715a856e792688ba22a02277a85767fe688ba229de6163a001a24c55a162858285a688f15a8572870688b158855e77c433b0a68339a21c096a20cd9e11b687fa1f895625097d5a1fd7ae2519929a1ee87224e89525ec6877379a341a1cc94a24c894e5fe686f3328ad29a48eee9c5686b411a86796e8fe52aad1c24124a932aa8a9230d68633708dbe30d685ba168b4da17cb76940685b19f8b4944bd12e240685736585ca11b685367d98222549a81a0fd60aa0f97cda13cf4a332a5f1a12ca2a2f368473d2952d67ecf8e3e499f9a10c8c68e388bda0fc3f654a652305085f214545bf16fa521a0ed8260fd95618dcc95e8dc526314e8d59470d1c24c451ab49891a9a0dcf4a598683396ea4f1a04e3e646142fba048ab50bbc2fa00882eda0bcc6a964682b30fa715a09ce8e41168230568051a07e7422ca681b404894240f681705385499b3c0c69b368130218a4da03ca22330680b3678f71280c95e28068073788f11a00cdba95a67ff4009022407a7fb36e8d82356673f250a73d9fdcc1a305895a94567f3023846d9fbcd8e9face2635667e725e9071991d09a9914eab40988c53a7ceaa3a78d599f8c2be9a467df0e381ee0f567a33798c4a3e38cde2b48a563a28b1e49092469e8930a32290399f6e3c20d867d729c8c359f4c2be7ed67cf31b8369) (ReplayFast.packedGroup 6 0x49f6c13314885e3f96c0f2b48a56af36c0b0538051b01e02aa1fa135888cf923e399e9884d99e3d29a417cedc0a7328ee27355f1b7ce9efe15a9f1984fe13e85da22221fa28d84fe21285a887684f6213223887a884618b8538fd28626c032878bae30d4f0f3968f0daffc18606280513e1cc423e164b392c8d7ea9a6bfb192864241f6bf718d86322046bf31c882a9797cc0e3098365774de5e2f19dd10aac3160aa6bef3038c260da66bf305a6bd871c31e03861bb10c842a2035f7786ea1c62f19f75868e1a227889d627ba1b5868ebee86889e688b6bef27689ce86762878a19f9e2f1a25da5cca6603857e724497e5a13cac62ae8d8629366ab02fa62701e812591fdb1a30d537b4c0a5c622752572e78cca49c4fe34de937e0144fdf379a9712fcce8a3f78f122fca47e4ad4fdf3e3a6253d1d25629f4d1f3d18f421c490b23474aff3108f4aa138fe20ab92da0d9a37630ba6a928bcb763958a2e2bf4bf73f78bf63fa6beb2dd8de69406be73e3abe33a2a797411a5b2a3466133d28c421b18dea984a7953e1cf863fa6bdf1ef87ae3cb873daf6d3a24e98051af5c31e0438365af4c98e8d368970f783e2329a895af3cf8e4048e8a9d56bcb3388ad22958a7e487923a49983c22c846bb23686ba27d676b3198b8633c52772958ad22e78cca28a8a7e487923a49d8b1e402a769af1c3e20f78c1a3298cf1af0c9162429735aefc33226683e1aeecb8eaed8c1233c6bb70798eb22d56bb39568bda3cf8a263faa39e29f6baf2e38cf23048c1a2d38cba0f56bab332a849ae9cd4210a842e3538eb61a155cb37a8de657257e724289165f96ba3289ab71972c386972685f30fa85d940cc3e940669330fa691ae7c27a1bd6a1f158aa1d451cd8245169e71d4a9e58ffcf968ff688f0c983d5301c782301687f156a88da1ee87e40da879999cc5299952ef0ff92edae3d08aae3489b3668899ae6cdba92c59873749985a74ce3ea74642f053a42dae5c082117682f428a82d9edcc6a9ed67630cca761111c41611152ab10b92a9340c6623404ec73cc8ec5ae4c31a9604bdb3158bd9a21c7aaa216b8f4048916ae06b8b0c8a7cdae1ce8aa4c9041ae0cf8e40f64672eaa4652d0ccc20578b412a3c0ca2a38a7148bcad248b6b7f1ef87ae3cb8f71addc3920f56b6f0c68372949a5d18bdcbae2878c7a3e78c357cfdf3e8bd87761e2a0598bde2368b1877e81d60a739693c17cfe27e829876e8b15ec706b9f3d3beeb767b1ab6e3be909e8bd6b733158cd62f76b5b2888d4a2878d3e2e3ab5a2d362f79f9ab728bd9465adcccd6ad8ab719f9ca1a2878d3e34b8c662e48e062ad62f752094722868d4a34f8d2e38094522dd8a2a379a2e62e3945e3ad8e8a8bd4efb2868d3e34ba95aa298e0251c94665148de628aa2f28be8efa396a1d21b893c17b1d0a231a8cfe33d8ca27b18e769deab762e394823a2945d7b1d0a231a8cf63288cfe7b1a7e62e3ab759f9cd4a34fa7e63ad5ec74288d3e34b9ec6addab7ba298e09addd33a0fb938d7b1d0a231aab72adb8a1a00a804674e8c320dcaa1a0649ec6adda32a8bf8afa7b76b773bba2c2add9ed17b1e2b67b1ab770ec938dadcd38e0fa9355adbcd4a34b8e5dadacf9e4269d39ad9c97a2836b632868d5234b8c622f88bde0b78f759f9cd3e3e7909a9f96b5f31ea6450d6c35a30d63078c0a1da3b5a305ad6c1e63ae8b49ad5ceba2d667e79f9906d4fbce923a293edad4dd3e134a055ad3e9ca8156b4b31d8ac1ad1e8e68de6b431b88a11acfc436a61859ea6c48af22b8cc1acee9ea1746b372eb8a1e81ecfb681e6b333178be1881cc7a2eb8a1e3e9a07b0c88c3580fe03e81ea05e1d5a23981ec74a1d1a07980fe03e881876e8856b2f5158a2a51a52a305392a138aea0a3978e2a41b6b2b2958cd23138a2a0ad8bce9a4925248ea62174bdd2ea72ab2a81584f674f6b2ba72a0252f6ccd62f8489b2f68a49225c89a32488959ffcc6a4258f9e9ed907a9ff9071a88c15a38faa21ac9d0822846833314a83299947e73148f920c1a66620f92d646b87e5ac8c0923648a4dac7cdc6362846600684a9ac6c34a55d6b171508546007aaf116fc14e16f6b1310c842e2336b0f3928d599b3c26e9b36b0b0318121ac1cd36152418f09c818dac0e4da4116aff10b854e3528051abec0260676af73628465a65c08ea656af33498465abbc14e1506aeb362aae70238465ab8e48a7686adf37184a5ab6c4e61619835ab5d0c64586ad3362aacf0208465ab2d13643280f5ab1d0ca44d6a6b34d8e65127c53214b849ea9a84adab0c3ea4e96473019a471aafcab20496abb25a89fdaadc34a560689fa27844d127cd3e1278051aaccdc612b6aaf03180be1a26aab371aaa703184adaa8ce1e1476a9f3a29969aa6cdd21296a9743791edaa4c0d21286a8f01f8125a99c0660edaa65aa2c0c612a6a8703184a1aa0cdc612a6a7fa9f979e2529881a9fc956253977da9ec6e227f6a771f296a1221cfee))) (q (q (ReplayFast.packedGroup 6 0x4e293820f087422708fc2338a4de5afadba5cc891e0c3809eb4597725d9847a5d687bb429a8a511eccca3108b9e0c38f923388df23e1a77eb31a7c64b592da29691ae947a3761f8ab82a12900e347409f31ba4de5cc8f92b6e96be4e293823f090361b18deab4a97662e78c429f1a66a29492d64b991ae4af87e21fa86fa11d847a394975a2e4811ea2d8abaa13a6c602787b9394cdea3e1aca6295ad0a3d08e51b4ace723358b5e2e48b8e5d6ad2a5d86dc702f8051b29cc4ab296dc30448361b4acc4ab4a6dbf2e4811ea138c2e9766dbb21688325a8677f312a77d0c0c3020c3961db6dc52a17345271868525b6cd76628a9759b4ced326866daf5578a2a5556bf30e5abf1b6ac85a20c987db69c6aa1b3951db68c2d60d86af3023814e16daaf215241af65a81ae547592b041abfe0a149272499929b67cd621136d9b1b196b5b65cc2e0dc6d9314d88cd962ca2a962a785b63e8fe06467872d8a785b62c6ce1aa9495b61d0a64836d832db8f11b5ecc4a3798a562e7a7c5aeccb9239c520731b8cf13d6c8ea5d04b1f3c492c62ca4aff3ed83229ea8b3630d43c34818afe2708fc2b4583fe0fc94d62c783fa0fc884a2bf8fc23388e723158cd62e38b5e2e4958e5d097625d689122358ad23128de62958feaaecac1a49082da5c18b223d683c28a29c729f1899e3e49731928cbe2928a559b5dd69a1b094c1984e3f230d4b1f2c792070fc97152c7cafe2708fc2338884a0ff83f20fe94d6563ad1639c8c563358b5e2e48b8e5d697623128de63fa8ad2295abb24908b1e0b68b22b418e763d683c60f09706264a7aa7238f8a9f14feb3798c4a4a28fea300a5a142fd0be4814affb5da6123f08f7a0ff83f20fe8cca5d0971656394d62128f4a2358c6eb5e8b920479c828ab8afe3e28f925cc83229aead7f2d99761984ed7698483f2b5ed75a5c5884a3d28f865af588b2dd9889984e6120fc83fa5636613984ad770fc9765b5cc2ae97366133328c760ff83f253597162e49796047884a3268afe3e28f923e397325dc8322262a6ba5afa6129ea6d6f14aa915984ce765d88b669846d6b3d299b1b51c85a2129869b40c84eb565877216883261d58ab37998a9962ed02b5a4d1f0a48d1d622ccca28a8de696252af66788266794e9b2b4ad45395cdea6224e533948e564ab8e99b5acc423328bc9323d252497a51e48d8c8e40f64b716da4b5b59cfb6262a7a9962cc4a9626d6393686b9b57cf8e0e18946404acc6ae093024c1a5c64a28fda1dd875222766432dda641962cbca497a37648a92da9626d5b37a8bf5b55ce462b76d53b408bc9b53d22629f6d4b295a4fdb51cb6a2c86d43379a665b4fcc568ec6d3b3198a5e2e18ab9b4de84e0248ab99d9ccca379a84a9a4a37630092da968527f315a8fe9c342fb2e18a5e31982fa49f4feb4a292263faa76629f6d3328a9a25b4bcfb6267907db4aca56aec6d273968b09b48cbfe49c6d1f3ed906db46cb8e39c6d17429a959b44cad2495514f42d914db43cb8a8db6d0b3798b763c46d072d981beb0567432d981be0f2a742b056d03491925db3fcbfe9266cfb34c8d563dd6cf7023ac519efcd229ef6cf388f87868186cef34b8d523dd6c83348ac81b3acd3e3548fbeb006ce734b8d3e3806b5734f8a1e3528a22ad56ce334c8d4238165f3310a5f1323cc8e2c06cdf16c8e69b36c8122008fae1ce6cd79479045b34cdeab316ccf49b8c95b32c85220f9989b31cf8e40489464be6cc33498d363816cbf0258469b2ec7a62336cb72ac8e11b2cc66660569c3a7087b1b2bcd2634a9031b2ac2a21ce6ca72dd8f15a19cf8ea19ab81399cd323538e65a19cdeaa196c93379ac91b28e3d2adc6c9fadcac9b3c98f763488fbdb25c4a212980da3764f5b9ac8f5aadc670f315a3b29bd8bd931fe24a0f19f2d291caa28f08a452c3ce5a1af817a7964a67299a4652c1cb0631f8b0d748dd229c36c47427ac45b24c6ae8d058ab37a98a9752cdea75266b32a7a6b1b23c2a22316c8b3658469b21ce323976c8334d8e5d3d6cd823d68f75aaec6d6aae6c7f2e38addb1ecd263518f75b1de452a4a6c7302f812192fd09e25ca4bdb1bcf923e39881b1acd263518f71b19cd9e170aae5b18e27281684f27625d230d28352748603b1fb873d7e5c5c639a5f8712588117d5c6b68794d9b366809229347f780e9f967d5874a7e147f31fd87f230d6c5f3ed9079914cd2a914670f9c39f957e7df9e0d19d91b16ce9606ca8d1076cd9611b41cf07381d9b15c5362326c533678469b13cd8e3dc6c4b0798b513e1cdf23328a2a3e16367259a3658edcc168ed6c472598a05862e18a85f6c43251a6b5b0fc9669d16c3b3678f75b0dc4261eb6c333788ac5b0bc96aa836c2b14388a1b09c0e60ababe9b08e3c20d96c1f1b186ce53f6c1b1aa890e3a489f63c492be48054fb3798dea53e6a6f247891267657e7a9b97e65fe6c173a4a8d1942c01a00781fd49fcc662e1a5093c5cf163f94e573958e52) (ReplayFast.packedGroup 6 0x80d475b1d6878e8105f4b7d29f521d79f597e0c7927e087667ec47931e487861d8a219a61c02e0078121111e986a6c85a615e9de5018c06211180fdb9dc02e00784aa14b8465b9ccd621126e6f12e8449a54e952a538ab9a28c976a2865b396caa15ae1c952a7d4b27947923a3a28b260f1ab85b9ad2724c09049b99c31a0dcab6e099838a0f56e6331ba5fdb97cd3a1ce6e5b07eabbdaebcb8eaeb6be30c781d20f567af0daa7ae0d860470d88a4639c5f8f2d9abe10b0c2920b05f5fb969f8e7d7875a8115f8f1e187567e36e5b8209fb61d8a21db84c7a68ce6be700c803e081675f2d9a75d0e7cb66af9429f0a7839dab1c95eb844a4f04786e22938b920a34a4f047a37a0c78316293a7e6aff4a4faec8d323508026293811e381ab45111eac61116e578fd846a3628ac1154c15a1546e530e1a741b93ec8a176845db92ea020f66e4731eaa030dc836a02f807ea806e43020ae3f3628469b8ec15a1506e372ed8baa0bd6dbb354802a1ce82f69af8809b08cc620b6ac21b2fcf2e1cc666f0c6a66db2cc3860c389360f26a571eaacbda7fe9fe178acb217369ff025ac8a11a85da349815a1998551a7bc01e0814fb3a7badb92a1cfb2a7f832e0f943430d08a852f9cc622f9620b131aa55390ce421536063818a042886876e8826063818a07e1d2a23d818c7461d5a0612c9d23a9478b25b8cd09ea566e2f11d862d29bcb4a2d48a6e07f6e2b31e8ff9acccf82acc8f75b89c0660ed8181b88c0b617f8489b87e01e81584ce7f869efb87a9ee16085867a469efb879e5a166a9edb87c59e168858a7926dbbb87adba77a85a6a7b6dbb164adb9b87e02a77f858e81d67d7376a7d5b86cf961fa6e173908545b84c6d627f6e0f0a782e5b82cbaa2ec8f81b81c92aa0966ff0c6a6feb7f6733270908a0274b2b3e4883a4034b272ca8b26300a731aebc1e2aeb8c9e3298b4e30b83d52cbd04696c8b2db80e5b24126dff0c683e1b7ed02641b6df70508515b7cc8a68d76def1fb928d7d3df927e6878a7d36deb0af88f277565ff97fade70e2ab6db78cc6a4258cf5391ce461526ddf200addb2028fbab75680ba0287b5b75ea8a0dc6c170c8a37a046a321af5d09e28157e70c88fa686e44832d9ac150e5c4825f942ab0e582a9aeacc3eaea66ab095a6a9a23cc76af564770e2a88d068c7ee19688a6068a476154449f10a849d988ca5698867a32d9a7a1a50c04aa50686f2dba86d9c6cb629c669033e5a9012b6c3262b667e330fa7e19cacc3e9ca6b2b2d9ab29b74c7a2b73cf2e3e06737304a735211c84620899e5b72c9929ea6dbb1659df1b6dc09611b6d6b14a86da1766d5b2ed8bb21cd6b874118c02ae152f320d92f1626d84606f9899b52c85a6fe6d2b3728fbd987ca2a98764b7023a4b5b29cf4a649680f2eba80db0dc85ab56680ba0287adb0ced6a69a42ab1ca82a9b09c432b0d6283890a28215ea155afcc1be5566a6f03b8a85a44cfb625c90799f2cdea61f65d73d2a6169758bf550cd4324c04bd39f28bd1a12cf4a6226597309831e96567db1a8a3419f1c6daa44677323ca95d9d7ce8a9d7a4999bec3620dc8c2ea13a6f70268ab999ad012394453f917853e01463b337aa66950eca52b0c4c8b0ad8bd1316cb768fb8e8a2b48a56490a756322926d2fbe55a2fb8c5a8f4543397188a14bed2fa571884e58152fb2148862616492702582f5226c09a226491f24789254abcc169dc4e832f8a6f69564e533e392f92e9c0961174b1f2958b6e2c74ba3212885a21795b928cc2caafc415f057827d28bc6dab6d499f10c842a205448324baa6d06ec4caa9841b710c842e22f409f02798a6394809e5908c6e1209a3637981ba6798f920c381b66908c422e78fc2338a77e20e92d69f191ae2948a564039a3a6568b8eaeda6f9120c09e6298fc2a2990a65e58ca22e48e52027964231d811e06e99e63e4830e06d9a423108b9e338883a37aa66a9f192d629491ae2aea84e403809a024995a12082820a38656193907d06ec09e06d9a42394964231b938a68da79ab09a4dd06dce52027964250c943a3388e722d78b922e39a3668e974e3128de62958ad2334899e679830e3e492ae3cf8fda4b592da4b9923a499923248aa7862c88ba22e98a2e29f8e8239e81b606e8a314abd9e63e48de63128c628ecab720b78a264ab9c7329fa39e968499f0278e52590974e334837e39c8b8e68e8ad22e49a363798b5e3358fc2b458c62338a68a3ed999e6298e122138fea490ad069e1995a39d899e9ea907e684900a2389c723254a832958b622a067673358c560b7a7da9c365fb3798ad2b52538b0c8a5d94e0c0d212b500f0c3894a97e4d933648d8e2f74f873a48b1d394c09e0fa974d347c08a0ba4a3328c92812f2cc5220f8f929f14a5b4948bc91f8c30e0f2462b3a48629027c3fe0fc94d60fc809e21696bd0f0e5d63f9409f0fc83fa56383c202782de5d98c420b582ae31b847ab6f975911ecb769d9409f0fe83f25638c6e)) (q (ReplayFast.packedGroup 6 0x3a990e420a56e3228cef5b797a60fb9505322eb6a4838ca29388f9e8e1ab7903accee3cf8c6a420af0233d8ca23228f9e93ba56e93aa4be400890625e98da03a957656595e60dfa74257a8b8e52440eb3789082a56afb659e96cea2f96da0e1a7425b58b862e396d252f80ea2de4c8b4208c6a33d8cc6a568cee3cf96e257c99063118c8a494923abf29082a5699060ad8c4631a8cf6331af02a298b8e63d98fe9889082bc0a95a64182b6a17ab2a03a98fe2e3950933be7b64208c6a3fe8fa23fd8de25b8a60e60d8cee641afc29f3af020dc82ae2d780e62aca50263d6fc3641908257caf022d7afc263d8b92bf24cef33bab723618a9e3826feb18eae39b84cf2eb846fe725aaa894bcc3064bc69bfa6f873e1ef80221196fe3051a3351e6cf4a2098799a55c11e976ae8e0d88316a556d4f4908fcab536fdf83a84e682f6e7b7d39d51a00cf9eb9ea80241c6f133e7af11bf6cca2b786fd7bed96ddbf4c09a2906fcf1009505bf2c4025426cb3638893a63951bf46f911eb2c55e7579830e5656fc7100955dbf0c0f20ada501befc3ee5574b7b3328b79524c3ee52451074418355be7ef9e57b6fbb4249909bedc3ea5e96fb33a5af3dbebd5eebead8ea10196ddbe9d0824836fa30fc97a5be7c3ea5b74a6f29b8209be6c2760666f97192aa5dbe4c33e03e6f8f21c873dbe2cc622f76f8701e826e065647b01ca479be0c7c21cf64a7051a4a5bdcc17ebdc6f7f3518f81bdec17a05f94d1bddcd4639b6f7305e9485b79ede60f563839e0a381bdbe3a22fa4c933249049bdad0920276f3fbcfaba9bd9e76232fa74dbd8c1deaef6f5f3ed88119c2ce969c26f5b4049041bd5d17e4936f5346d8bf9bd3dbfa6fd87ca6e66f4b3b58ef67336f4731ba4e5263c98e9346f430ad8bcdbcfd25248ea785bced0963e7a745bcdd082a566f3307781c6a3fa3c209f6e4b96989964098c32b9283ddbcbc3923306f2b3e7a749bc9c02e0646f2331a90a233f6f1f3e790969d266df428a6dd900e4029566f1b31ea5fd74ec3629af8ab274e6ee33fdae2a378aee1a2bc31aa2b6c2b2509302971ac29bc5ceb241d6f1325e8c7a3ab6f0f1659d993fccd863fc6b333488dba3e08ff19aecc729ae57832cf8ec124fd78224f89425e757835e089566256a57367aa5622fa9161e88f2e8fdab312cec31a2ce6f0b367aa552a6cc362a6837193acf9e93a6a4710c842a200400b0e4902626588c9001c00a001a48308eaa45184c23a920420f8fe915a0838d0e1845db376ca31e29ea2fdbc1d08a3e39045a1ac92a3a5908a3e3a869bc0cc6a33f6eff26981fa41f8cb632f8b5a30b83e5bbecf4a97c6ef73e98c7a99d8ffa360adcdbbced5a8ce8f363306eef1a7ae2dbbac6a23a4862dbb9c3160b2a539bb8e6be4ab82ae039a501bb7cf4a214a5f1bb0c716256a492bb088bd9a7cdea9a76edb00d80420816ed75eb97d1234c43210b88d1bb4cde667b6ca72ec8739a9ac0c6aa3689f0c683d53e1c1b23e157d71e389f55ebd8263d29821247c91ea2797d624397ada27c90a24697b1a1fc2260879ced8e4c31e8e4491f244891da11c5a235ba89d965c57e7fe651b348aa69884d562a11955d76fe2126914a732a580ca29c468b10a842e1a25d0f743823a76f633fb29996d8a8c3169654987261a51981dc1a69bf513f3828e063e9913d808e0228cfa2a23b2a2a5808e2aa8ad8ef28b06003800a892a1fa129800e02281d85668006cf3078a9f9b15e24282084ba84167070c68372adb82629c16b5f008873d8aeeb5e3f58fce8ae6b5f8b48fd28af5f4f13a84d27f952c37d392c2b3c60331e2a0311d7c75e8186037ad787521dfa035ad7e04a1d9a1fd9cac052917ac552decb7a28aa7298e1dd3a360ab5d3cecc7a3e7831a425920e3268ca23298c369dea3f20f547273568e068e18f5e1c98f39bb3c31aadd503b9268c0240e6ecb3e98809bb1c3222026ec31ecaebf8ef89fdbaec95a1c588be924863227f6eb794aa6e6bacc07e0bd6eaf207900d8d1ca568d16a030cc896a9baaa0227f6eab36e8eba3498e05a80c3e2a8086463058811b91ee460f86ea731e83223e9a82e428920e8109d3a3268a92426cd82a188e093abd09a41ea64641c90023ab8d8295a6ea392fae9f328920d4dec6fe4dea4f1b0ac382239ac29ba6e66232fa761b92cb4241f68771aaa8752cecc6eb92adfd035cc6e0cc8fb6268a7629b2adfe9338cb233c8c362ce80d5945cfa69456e9703784a9ba4cd3a3e06cd73c4acd64ad6d63b58a4f1ba3c31e043a379ba2e4da93c6e878b2a08215ca17199ac94299a6e83152895e1536e7f0318ab2384812eaa3a53a0c8aaa9b9ecf9e41e6b0f197a9b3371a405886cbae2ec8caa32bab0d485cd724854a4b3618a4981fca9e28f52934569291810cc6e33f52172f1a47a4858f553d4cbc691e92163d45f8b34d8e097e0ce1e1485f4b40184ae0368c351e4c02e00781251d6c75a1e49f821e287567e2475b7d2875a81f876a) (ReplayFast.packedGroup 6 0x58053d70b7a5e94eac2de93e50ab25d897e65f93d64208cde4ea896e25dabaea56a8a664e996a65b99620c18f962e78c463328a5628a90aa8ddaf425c153d7258897665393aa25d93d6aeba506428996e5c1a8a665aab2a65853d740493aa25b89764f5897665d53d72418c52ae093064a2993a4f3e3b261353ab4ea897658053c7993a6354ead3aa637831a25b897e31bacea63653ab637831a976896225b897625f93ea4f193ce4f593de421a4f24c1928a9df93a9637c31a31eaa1a0dc58db0c6a7ce31ba7060c68c6e0dc81129f3896225d98de97f8256a7f8e6a636845e3ec441b1068db642e58f363c9f920d49d1d63cc34a0d19d7d639cc6e0dc58e3b99af21637ee669c1a66d5e9d30a491a7855e8cde6b0656e32958b6e3a2a932a8456df0ac8ccebb7567b295a7e157bcfea490550b12ea1a5541c99a2ce4fc724aa875296ca5a638950a5e9a4f66398fc657b80ea33b96de101840263a9506a7ea56eb3caf62069990e63e98da40495f329589422dba709542cfc6be74a5b3f195eebf58fc657b8306296990a3e4950a54184025b7550baeb98fa3368a5a6428cee3128fc657b80ea316990e95bafa94f0c2de2fa53bfbad872abb24fc73f195064ef96e263a53bf5b78cee59e98de29da7666408a2a5b39506296990a37981760668e127ab4fc7296990a33b8c4a29d8c6e4f093be03a96de54298ea59e98de9d996ce97f99023798b765e98b9e28a988a57c8cfe8978b8e3f1abca63e55f357c8cee5b7950a63a8a7659e98de9d9990228a8b76296990a37996ce3398e128b955f35b7950a63a8a5a6428c6e33b80ea4838cf242795f159ed6de59e95060fb97a60c6ab9263988e231b97a2296990a33b8de6541874229d80ea0668176a129e9e7a39902339a7c2b08a6b22f757a3296990a33b80ea39ca84a640567b296990a31b8cee03aa84a6408e72b8c95f32e3990e9e898f9542c0ea0fc97a62968c6e33babae64298fa542a7a2643550b0fc97a6aeb98fa296990a33b80ea32298da540c9a64b1c1deb7f4c8b2958b621aa8e92b4292c69264a5b29695065b7950aa2f4a5b5b78cee31a8b7629d8fc24f093be03a8cd254098ea42895f29418cfe30f8a2a2e398fa63f8c8ab99aee264397a63cf8b26296550333b8a7603a83f210197a657babae3ce98fa6438e8a8fb9502491a9f64c298e2410901293d98e5542d5063f093c24ef80ea100840a33b95ee63a8a760c68f3a428af229b795f29418b3a6438ca65b389760f598da5e08a2a3a3a2fd540d50224598e5540c906bce990e54090a263a892e24897a693d98e1540c906bce990e31a950a540a8a6a568cfe63696de2e3895663fa4d25e9550b54180ea33ba95a29d990206696de28a81767ada7ba28f8d863fd5503241af3a643a6d65e9892e63a86de4288a0d33bd8f263d8cee59e98ea5b8967a63a95020fc96dd540d67a5e9a602934aece93d898e24181a6636a69a63a86aa03a950a5408f963a3ae064c2917618b847660d567bae497a69be967a5414cef63c98f633b97a1794c1760ee4cef5b78ceeadea6fa0669e5263967d73cf8be5794de5239c8b5e335a76a2ee838203a8cd264398fa57c8cde4048ad23a2a7d6a845e530e083ee03a9e52334990e4ef93c263e99025e98cde4048ad22e7ac1649e98e24c3a4f1794cb869daa04232981762df97a6a28a6ea63689fa1ab9e519beebb29be6b7badeabb25416b7b541a6fb31b8b92047a6f933bd09e95ba8a633b68bf0fb97a55e8d8f263d96de5e898ea10295055e8d796329811ea2998eaa2f96de0fcab7a425a69a5e86b7b429a6e65e9831a0f683d607789ada2fc0ea027a69a5e967d7af3a71bb489301322d0a2322656307ea6d163dd5ee63dafa989ac08a95882e963dd8f25b798f695b990e57bafcea2997962e4abae4288ca663e990a94ca8ca2d98e8a6388ec220fa26963dd6debed95ed57cd90a941990103ad5f2643908663d80ea64259073e5894e9c640eb03a990642398e9641d08231a8cf6329a532bc88b5e5b780ea4ef93c26388f96641ae660c6ab922ce95060f58372639acb225d817606980e640498da1ab8e8e8e1c252412a51e43b5907bc896de57b990663e8b8ebf3590757b9082a5696de2c498fe2e4afcd63dd90a5e9908259e98f663a96de33495069b79906335af02a298b8e420af022d780ea64098f263e8a2a30faee28fb8f3eb5459075b790829b78cd6bc0a8a62e398ff57b990263cab2a63e58f742380e957cd03603a95f2bee98e95b8c40a5b756d7268ac5d57cd5f2541a56e5e9967b0fb96dd57cd03603a9082a29a95a63c990228a967a57b8e12420a8a6a5696ce57c903603a983289656cfbf4a7220d8567b95bafd557cd03603a990a95b97a642095f2638a4be328920ebe755f320e983557ac30e9d055e72e3a04103ac0ea5b75597906a7d5524c47620aa0bd3d1cc3e28a8b622958f4503ac0ea524990e54198ea420afa2a298f3abeb549303a840a63a40eb)))) (q (q (q (ReplayFast.packedGroup 6 0x27693422708fc24298a1a00a8d520138d2ea5682ea4d38f728a1534f4df934d276d3a630e8c320e48d4a34f8d2e265a7aa0f78ebe397a5ea195a0a627689d627ba1c9276e1aa276a24d4d0d08a5204c3b4e9a5a630e485f21788324d04c3b4e98c3a960943d30ed3163f093a6b3a8c563198c3a4cf945eaf4a34e2418cda4d5946650393e6a2694525208b9e0c18e96295926e4c1af054cfd3a64c58fc20c68fe24dd8c6e4cf53774e9a6023f8cfe2509537349093065b8535b2f787aa2f8534b3ec98354d1c392a32a58230689622868d4a01193464d693724d28be14dcc7a6a9ea8414d6ca1a35280462f7934ba45aa7a1525347286802a01382e6b3b8be94cfe4f6b3a53233a5892a4114b032c0a55d4c7e74a2c0cc3296943a39e1923e48c8cd22b48cda28aaf3e49583a22c053174c5a4663be9eb650f531b3a2908e41153174c893464c58fe24c6840a4dc531b4c593ba102933d4c5cfe24c793ba4c584064c653234d1933a4c8a56e3f8934a4e5942a100ab924d6534b3f8945e3a2942634b8d4a397802a011819234fa56e3ad803a512ab92081aac6048a0a67b4823a76b53234dd93223f894164ee84024d2534751c93463f8941a5079442bc79415507e56e520541b3f8945e3528d3e40d8eb6506a6d6509541b2d98e8a4f9942631a98fe5068b92bc8943d506d40e286894e514a9024029d1e50f8cd6258946628aa2d94d1d4723f8945e4d18c6a63f94269b5940e51a8c6a63f89223e59036270a6fe069a65e7e3534751c8fe251794828bda0324d190967aba8a64dc941eaca941980cd4729b5a0319c2d2bea01668f37ba65197ac9924098a222ebad6e3304a031b78a0180ccf9ea51a55d512c392a3653bb011803abb3898e0814fe33f893ba51c53db404a7394eed44a3f893ba4f6938e42193569c294814f6d08231b920e80c93d94eed38e97a93ba51958fb0eba2cd4eee7d6517a5ea3f8a68e4d58c52286ab723cf948263e8e8aa4388624ee67d7512a5ea3f8a68e4d5a70b95baac19a3d90e51965eb97a8cce4e365eb5128b9e5178cda4e3838297a948263ea73a4c08ad249c65eb95b93d996bc97e9ba6033329a5ae94ca031512cfe2512a7e650f933a102938d8bfc40a5575457423a2fd512cfe250f945e512945651ad38e10193552f2c3062f2545751a94725148de62db8a1e2eb8c6e81e802a013804600e938e50388de20c83f2b06abda4f989a6102adfe0779339512d43e3f8945e515944a51e908e8bee92e8bf545750f90923528d3e3ad8fe2b39945e28690a697a9456379a2faa56ab2d97ad0923a2a31e897cde651460330c6ace951ad09251c533f897933d511c1dea2754132f6a886adc540719e8205111eb3e111539b818939a80ca0354e6e0621dda0353f8d41250f8fe231a90a2810920e329939a4f6c02a013804600e8efaaf6539b011803a9ba831a9db89760f582660814fe331a9412517802a013804600ea5ea50f90a27ab93569a3939a3f8af2295b98fe2d798fa51aa6de5018ca6100955ea29a8ca511a9024f6668f97a802a013804600eabda517941250f938e31aa56e63e98fe2b48cda0e092564c094825038e8a24e8f9641265eb5048efa4d283ea4dd5413504a4667adc3f24e354137ad941297a58fb4049481504c91624294123e7a2f663e934197adeb64d5a5ea517667f20aa67d97ae2f6997a20697a940d997d08e52065eb0c6a5ea4e3840a4cea5daa7d945197ae2f65206467013802a00e8046af662ff2459fb98bdc31a8bd625f10393197eed0123a290417adc4064e354135048332642537f101937d7abca1a00a804e2f6ab723da82e5642cfa664258fb31a98f979ecf6a4f05d1f0e4a80d68fc8621ada19d643ccd6ad853c331893c1642cc6ab0059032509fb963fcfa663ec332b0058df68f8e926574197a3f8195636de7a3f59ec94f7e37a31da68d4f3cd9eb745237387aa1d42ac0961194fdb25b897625f8906636923665f993a421a6b64c1928a3f6996e31093cd3f6c90648d89763f6897e65f908625b993a42a951e3f08e72a568b8627e8ec265a93de3a2839e580883e08ba1ad4f7ce72319831a9db93d62a58aa2b27a4653f6cfda25d996148dc97648d9976941996d48dc97e25d98da3f6997e25b89062e7993a3e599764048cde428a6debc0970633199622e1838265a8e8a2b4ae693f6c97625f997e4f798da4048fda42a896e25d8906421993a3e5951e65d8b8231a970628a840205d98fa5809252497831a94ea51e48d83720ab904a2c180e63b2a5014f7c96e25d993a63790aa25d833e4f7951d637d8da93c93028dd8fda25d98de58058fb580831a65da53a63dc2aeaea58df0c6abaa0aba7cd3f6cfda25d996d3f6c97625f997ea5690829418cd6636896e25d8906404993a65d8f9693c8c4a3799306394928a209883e3f699269f59601636c96225d994d441cc3e441aba94fac146a42a8ed2c8c2f6006a9ed2a0ca5628a8ad22a0a65e2c853df5c18402) (ReplayFast.packedGroup 6 0x5eed0825eacc9a3038cf52c5cb166f58c0e32689fa33d4b1739d89c632c8cae309890623283da2c589425ea8e8a5ee57ab27180866e58caa3078b5a9279be213b97752c5ce8e5ec49c70219b9632c8cae32a8c1e3088c26192abfa19186422d69b0e6f583e623289c60f197ee9ee97f9271c0866e586421919bd66c383c60219b962ec8cb232b86422328bb66f49bd621d9bca1cf849630986460f98c1e32a864a2d6981e27186de1b58c260219b961918cb219083e66c3864a6fa8c2232babfa6f48b166f7a7ba5e797aa13b84ea1669be26a79ad62aca6259eec0866e5864a3a29be9271dbd20219b961909bd62718cb232b8c2619183e66c38c1e32a864a2d69bea308abfa0f198023a2980d9e8dbd62718c223099bca20288761f199c59acdbee3088c0e6f88ffe920cfd263364176b59b3aafb83aaa8d58af017858a137843e44d90ca0219b963b897266fa867a6c3572702a822a03f531729e98ad47ccef66f9513b6f6877a6b54df72be9bd9226c08ab8d477b2be9be5021c086162c76e6f4408712e8baa1629136432808635e8d6e35d8d626f69be66fb9be2ac88aa66b59a9e01a80ae08e80fe03d8a760d3889a6ce4087162913247a8bb22ed80861f087ca6f2873e21c9bd227888fa1558e6a9b040876f480866b5858a44c91ce12e8baa2ed89e229288666ce833e3474087162913247384ba0219bd21de9bca37d87c22ea89e229288666ce833e01f9e4d37dc4ba16291326f4859a1de9bca47a8bb22ed873e21c89e29094aa3389a415292c9e24c5477b0ec87ca11c8c2230986fa20396a10b1ca2a5c941030d283aa2f182c5021c58a0219bda01d913643284ba2929a9d021d13a47c913643284ba2ea8bb60409ad601a80862a89a9e02b823a1de80f69e89b392a8cbb22ea8aa66f88db22a89bde9208a7637d8ef23f08fd26f9ac4e6fb64832ea8a412a8cbaa2a88a41292c0ae9204087021809a6a79b3a02b823a1de410344e91f244d90ca12e8baa024a6b26f7a7ba6f88aa62929a9e29d805e02b835204066b30248baa9ac9be23668a4236c9bee29d8fd237d67bb2eaab223bc9be5162c4ba2ea8c9a303a7bab9b844201d806a1559bda6b5ab226f9858a6f1af9a33c67bb12e8baa35e8d6e6f69be6ac89ad6768859a6f467a30cf82e99d2dbe22a99bd99cec07a2eb8bb6051adc59b0c59e15a9be5997db4e0d39ab1988db4a0d39aad987db3e0d39aa11dec4be017877a0d3aacab9b61c31579e9184ae1c284a9e2215e9e4984ac5a615fa129870de5a84d8576870455b15685861658562804455b9879dfe1569e3d987c5661629de597ac5861659b8d957e3d2bc28bdd93ac3ee60860632be9ca15dfc85a20c977d7d6cd223498eb97d4caf672a41ff00e804607f52c34239a85301d2c27d68c067d4877e7ec603768d8a2a690475f1d7a036818647b0c8880d908e42266e646700c803e07f6423424999d4e6cc2a203475f1d79399906d9b628a99a98facd823df5f5b4b08c061db87767d648b33888616a98a3ea14748af22c88ad793c2a20ba5dd37749e4d3aac3923aa41af06b81aaafc4ff328fa7ba3fc636328a9eb144bd12e113540721a88fa1f0af8d2cfc1460978b3e0349405485c07248562f701aa8452f4cb762f4546b4219469517ca56517539719f93954f6d0864f64f473328f458b6c322bd762b7270af698a1cc46bd0625f1d9aa71880d08eb8153bb15993b9872d09693a619735ca47980cc66ab7c5fdfad5885d7f1eb5a2175eb7170aae975bc5caa655d57059ad55391c1663915d1f197a40634daa2549dcb6249d4c5b3378c592fcd0862fc58ff332a621542d0869e84bd3310a61d2bfcc422f4498b2628afd11ecc4211e5473421abcd51acb66b03545f30fa86d0e7d0860e7545331aaa19510cccaa0a52fb424ac352e8cba24be527f335927d50ac4b2036a419507cdc6bf9aaa9126c49a204541b0c6a9f2071418f01e814e0635417031af954fbc9ae3f689bd19ec67aa8a515f38885f645785194eec5f2050aaa14e5d05e5e0537f81584da7f8537759a84025da47d788087d68934f5335c8f514dad36a4dda36213e84f675553774da9d4e82f84fe83a536b4da937613284ce76153774da9d6e136a1a54dac4c613584d275d53574da9356b8784c6135a0254dad36abf784de13ba0cd4dadfe27f784fa7fa535712d84c254241f310ba8e24d5aafe150803a07ca8f54d9ccc230983d94d7cd26bdf535710b801e011815aa3d4763865a02a1d89f7d4d3d4fe57684025af534731d934304683654cfc66ea8f53170d288653f8c3aa9084efb34aa6c1354ceb2bbf4d3f31ea76d30ec2f6014831e8d549dbbe9809d217c85e4e389da0fc943d276cefa217cfe24e9a4f64cf885e4d5933a100938d217c85e51793164e9933e30e8c323f0a7e69b5a94695793ee50fa6d63f0802a01393460ba803a34f84b23f0ace6276a25e4d7936a4d9847684749db3f0ace68979fc60eba2b5217d3164cf885e)) (q (ReplayFast.packedGroup 6 0x3719bda08d8bc66fa8e066fb8fee3b99bf10bcc05e6f19bd26b582460019b721098cb232b8caa2eb8bb61e788ce6f389de9e8844209083b253396aa97484fa131816a6f89b9619ca9b1091c0066dc8baa2ed8c2630382461628baa2ed80820bd42476f48bb62ec8cae32c82462338736232895a0bc9ad60179bc66f389de6ce87720ed970d0bcc05e6f180066dca8566f987020019b72023805e6f19bce2778baa2ed9a9e11082f26ce834e1dc9605110cc263038371091cbb22ed873a6f29bd209186126b59bce1de9a9e0019b72023805e6f184f6b8f84411dec05e6f180066dca8566f98703b908ef66f8461301780066dc816e1849a9e020ae4d184cbb22ed873a6f29bd209180e66f480066dc8c263039bce1849b3a0db83b60d39579184cbaa2ed8c26303858b02583720bc44436f880e60019b723078c0e8fd9bda2b08a7a61742471d19bcd017c0066dc84420179a9e0019b7232c8cae3098c0e091a8863679b3a119ac66a63801a6f49ad61e883b66f288ce6f3836e0d3957655c957e134850223688766e59be25609bd6ac7896aaac42470179bee1128245160c79e6f2444b0019b720259bee6a78c1e3088c0e8e884666f69bce3629be23ff8ac23f485024c542476f3805e6ce8c26303836e0179a9e0d380066dc8cae32a8baa3078c228e89bda2f195d213485026e59be2ac7a49e192abfa6fa8b5a5998e8a594405f01780be0019b720208262048abee0019b72020805e02f826204984269ce9ad66f3af0a6fb844a15585c66f49be61dd89e20ecae363598902535879e47982466f292ca6f78f1e2ac87023d3444b0019b7201784269ce9ad6ab3a3a2365877a6f6405f6f380066dc8cb232b8c22303805ebc29bee112aaceae5aad2348879e6f88ffe6f49bca2338fd26339a2e29684d623688766e59a466f580c6aa2896a12b444b0019b72110cbaa17085c68f29139017dbce0019b72020842632c8caa2eb8baa2ed8c223099b3a01785c21719ad605a9bd26f983b601480c66e58442b1487a22039bca1f296a21359be22a98df5110cbaa6fb96be5d984d62f1a749017db3a6f380066dc80822ea8c22303aaceab4a3a23679be26f69bee3ff8bc63f498c21359b96afb805d105cdb2b8841bb0eb9bd102ac27a09c85d5021c60206e406336e8235001c0066f3405f2eb8bb610a80c60148cb232aa6ce048826205a400710d80866e5842a6f480066f189de16084de0178dc6018912a46180aa1b485e6a6c9b0e1839bea08d85d260d42372ec8bae35fa7e902adbc610a80766c3824e0909a9e9ce9ad501dc216088822a08d9ad66a79bde01e80c6aaf40630019bc61379bd2160858a10f84420188d6e6f9405f0019bc66f891f20019bc6137858a6f485826f88d62110912a46189de0219b9610a805e6a780769ce9b0e08b86d23b88f0217986066fa9bf26f58dd22a840770019bc610d9ad6173aad9018cbaa01d806a6f6ab226b5405f6f880066f184de6f4858210d8baa60d98ae1738a7aac89bd9001c58a0219b9610a8bb22eb84166fa8dd25059a9e01784ea24f89c20018e263568d5e35f8d8e1129be26fb91323f491ce0d4886d001c93e27080866e584166fa94166a784ea01789c66f4858a9b0843e44c91ce0018866ab740070219b961059bea5059a9e01784ea24f9bd29b0858a10f913643790ca00191324b391ea47389c22ec8bb66f880626f680aa6fb8fd289794066f240076f49ad6001861102acbaa36640630219b961059bea5059a9e13a9bd29b09be629e8afa2bb9ad66f78b3e6c380aa089806124fdbd227880866e584166fa94166a784ea62948671f088651c0cfd26f8441727180866e58702105a49e6f8a6263b79bdd105c7021058e762719bd20219b9632a8c1e6c38b5a2c59be2371aa8a6a784ea24f4b173078caa39d8b5a6c3870210589c66f484ee24fc9e262647031c0841639d89c616280866e58cb232b8c2227e9bd641f88ca0f19b0e9279be213b83be3088c26aa4893e1f0880a614894660e47035ee9bf1105ce760219b9632a8c1e1058b5a9279be236b80866e58c1e32a8e761058b5a9279be213b8b4a2c589c609a8cb232b8c22aa486f227ea53241f979d105cb162718eda6a784ea39e8eda6a784ea2c58e7e39d89c60219b9632b8c2241f89fa1059be2ab7a74e5dd8e925e344173b69a9e13a805e2c589c66f4858a1058d62b9c912627887013b6cb1639f8e762719bd20219b9632b8c22aa2aa863719be213b8e7a41fa74e27e89e25e14e7f39d89c60219b9632b8c223039bf241b8e7eaa28dc66f8900213b8fd66344e7f39d8cae308906e2719a9e13a8e7b62f8e926144daf3b69bf11c0cdae39d8cae2ec8bb630898de41f8e7e65593d25ed8e7a4a189a2002992e1cf87026504e7f39d8c2232b907e2ec8bb639f8e9250b98024a189a200299de1cf9a0a1c0c7026f248670d488652c5cb1639d89c632a8c1e5fb8b5a2d2a62709a86f15fbcb163a38e8a2719bd22789955) (ReplayFast.packedGroup 6 0x6eb4d5f13187ca1214b3f04f856201d916a4378b3d346cef67134d131339b89271cd1201d444b1129b46158813e01989c60a48066158813e1d087123458522344c93e45a444b158813e1d0844a2a890ce2cfdb4a0198fe12c5cdd23564aa3456918e14885169488d1617a870a1c487c20a49b024a39b35112c44a71f49c7467893f4378fe121bc06a137843d21acee271d45833b89b59112db4a04f856201d9162465841e1d080660a4919a1c487c21f28d1a00580a63b89c76aac9ba502bc9de3098c0e0db80ae6b19a9617d92f502bc56208f84f6570915e0d39b61003c05e00380ae05b80061588696176983613d82f32be9c4d06ec56229640af2be9ac1003c4260188006158805e35c806e285813e1d08d8a1078baa2ed80ae06e9aaa6d19c3a714823e025879e3888076705916221f8f1e46590c64a6871236a800e3828a76be482e906ec05e0018562109806202b813e06e823608f82f21e79b4a6d889de09142f30178426018800602b856206e823608f8d7201b8a1604f874232c8cae23382f22779c7e706807622c8f1e4589ba646590c637192fe9538a7603f42f336284262ec8bae3088c260919c7e70c887e3c782f23868d5a371880e6ef87ca61b42f3091841e148a812a8b916217985ea6cb929a6ef8daa901424717d94e908dc006158813e1d08cb232b9ac66a59aae17d8e2201d879e277a81245888ce6a98222465887e3c79a92a96a43e6109ab219c9a9906ec426018856235c813e1d08d8a13d84c66b19a966a680761e78dc64589aa638192ca3c78fc23d340af3cf8bc63038c260ab836e158813e1d08baa1ed80ae0ed92e25ad958606e9aaa714823e01da3d6b8941bb2ea84f699784c620d9a9a1fb972902bcc0e309836e2ea9c3a6aba62213d95d1017cd72001813e1d08426020aad2155805e171806206e8bc602b8af20409c7e71b8076b2d91623f092ca3d541032f1806e001813e2ea83b608d921a8658a76091ae2643590ce440915a01d810271442475ad82161a78126aab96fd08dc13e4388fe102bcaf202b9c0506ec4260178062ab485c61558d72285800604f841e2bc81ba7039bfe6cf9c06388879e2ac9bf6953887e3c78daa4a9852106eead2155800604f841e06e8e2201d916208d9b4a71b879e2ac9c1a9538f1e36a929908dc00604faad2155807645991ea45891ca02087421098bb22ed82361e79b466d589de2acacb69538fc23719b36131940508dc00604f816e32c8caa2eb8bb63088c2608d8dc6031aa8aaaa8052202867205a423701d916242b916e38885f610782363448f1e7059b9e70989de1318ab2a04848a08580a604942374a6841a36a9bb22aca54d06ec4260189cc202bcab2b20a54d01dc5f6a94405fab4808205b85da01d8afa0018cb232b8baa3088c2671e9b5e713879e233805e70b880e6ee887e1f299ce28a8af26728ab272f407730382ae2be8af272f827a2aca7ae04b405f36284263088c26371aa8aaaaa21a19d8809001c0066dc8baa2ed8c2630380ae02381ba11280ae0bc80066dc824606e9bce6f4805e6f189de32b87aa01d879e1608cb223382365079be213ea6b1112c3720ba42f30019b7209181ba6f387aa02b9bd20179bc675b844a6f985920bc48671f299d501dc05e6f180066dc84262eb8bb662984fa13184f66f89b966a780c69ceabfe6c38076554477b2eaa3c906ec1ba6ce9bceafb834a56341bb06e9b39160dbca6f3805e6f18c223099b9620384c6a8e42376f29bce3088c266f5880a1f1887667540af02b82360179bc66f385821de84c66e5941e27f477b02b8baa1608aa66f69bce08d9ad60919bd20019b7232c8cae3088c262199b3a0ed96b62f19bee1e89bca23396a621d877a6f548670019b720179bd26b580ae6f3858208d82463088c261e79bca27f83b21ded41e6e5880ea9d45836f380066dc82460179bc66f884fa16087aa9ac45830179bc66f39be213ea4150bcc05e6f180066dcaad260d84fa6f840af6b59a9e015805e6f1823e08d89c26f4858e09180066dc82f21769bce13d85821ea879e6fb9bca9ac805e6f184f60019b721158742109877a3f080626fa80ae6e58dc60019b7210980626fa805e6f184f61de8fc23c78bb22eb8baa3568e1a382a3ca29d9bda2858d7221990c247180fe21a80a61f0aab1219c42246392fe4a180fe432918a3a186d1160da9e0179bc66f384f66f49ad63098c0e6ce836e0ed80f70d3957102bc05e6f180ae8fe808502bc0ae0179bc613d87420019b7243091c603d886a0d387ca1609b391dec05e6f1ab9a8f89bea6e58086180a4391c0c08618084ca90e46130d195710bcc05e6f1983613d9bcd08dc05e6f19bd26b5858e09180066dc823611498ea2779bcd08dcbaa2ed82360ba82f1162c4c61f298710bcc2360179bc66f49ad66ce83b66f389deaad42376f49ad60bc9b3a0ed805e6f1858e09180066dc84262ea8c263039bce0db89de63a974a17684565aa84fa1319be26e58aa6))) (q (q (ReplayFast.packedGroup 6 0x1a5816e1d08bb22eb810217384561768e260189c3a3569c4a4b883b63748f0270f9ba271693961339b1a91a820e433410315880860409b462ea9c3a6de83b61e896da8f2851d040c00e021805e08d9b4615880ea01a813e1d09c3a71692e20ed9c3e4e59b1a088a46a8bd90d64369c4e8cc91eab67810108dc06a10d808610c805e158813e142869605b874217580626d18236712424b7189ba6b7b9b1d091c06a0199b31060c4fa6de400f0218432017800e6d581820188f066d641836d58af66d7400f060800e0ed9c6e3bf9c79003c1820039c6e2bd9c79003c50a06080861d08baa091824a1e8a3ca1129cba731800e728444b2bc9f51092c066158813e2ea844a0928af22bdae266e39caa73290d62a9a3326b084e210f444b2ea9cba72f9b868bd8afa08f9ca22a99ab9091c16e142869606085da0919c4e2bd9c45091c56213e9835060c08610c805e158813e1d08c2230380620609c6e72e83b609187a27118ffe73184fa3f496b9091c0666e1823724fad9d060c08610c805e01881820ed8235060c432018818208dcf0671d418304f8066092856206090da47a8f06040c432018874271280af2778901021c05e1128562142869605b9b4270683b60219c2602b8236173842604042374d881030188f0670a40af7098af670b408711287426d0805e70692e270783b6019856204f850a1a5816e090ae2643590ce456808670b85da4ee80ea6c5939670d408714286960219c2a01884261738e65021d0ae8cc8742021ad9e6dd40873898bb22eb84263658d5a3749b9e17a84ce105969a19f9b15017c44a158813e0179c321459b41017c44e017856204f850a1a587422ea87a217c845202b82366d19c526e89c5601d916242b80866aa81028f29c4108dc05e11380ae1d08bb22ed89de08d9b626ef92e20ed85ea1319c9a4bd969a16096a908dc05e11387a21428baa3b882366f09bb60038d6108dc562017844e02b89de17d813e01d8ee245890ae17c84521e8850a1d08bb22ed8db613180861218246a9087c2085824a029873e21c92f66d99b5a08daabe6d540af1e8856204f850a2ea9ba671f9c8270e84c602b88b271d9aae0038aa671a45f3017856217c9ba670e84c660d45f3158844e1e8805e04f874217c9b626d19b3617d8e2227784c6090a81117cc5622ec8bb64b883b617c9c526ef9c9a27785ea4bd98ea16096c517ccbaa15883b65b6850a1a58bb22ed85f65b186868f2851e27792f663a858321c896a1cf451f7158bc6710444f158813e1139b326e4851701989c5113c05e1d0844a113856204f9c326e79b7601d84b6ab8444f158806a113912621b867610f444f158813e2ec8bb68fe915a01d9c526ef84de17aaa1e1458d0e21caf82121405f0179b4a112805e7068742113851e158813e71f9c3a6df8076922886d147c7a2720444f017850a2ea80ae1139c76003a3ca71a444f112805e02b8066158813e1d089c610a856204f8bb22eb9c526e49cce21b8dc6449915a1138e1a3878d5a35f9cd5113c522147887217b85f102bcee271f405f279844a02b8dc601785826d8405f1d092e2113887217c805e3b89c2917ccbb22ed87ed113c50a1d08cb232b888e4bd88ce1c585e617d85f2aa49b2d02bccb2112850a1d08cae02b844e21c88ce1c592f617985f617c84b20349b2d1fbdc3280e9c99113c3b61d092e2019856204f805e70c9c1e01d916a437ae2691a823e6c59aa619caa89017c7424b8856204f850a2ec8baa2ed873e1fb9c3e7268076458916a8cc90de21bae263b89b8208f9c921e89ab28f29c9e0179c8902bc44a158813e2ec8bb66d09b6217d80764569182113873e02b87ee21e9b4d113c44a6d087161428cb232b88ca15884a612b9b4619c80c66c09a9613da44502bc13e1589b6201d91628cc844a6d0850a1d08baa6d1886e3b89b326d687a26d980ae0038aa66d4444b158813e142874232c8cae1be844a21f88ce2239b46277844e6d8a40a01d444f112887e158813e1d08aa2477844d223c56204f87420ed96a6223869e1a6ae26aa588f5223c56204f85164bd916a1b0aa651c3d1ea113c9e6909444b6d28b3e01a856204f841e1d0829236b844a01d916245aa332465843e11384e612d8d06342870e42d87c20299ba2aac9c49112cdae2cf844a01a856204f874237d867712d9ba1112cdae112888e70f8dae2cf806a158813e1d09c5219d8df724f9da119dc67637484e2aa29aa936bcb3e01a856204f874221b893f24f9135357cbb22eba7ed2cfdb7e70e844a22386fa158850a1a5816e2ec8bae3098c0e1098b3e3578dae1ed9c6271f8d9e19d8dd2356aa8a389836e98885da5784daf17c9c7e19e9b1d35bdc763bd9c79357dc3a158813e1d08d5e17a9b360198fe20d283aa4358d6744082c1357dc3a1be8c22309880e2cf9ba635787ca158850a1a5816e6d285da0ea96c9357c7ca10987422ec8bae3659c7e3898d5a36a8d5e45091928f9aa1e345870e0a49b49358e3ca) (ReplayFast.packedGroup 6 0x4081826ee80863b59bbd060c18208dc00ea778005060c1026db84de6e84103021800e0018baa040818237180ae08d84de1389aaa2a99c4e0dbced62be9cad08dcdc602b81bb6e48ed66e340af10b8bb22eb80ad060c10206e81826e241bb13784e67124103003800610b81ba0db810208daa8a105852e8e89c7a0bccafa71a42370409aae04084f670e4103003800606e836e040808610b82f208d8d9eb9d84166b0877a2be9ab508dc3b6163842e2ec8bae0ea8d5ab9d84166b19aca08d853290197061839a91105cbae2ed8082a9243ab1158a590bcc36e13d877a0bc9c410dbc42e2ec8bae38c8d9635641bb37181ba13d84fe71241bb37181ba6af84fa6aa42372eaa3a25b68bc66ad41bb3718d220038006020846616e81ba73284fa71341bb3718137021af49040c1023719b5a13e9b45040c00e001810204d9a9613d9b4504dc42e2eb8bb6020aa8a031805214bae768e88d96083410310b8bb22eb8baa6cc84e61389b5a6a58dc62a9820e02bce3298f408702b80866d140af0219c3a04083b602b800e001842e1a5aa2205b933e17880620218246155887206e81360db874223f8236479436f12d8d1104dc74204d9b6e10f870e44c41bb3748d5e1ef413719e83a9040c1020ed81360db80ae00380061a5816e10585e206e441710b80621ef8d5e37483ab6db84e66ed436f16380ae09180861d09b1a91a90d608de3327689b7904dc08602b8246163800e001842e08d84b61d0843e44a918644d90de44990e604d9b1908dc58e1a5816e6c1a46a43590ae08d9b8a092c4ce1054237018813b1788a5904dc13a08885fe02da46a07083f291141030219c3902bc08670e808602b9c3e00380061a5858e272823610b8e3e1219c4a16e8d1902bc00e001842e38f84860219c4a6d18bb22eb8bb63098c0e19a9c3a16383b602b84561148d5a3749ba2133969a17f9b1a056805202f9aaa0db861102bc66a38f842e2ec8baea88a9765b19b1a22985fe1ed9ba23678b15021c00e0018e3e10b8c2230980860408556163aa2212180ae19aa97615288a600b81366d29b1e71d9c1aa97806613e84220a49ba620385fe02d84161f293ca45340af04085961638556145800e001842e38f8086121810215585961638c2230380ae3ff83aa1138249121cbb22eb8dba3628d59113dc7a1138fd2720444f10b806271d43ab1f49c61092cc22309847220484c661e40af1ed9ba602b87163404103021800e0018e3e10b8bb22eb8102374866235684563679986967a975040c086003800638f842e2ec8bae0408d5a1158d8a1479835040c08600380061d08dba11388720409ba66cd9bb617a83b601991ee437a46a6c2aa2216e8249040c44e36e851e36a808660d851e003800610b87422eb8bb616e845214d852a01480a604080be12183aa17c44873038c260db8c225a6957217ea65e229880e5a887ca6d0834e6a9410321c85f235b85820ed91e647b969a42b90de17e848e04087c222985ed113cdba147808600380064cf848a19aa97616e844e17c8d6e0ed969a17f84866c945f36d68ef66d745ef5a8969a1f285fe6c5448b00380064cf8dba36a80863088c26204851e00380061d0983616e845217b848a7248ef6725448b60d842e2eb8bb61f485fa60f848a14ba45517bcbb22ed8c2230988121cf9b9e6e99baa1f1887661b451f13184fa6ed448b1229142452a3fa43491ce460810227487d21b4a3ba5a841037189b4e91c9b21021c00e0018e3e10b869605b8bb606e85561ef85e20408d5e36a8dd24d585eeaf7808614745ef1eb800e001874221c871622985ee21b9b7e6cc9b6e6e083b61f496a117bd12644ca3fa47a85ea17b9c621609b4d17bc5fa88245eb6e99b36160c9de0ed88f5147c696003800610b8e3e1ef810206e816e1788d5e374935636a855609187422ed933eaf787c2147886e44991368fe90de160ae2291a9ba60ed9b35160c86e44c91ce6c78a4a6c0451f6df9b326c19b6e0ed85fe5a640873088c26021444f6ed824b3bd9bb9083db5e2be9b5106ec00e0018e3e10b86961eb87be02b8716340810201785861639b7d040cbb22eba7f902bcbb22ed8c22309a9761cf8087198866a204405f4d59835003c10202184320178562142869605b8c2230380ae00387a26d980ea0188ffe6d684fa92040eb1768a59003db4a040800e017856204f850a1a5816e1d09b321ef85ce21b80ea4499b6a456844e6d79f824ee887a6c093966d340af05b8102021805e158850a1a5874206e87be173820e21b912644c915a47a80ae092851771e844f389a46d092c56204f9236aa893ba17b824902bc5620ed80ad06ec16e040808610c805e14286962ec8bae2ea87a206e84561768e260188d5a374844e0ed84867349bb613196b62f1a3ca729448713eabeea8d444f3038c223ff8baa720877a71d9c6a3f484faa6e423727f98e9083c16e158850a1a59b7e17383b6afbab19040db4601980866d1800e10c805e158850a)) (q (ReplayFast.packedGroup 6 0x39185460e68cc1274deee1359ee5272dfea84685a278449c75a8885a5cb477f21aa3261df493f854a1563f2a1491dfc85620a96191d9c7661dfa19a1d2a02d1dfc77e1d4a0191d9e1b2807876686448f7210869a27d488f3088e3695c4887adca45ab4f487b2658ea921bc15a081486b21a95c68c995d521ac86a61c883e628486b20ba32661e484730d8c9a09a8cf11fbcd8a38247c730d80ce90c470f3628e051b4cc722ae46873dba55919fd01e408a54aa3c4617175805d17dea9a89445f3301acaa1d745ef315a919160c83a8924533a5682ed112c01e9cb443f52984020fb95a10e8ec3ab2843770c6abe29b6410320881010aec8520ae8f4a7e64247306853298341bf06c970506ec24606f81baaf5974d06fc2460dd958e409974206e974e17c8ca2414897225e897e5cc97065a4afda5daa8de0fd81be33e94d62e397610ddcca2483824606e909e5d3424732f85f617ba5ae17d85ee0c68cbe11285f206e902668488e217d85ee0c683a240790224028cae5b5873267986fe885843e241906226983766568246476a0da46d85821f68c7a2099a4510fc5ee10f85f517bc5f6328920e17d81ba18585ee328909669189da19dc3ee5544617328980a184d09e48346073618d822f745f718483a2427a91218185f617c8ca2b78ae320bb8f7a185885220899fd185c2b20fa97ae7e6461318185f606e860b0fa9809181c5f617c81ba409a56e68488e24099a124078cbe9d88732679884604045f70e885f206e964217da56e56c45f7409962e238900a328909ea44961e972ade259a43a317d904e06e8ca20e8920e59043a3328900a39d904e17d920e95b95b20fb8cfaa56a6e252b8b5e2e3966259383a259645f706e902617d9a1295b86030fa97f517dd04ea56904e328833e0bb85f223882b241981bab788a0617d45fb10083ea53b45f73de9dbe7ec45f306e999e17ca56e5f445f35c5851606e999e17bd09eba745eb0088125161c3ee54b45170fa960d06ec1ba409998e5c588de3288586b788cbe9d8998a66e8832409998e24289c29088515161c1ba5c583f25f445833769429154cf9e31aa7b614ccd82400451788b905289044ff9748365139cc5692844b78fd8bdd121d096a56443f32fa6e906eefda10f81ba4098cae32884b60fc97f6609890a5f884864b6922210294ee10195b231ba07a5e5979a2948cf26068e164be8b5e3128a7e3cfaba25eb448710f902606e848612d83f25fd890a5f89826241a37698598221138fb6409901e3288322318a4a2b2a881632b8ca210294ee5e5abba56544b706e9026068843e0fc90264028ca25fd98260e0884a10195b231b840a4838cf253b90824148b5e2e48b8e7179c66606981e2958de69f88ad233498223fa8c95122c3f25fd448710f81ba12183f25f0448740981a206e843e121884a32883f2b789825121c3f24098ca25fd890e88b9052101920e56c444f10195b110fc1ba4098cbe10f844e0f6831a101962d113d0263289052101920e58b443f06e90264078cbe9d887320688ca210f86fe12190520f6831a1134487483844f101961d10fccbe9d88ca2101843e587831a483844b41483d910fd022409900a328881a242a5aa88391da414906626991b688587da091920e580424718886167c9855284e41bb40981a2407974206e87325cc881a04041bb32881bab78976906ed026068884a424a2422708cbe414a52e5a483fe02794d5068c8d63d641372edaca5040c6fe87f40f70bba7d102bc44a8189cbd028c666b8e40873088c26202400f03d8086003800610b8bb22eb8c1e30880a238c813602b87ae0688dde06e40af04d808602b9c9a3b89c9102bc0a21d0810203d824611380ae10f913247a8086003800612185e6181860a6d89c7e6cb83b6272981621c88f5121c74204080f6091844e02b843e44a91861a5a1a2913441761489525dd41bb3568d8e1ef413702897aa03d8d7e1ef8bb22ea8885028c74204080f6091844e02b843e44d90de021800e001842e04d80a23b58efe1059cc1028c69605b85e20918baa71e9b5e73583b691a9b2a3ba9cbe06e8baa5b68bae2ed9caa35e8a2a5b4912e2ac86ce1aa80a252f81ca5b144172ea8afa72b81bb361a07d02bc0f60219b9210580f602b808606e40af03d80866e49b32040800e0018cae2ed8e3202b8dc66db86026df83b692b969a14a96a612196c2b4babdd121db9232a8c1e3a296b22d681fa19996762519b81113c0f60038006155a5ea38ca4ae03d80861619b92105cee26e241370218696bd29f3903dc0f60408086003800604d858e21a9c7d04dc69660d85ba04d9f390dbc59671e420f0839cc908ddb5e7368bc672a420f7368fd2713413704d80f708d877a0408086105820e11283b60db9caa1139ac279780f6713444f2ea96b62be8a2a72f8ab25ab441771e81833b59c7d040c00e001810213184ca105844e16e8181113c10212d84c66de441704084c60219c523b59c4d060e99a6aa4103) (ReplayFast.packedGroup 6 0x2a8e722e3ae322ea82e6b838f0200ca53240c91129f184aa74b8d7d444d1122964a8f39c8b8eb8c8cd6aec88863488d263158d3234a8bdeb4f809a2fd9fc6941a9c604a8a8e8e6802e00c8fbe2b7a322a468baabb0acaea6747ff3ec8a591fec7fa1ff959547ce3d24d651ef5658dda3ef4f2b9ec8f01321d9aa66cab866624bf7aeca50602aa76666eabb2b8c8e722e380aa9d999c266c8c5654299a90e8ccd6315a7c218188850d0e756321a75902ac34202aa50639c8b5eaec9a5e2e39a72b8c9a868fb9242489966a0e898cd1d9c9467ee43a331380f29a340ab9418cd60d0ae326a18e722e39a72aec9a5e8fb923e443874249291f27f1a95a4208c562eaae66609ab8667fab8a0c8a79a5da82ae957a356041827ab2d98ce0df8fee4d5a77212a8a5a14b80a90d0ccd6aec8c56b8ca95a4208e722d78b8e1d98342941874247c8baa2fd83a247b86e23ca523760b83ea59c52234879a7a3a4997d487ce8eaa751ef2fd8a5a396a5061d083a2335abb247c8e7247b86de09d9f3e111ac7a152801e112a70d47bd11249f8fb146acc4a0c18c59444e5663ec4f2b1749d5622b89fd0e8ce722e38cd6315abb22eaa3d2a5283a22f6ab723518f2a3c04bf739c8b8eb8c8c56aec8bf663598ba54298b12fdebb23158cd61d08bee9418e12b8ca95a4208e722d78b8e1d9834247c8dea2fd91122968e5a10ea099444ebb29418e1239c8c562ea86e217882729e6ac9674b4befa52a55eb148bed2fdebb29418cd63848c561b78bf6296ad6a9f1a55e49f4bf73969f551d9ccd6b8c9fc639c8b8e2d7a95a420a506315abb221c876644491ed1d9ccd621c8e722e3ae32aec91ee5e58c56b8ca95a4208e722d78b8e0d0838248897963158e72b8ca95a4209fc62d78b8e0d0a6de1d0924a3128de648d9a7a59c8cd2b99982e1d98f3e4878bf64b592e646b922a46aa6529e99a01487c84e63547672b48a561d08e722d78c565e5ad3e2f78886289a3d234aa4fe29facaa396921e296923a1b8a49a3b5876548dcde63129082b579236b99946a596524b34cacfa221523751a981d444c7420cfa9420e09112488da666938cde4048cd2486d3da2b4a71a51c51130ac885223883823fa9112490921a69e8a56926a95e3a48a5a65f83ea1b8982e3f6af31486cde62148c52475937299aacc667c996abd8981d0d0da326869a223e38c4a37993725428a5631692263fa834258b51f3315ac76364888547bd7725d6974251a9761479c6e2476c96227f4b1731b8b153cdd1ca667472f1cd872eb568f36bcb51cfa2285ce60d51cb5c588de66351c7130a0dd462dd2e44c9835461ddd67ea857e7dc51837a7a2ca15fa171457dd8e136a0f1453d00aa58513b32988cd3c9cf263ef5137371938144ce00244c91361578592804513780a857a7fe5133800a892167ac0544bd12e44c9e461649e7144cc5a6163a1a944be19e79a859688d512b0568285449c14eba05103332a5c1439c02601282eab0950e3010aaf9437ccdab4450db84a90da437856287050df436a16a1639e3d436c592165856678b500b00f9009435c02601282f5434c2be985924a9dc435f507880d0d6c35eb8d8359433c03200682f5430cde697550b79e0a8f5419c096b704b070ab83b90d2cb7628a8b050d1d0660d1834a758506774683527db4aa364796e60ad95f5156c55a2a850530e0850d413c542b8e81620f5450f404850e2509432a064aa32a8904e168a595413ddea15c9e21408d022645893a6445023250894e660500b008819d3fbcddaa1893553f8c01ea5b4f5b1659bf93d5cd9e9fc4f4f31ea5913cccad25104f03112ae0ea074eab371aa8a3aa4ee725ca2d93b6d6025f083ea5c147179fd83229248716b764eab0c8a6e68de8e113a1cfb60cc8812bd9867a0f84e7b0b78361399cddaaa24dab7d6a40e0becec27d682f9357cde662c4af736aa56e1b586e21a58e664d3831aae48c6e9f38d5e9db80e639e8c9a329a6ea2bd83d627e81a602fa042aa38b5e2a58c366358f8a3a38e864c2904a40498913a1d0f653f825205d96bd39ecc6e9db831a9f3920e33c89fab7f803a39eaed9399c96e977aa464d3803b2ce8c6e00e802a217a76e3998cf139fe95a0bd4e7b01f80be399cb860494e3734ea44937dc8be9c588c9377c096b2a8daf34a846936ac6e2363cd0e5e64d8753d969e0fb977935fd77a56e83ea5a74d7b326ac95358d79e0fa95dd357cd5e60f984224e9851357cd5e25089326204d5f61b894e6254d1b9ba8d13329920d343d4fe0fb96bd342cd0a3439591342cd0a343948d342c3f63424417a9f841660f4d0f34383f60fa94b9343d4de1009675342c3ee55c4d0717885ce363ac85138c4e213a84f680944e386984e28154c9733c8cfa31a90a52f4c31ab91a6e92c8c732b2f8f32b8a429faf98b21055ccb20a78152055827d2ebcc6e9db4b3f4278a112c5c31a0d94af73f6a6e92a9e7762f44aa3156a02a84d856e7964a4b565880d0e6c54a))))) (q (q (q (ReplayFast.packedGroup 6 0x3989063f683d63e58e8e1ab81a68e14f8b40d955e05d80920c68f8a428af229b78d3e3468ca63f689760f58e8ea5397827b74f8b2df8f8a31b90360c6acea5189a7e67da4f24c292be2ce8fda3a3a69e6314f8b5198885274cf8a40d809223489d2473928e519946231a98e1473d46651899f6475ae6266d4f8b2348f2b95b9a813c0c112b6849d325bacf2a91885e2ce48d3608afbe68988d22749012024a6fa3c0af22ba98b8e69a996e695990667d4f036958b7665b9a7e37991ce63149d360888d24048092251a6fa274af22ba98b8e69a9a5667d8e8a8fb8f96b8049d340d928eb0b9a7eb1093064a28f2a67d48d3234893793a955d234c8d26a080924b8909e810aea22e3982265b89d267d95ea69a48d3024946651898226a09a26bc48ce2184909e25e9a7e328a4be41d907223499f639d8f8a69a830e24d83ee557a6fa6958e1262aa7863128a56723a8f9234c97abc543d332d8cba8dc409302497650a3cb8ebc04117006af25024d662bf18f0249f944a069a4f60e4a56eaeba8ca0f490a2024965e599961659492ce57e40933c0927e0f490a2420a56e0e4abae7f189628d38c2e0bf8c1a4cf8ca233988d20719a8248f81162ae8092026a9160a386e2b37931548fd23e69a533f3c0927e258a34e306944a33c826a27f523f6958c4e48f531774892ff3968a590f4c9628d38c1a5128cfe09a83d14beda6e3a28e8e6594a0f4278a0d4bdcb8633f523f3168f8e69f4a0f2598a0d40ed27248f930240e52a74c0930a49c9246b3f4f034bd927e5989a2695b8f020ef90824a9a6de329afc694c99f695b9a82aeba8a6a329a6a695990665b52f7598927e95b92f6428a6de329a53268999f66a0a4f24c29246bf1a56e6a0abaea29a8ca4879a6a9e19a554bdd27e95b92f66899a7e67d9a82a0c8dea63152f749fa56e25ba5de100955e6899a7e6a0abae5e59a6a51a9a5538acf9ea818e294b8c37e0e097f14b3c94e0e752cb05fad254a9d82295b928d4a6cff63e68f814a3da7e4219a811c5eeba25687154a1c96e27f527f60883ea59851f33f6adfd221c96ea91888547bec2a9cf4f871ab8f85473c9429f651ab2e0ac91462cdea218a669444d0a228450335f9a206bc64f63a38a7820f84f2b69f9a569df98c53c9c11e3824f034049a8135fe4da8ff4d63248892a64c4d5f2608add341cd8a3678ffd2fdc8ea66d4bef2d6885d2c9c95a2b7c32294593bd274d9f6252996d272c1fa21748bb2db97a1221cc6e9e6a32201fab891fece8a2c9a6550e6cdea13742d319ca405017ebb23158cd601780ab47c8bed017ebb29418e12b8c9fc639ca95a01786de27e826a09e82761b88e6a0b480aa10aa8f6296833a0e684df35798cd0cec33a137a0721699df9137c59e1689e8d0e6ce12385839a13784ee13c859e75f44df1379eee0f1a04d137c5021f783c6741439bb18850213b9d410cedec2826859a8ac40ab01786e2296abb2941ae3202a805e1b7a95a39c827a09d86e20b48e6a09a89fa7f1844610ba8f60ce986a39c805e09d8cd61b88e6a111abb294186de0b4a70e2ea84de1e98886349854622e8399137ebb2941a95a01789fa39c826a09e82761b88e6ab8c9fc61b782d2111842ea3d833a2fd88022b7433b384833a38584de13b84f2138c4c275344df27483c61f7a04d0cec9caa72ab510b4ce6a39c8b8e335abb22ea801e29684467558542152a38e3308d2635188b62218f760b887ad017ebb29418cd6315805e8f0a8fe09f82d20ce81571788156173433b3848e6a747855a60d98321389d7676184de74f42d33358c56017a3c2a3fabb29418e1274b812b473812a1788157364ac8504ace6a4d2405faeca5063848bf6017803634c842a10b8d4e04a8e5e1748d05017ebb29c381569418e122fdae3239c82d20ce8272a71812a03180ca8e68f26b2085e23ec805d0cec2d2aeca70e055a5063848bf602a8e722e3ae323158baa1fe8f6227f91aab2591ee25d80da0ce4d07017918a90a8fb12b7d11235896c12a3dd5622b47fb3848c562eaa7beb269f4a74b98690b4ebb29c381562fd8cd639c8b8e9418baa2a382d2b1e8f290b4ee327f18a8e2b7abb29c381569418e1239c8b8e3158baa0b487a627f896a25687fa35f8d060978186aff832a4e680e135fce6a017918aabb8fb12b7ebb29c381569418e122fd8e723158baa09c812a00b80c68e98fae3dd87a6200935634191ce25a895a1504a8f39c8b8eb8c8cd634981563db8d2aaeca70e2fd8baa3c09032057c95a27f4157335ae327f18e722e38c56aec8baab4f8bde221809a3498d322a38d7e49faec2b2b92860558cc22b78152057528725b81c549fcc562a3ae32aec88863488d2a9418e122ea8fbe7d291ab74bae326359113b8ca506633ac6eaec8bf639c8b8ea56908261f98ba62c91aa5764d7f2a38c56aec888634a8d229418e1202aae322ea8d7e3ef9f4a4da986935fca8e3158cd6aec88863648d2a3498d222f7ad3e026a5063848bf6) (ReplayFast.packedGroup 6 0x23bd08e7e3904665a98ba66ca4da23d46172709a0260b997eaeba6fe1aa891a69e922206998d61208476493917e18b41c30c99fc60fca6d65f8982e2488f9642386165e681c25f48c820afa67e47d91fa947a3764c69046aea981e39dad0e60641c39b583f24e8908e2488f96185979a20a86c617988720858a323c388ee4dc83b214a86da8499f1e7918142b7dabfe45a80a643a81c13c3c82a9b586c62488f96423861699f8f0e47d91fa296a51e48c817e396931a41193520d2981e39d8b5e8db9819185c1a60799f8e607455b31eaf1a9a6a76e34c8d42109842e35382629aa8e5e382855a18553533c38a5a39a817e79ca1aa09da2653c3c6da86743270fc84060c9a4f656c43270fc84067f1935256c961e59cabae9b589223e5908e3b0922259696028809f8ea7d8b661aa930a4c481a659392be482ab762e48f0e0cb8326296abfe7af95da0eca67d4ebd8d64e69a654d6d79a4e6981929fcfa60c8aef6202489329f935a224938231bab360c88fb686e89a22ce539b37ba85d224c89229f93971029561224c892420935a29f920e8108ca64e0934b31b831a95e48934d68a7e0fc88924e5a602609489329f99fe1028a7e558939a29f98ce20a935a4eb93ba980abae4d2a67e47d91fa45c91ae65d84761f69a2e69c83823a490de22486254eec3f229f98254eccdee2a253af1aa86c6612539b29f83f2102935a609950226993264ca8b394e5c8de68b53830fc98254dcc8ee29653632958b629a4534b4d299d224699494d6ca7e4d3c40659a4aa30af8aa14d2c90e24299354cfc9a6354a8e221790b5354c9a635481fa30c83e14c5c07a1e481914b8c1b2bbb52a7174acf61764a7f4a98a7d3d1cd3a3d1455342585514b4ceb2217a5494a9cf3a10292a64b3c3f253b52a73e7909631e9002154920ea298ca29388e093ced09631e8f9e0c68f3a810920e3268c362a4a7354a3e56a9de528323797f549fc9a63d8523f27088ea3cd521b32c83d5473cca60f54a7f29f9015406d5b20fb94ad2fec40a2fe5017101840a52b4ff3237954d2fec3f25224a7f3338bfabc78c6a425abaea298cfeb788b5e328a77a39d84063fc965a593a7862958c3e28a924248b92263bb8a7d3fcc40658b88de3e78bba4258c6a3fc901628a964d405d0968a74f473518ebd35dcdee3c44d63237962d320c8ea5f44bfb0fc8f9e1018c6a425af02a29a7b64008b8e5698f3e3788f4656a4bf32698d1924de7de07d805122ec90e24a9a29225cc6e268a5de9d8af66b7f979632ca3f281e439f0e79a7d1e5cf967e3447f2b48b663348e8e33783829cf90124a9439f24d80922c9847e225a2fe0fc839eaeb98210e7c3f21e590923b092fa0e786aa608a6fe429a04209aa1f90e7d97265997be358a0760e7479765b9822980879661d9a261aa909224389f647d91fe46b928a424890e67d830a631489711f89362c980928bf83f222590924299822a29abae62a8e123b092fa8c7489731b8bf222e88952fceb363ed8322212885a86e986297f9791225c8961e588bb93d9821225d09260888ba68947972379a2511fc93611f8b260fc898e608447f2c9893611fa2fe0fc87965fc988e6739502aeb882a1b18dea68a9a1e2b48b662fc47973348c6e0e088de1e598220c6950207792c67f199fa0f58906329838a5e5889620c9402adb489742489f647d91fe947928aae3a5a269647971a586c65e493b24eb9502aeb81de99b98ca62d85132d78f8511fcb2624d80928bf8c6e424809ebd8979221686c637a83229e6a5da6048e122dda1a609ea2610c2c4762fea3b101ac8de0e0891a1bfa34a96a87964b487da225830a0c48c82405901a35d847e14483ba01a92813e1d01233792193cacb66a344cef2648b8e3acabb630aa7a92c9c0926904937024893669048bb9b288b92c7c6aa274cde62c74937101966122eef62aeb979665b9a6a22e9a55234ca563e140930249765160cdea9f6409302488d2ae4858293b89d2608a85267d837e0c38936bc88b5e428a4ee6a08092ae498229be8b8e2809a564879a6a8d1996d274c5820248b26234458302488d2ae489d233b858224d8f7a4a38092234ab929be98226a09a7e66da85267d9a563e588262ddab869689a6a4b58b8e947a24689ba826257a33d160c58255788d2024ab9293a45832748cee02488d2ae48f2a9be91ce27e8e1269fa85267d98c662a8581473da7e27f895e2419a8265b9a562dd8de69f698c53e2c83a3944f2b2348092ae48a06284895e24d8092810928e3c0a6fa2e3827a2908e124be8ec276ca31e0e69a5133bec462344bd309ea041274c0922348322256871631bab8a9e6807e0bdae361ca8802376add602488d21c58f7aae28c6e9e6807e0bd872ab8d8322256880237689d255781763f8819200cab92ab1aa8e39a8a7633b8e5a0fbaed67b549d3256880231ba79ab0baa89234da26274955e2df817602488d20c68f2a40d90123e2928e51994629b7aea634f8bd232999f6)) (q (ReplayFast.packedGroup 6 0x2678ff226ba6fe26197828a48e8e5449516475950d224c40a101848a15686164c9a4f654f952e54788ea2064617335ade255a455b263840a101848a335ade235f448b335831ab788e7231a89c29498892122a5769bf448b335ade27f1abb2335831a94988929b5923eb46a95a420ade21228d42435448b0c6a52651fa355044c16e0fc982205b840a55784060fc82e22708a4a3ceabae1568bf60448ec24be848a26ba29222e8aa1122c11205b840a55784060fc82e22928f3a23b8615044c16e102955e10183f20b88f3a7f189c2292855a9b581110b8d66256c93be35893ca0b894ae335ade2a569082aecabae59c960258b848a596964e4048bf90b8ccd6b789eaebd8899a0b894a252c948e5268916210a22d4f2d3ca52b53bf4efa4f62ea8c6a270ac964f2948eb62949e52586f252453cba569082335ade2aebabb259c92c258753bf9b594ad4eed81e42f98194c9cc7a3da82de79e83629af93254eacb629c94a973a4ad8122ec8ba4ee499f0c68cd6b088e724ea8baa31a8fa664297e694aa6e68e682ce24d8a965658a72b97880d0eec31a64297e654142e33e98332266899e3da83ba0b8ad3d4eec9166515353af9a3594cacc5e3daa4014b8ce964b85327a788ffd4c6cdce30d523f35893aa48f4d4324887c24b093aa35091d645a98694b0d65a42f964d435d9d667ca2fa67b50bf248a9f5122c92a1224bfb3a597a6a8548935f9a2068d547d72d3885d1eec7d683b468310a842e1a043bb0cc8fa60ee416f1ee889205b92c123dc4062fe47bb05b87ba4ef90be4ee931a23a840a435951a552a73e4c4920a23d98cd435c3f24f2931a05b90be23a8892270abae3b090a6488a2cd42fd0be4ef931a1d0840a1ee816e2248bba4d490d64c9932a55291d65419539435dfc643550bf4ef931a0fc840a10187ba05b94aa56b962aaeb838240489164759656586af6242f95fd4efd31a1ee816e4f488ea0fc997620693bd4f4d3d2263935305b93814c6c3f210284061ee816e4d4952a4fd93f25f3960a4c6abae31b93da66b54030e0901242f53db6488e960c6836a0abaf3e9a699a54d4d3520fc816e609816e4f693d2102889250054074738cf12a0cc3e2d88a81500c31a31b89c2429920e8108ca69ba83d626ba79a09995614f6c16e0fc98264f4840a05b889227090a64838ca651195614d4c3f2102816e4f4935255853d3101816e59a53cb05b98254efd82693d99fd4eec92a2459949435c31a31b931a4358369320ce8abcf41d328caece0e481d2ac48c814d4ca32609946ebb3925b0748c830c6a526aeb885e32047bb05b8892270840610283f259b956660a925a51d947a66f82be4c6997aaeb9a763a4af3e1ee9a614c6cc6e0c681deb79525b31b947651ea5fd347ccda9e34c8397480520b58b1528bc40a53b41d70b584521eb41cb07581caaff845228b4aa32a899da243993d2a8c91a2429951261c92a248951124dc31a9f789363208051228cbba2a8489f6feac9682f481b24a908e1aaa3fe206a68518bc0e69db449745f880d00fcd1e022803e06443bb266880a204871a125a381070c9222459535041c31e041837105bc98607088923338b9e4c6ada640593524ee840a40489164238cde237838231a89c24cc933a5478e8e9cf93024c283f2443a5c649c917653b88a22278ace0c6850a1bea53a2cea76e0ab89ae01f83ba3e9816e2038472031862e06983d6496a5854eec40a55a5353102954d4c6c9860708892405840a35fd56a55393324ce8ff235f953e54192cd35fc916423a4f24c4920a99f94fd320d21a8e4498732081c2224840a55a898635fa4f64b34d7f54b88ea423953e0fc892220694ee263ada65478d7e27d498755a908e4b38a324ce933255a8986263aece0c6a4fa54f951e06982d68ff89364c2955a491848145fcc36376cddaba550eb3a295cd320c1c2405468b1009569122c91665341c32248bba0708c82122832294aa6e6292a5da0ab80e60fc9359122c68a0e590ea12288de0fc979a5f8908e45aee8a99f50eb0fc982d1a2c9c2aeb855a1a2923e4238d420e0901240c90ea67c5033404838293c91d64c090de66c41130c68c7a9dba53a04490d69c181c6b9989ae077a66d350d08e68898926758e8a1b1882a2488f96ac089f51a2c9c2156831aaeb83be69e98d618599c22d981de0f58ca65e59a6637b9679156c31aaeb9fc631eaf1a9db8d4210a8d4e1568eb69bf83d61a28ca609e8c95292ebae0c68c7a3e9903294aaeb69a68bb60a88a49320c1c232084060fc962e56c8382404abae59690eb3c3945542fea163c3d0de4c04c83224862710196710c9cffa9189001070c8920fc8326070a4f60c8a52a9b9a5da0ab80e64d641c30c983f227081c218588ee5f897c226e892242386aa3a3a3fe4c1930a46d91765e6882a11d87da18986fa14288bd23bdfc6270abae9bfa4d2069aa92241855a423922223b88ea662879666c48ef42388ee3e599f264e998a61f848242f88f5) (ReplayFast.packedGroup 5 0x1a8e72a569082185a68a42981ba30e8b8e5e5809e225981eb51981a0d98e9239dad2e5f04c3b044a95a27090a61858cd601a8322b08990e10293324b388f70c880d62688f61185e95a420806a05b811227090a623d809e1138fb63158cd62ea83321858c3523dc8f601aa95a04489c230e90a5322c0723d449874048985267e4f626740d722580d5068c1a24724c3b2688e851dfc9c21df4bf71e78ddd091cc320914bef333a2852a6c0925d241133f081111cce9be1cc404f013adb929ccc3e49d4a4b31d8a9914fc1b614f4a473e78ead262ca1aa55498724e93791c8cc3e63f42cf3f0aed501ac98aa56908239c8b5e3358c5605b89c201a82ceaec809e4a0977e5f8981a5fd8fea24291fe99f97990b3cbf601accd6315816e3f08722643831ab08806aaeca5263a082de0b3924a30e48ef6888c8a686406b1c8831a102816e01a93d6261406b262840a3fc8cd61c8831ab08816e3f0a95a4208e722d78c5627090a623b953e4cc932e4cd954e54b8f924cf890ab69951e27d91f647e91fe46b91d244391a63fa806ab5c95551c8c16e3f089c21df840639c9016a56816eaec898a4208b5e3358c565878d6258b872224291fe99f95d9262ca462fb8322a568e723158baa05b8fc227090a6262ad6681e8dce29c8371291c40aa56908205b89c22928832291953e027977d291cfc2270a95a3358baa2914a4ba56908239c8b5e335816e3f089c22928bee2fdabb2b4689da429981a60797e23128de60d98c8a3e4a5a239d97c24b9adca48aa65203992ad2fdc40a4b34bef292a95a420816e27088f6027844d2a8d4ee0fa94ad292e95a3358baa05b8fc22708a4722490a51c8cfea5934153054ad8d1a3e8ce14a8722072868d112c44a4d4a48e081498720c884a549467f36894110d9cb663358c5657ba78505bc16e044839e19f8e720fc8cd6315811260989860c68be60b783663db8a462f64987044934d23bc31a4f5467f044867e101966a0c6990e23babb2949924a8d548ef044939522ece965e99321224c392b9246830778682bcc42ab0b382a919fc1124e0461726883325e5af668fc83e1175e8fea5285d5156cad24ea44ff0c6a52613f448b2878a222fb42e319f8ea1044c3f2102840605b82e2044848a53b812aaecad1aa569082335ade2156982d04aebb2b468cd639c8baa31a8fa60c8a6e68e6827209e80aa29c8fee04a455b4ee97e1122c55a101848aa569082335ade24c98e7210289c21858892))) (q (q (ReplayFast.packedGroup 4 0x520a5fe67043130fc844e40586260c48d7e05babae26981de0f783e2af1837a30c8b92101965a5938cda3798a710c4c16e4249016189816e0c4840656c9602aeb8332268af669b2965a0f88e765e581a62c7964d0c4c29605b840658b8d62580961e24288321aa89f647d91fe46b928a0c295d90a5c3f22d0840a05b8d7e31088ea0c4829626394ee60b97d24e893a65f8899233b981e2d9979a20c8f92424a3b237a86c64b98f164af8e5a3c48a5a39d86da1a3429723a8b420c4816e42482950c4e4f660ba4d65f442972d0833e21c840a35f8cce05b8c4223a89c2377a6024e797c25f8891a3e488321aa8e8627d83ae97c847a3d0979a8ec847637a92d64b692e646ba37645587ea0a58bce14183124678a3643280f93a1d1f647f91ae4a2830a5e64ddf55a982e51f99c2377a6fd2d0c3f2102816e101967252b95b24098b02969a6d693dabae26583924c78c26580961e596a8ea2d0891a20c8b66339a245344d4464298d113a0e8e24964ddf28c9259234cb7237988d123ac16e044806a0e788ea1d08f7a3d2884a88f4dcf473920d35fc06a044839d350ccce0afaef930ecdeab0646173a28f124ad923a94796e10d9d246926406b335816e04489c2) (ReplayFast.packedGroup 3 0x4ce933255394ee3fc831a541909249f953e0b593463e4883224294fe53e88ee3f9430b0c48c6e35f88ea0c283de11e8896189e4de9e682ae039811e4d6447b0a5816e0c2847a4a097c224797e21aa909220c8e8627d447b0c486269a6abae0a5816e35f8c4211e88de264868e693adaa62c8b6630e499364e984e242891b8ec88ef5e2a67d1a3cde61aa890eb6a89f647f92024a292be9688a963e499f1189d082483a042329934911ec8ee65343df31b83dd0c2c16e10282960c4956a55394ee5478ff2b69890e035909254f883227d91f647f91ae4a2830a53f43df60b947e)) (q (ReplayFast.packedGroup 1 0x4489c20c283de11e97f64a088de18997e1237cc4224288975e6868f424891911ed50234443df35f816e310840a0c4830a0a588ea54b956a) (ReplayFast.packedGroup 0 0x31310196010c2c40a54742970fc831231b829635f816e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,5640410269157969445),(1,55399466),(2,34274628767),(3,14524141822477),(5,7154040715702963204),(14,7753640345154192),(15,14588969296013),(19,1958874377359690117782),(23,55935633),(24,16455825729186),(26,55869981),(29,10492577332614666),(33,28369841842),(36,55673428),(39,13213634720287),(40,13150429730447),(42,15147331850405),(43,16246171076621),(53,17548074106521),(58,16241463466028),(61,1210884422435006168721949),(64,6266949333707289),(65,29031211655),(68,65307165),(69,37821063),(74,17139786134161),(75,26883465353),(76,8670227179323015),(77,28368791731),(78,16241461893164),(82,20842881165),(84,4511355061280514189),(85,3970782157373524108),(87,25953136304),(91,31490589),(96,16383584008241),(99,14385500985993),(101,3970782156829040269),(102,45162637),(104,25011716669),(107,14179603856911),(109,49903267),(110,66975412),(111,11967799501327),(112,3357091591151189520),(113,6838846670840452),(114,917867135022908597412495),(115,3735817411837107844),(116,8808967899525777),(117,12462161474181),(118,16310720350852),(123,3735817413582200452),(124,6697835649908356),(127,13423693340815),(130,14179607584911),(131,8601235780072044),(132,7365512199476358),(141,4403831274281687125),(145,34425129623),(146,20217631886863),(163,34425118353),(165,33063453),(167,3826312857559310479),(170,14662395310739),(174,8595173534886425),(176,4973807084423358980),(177,7049392789154844),(179,7471477626825246),(180,30920232591),(184,4620673727438872226),(187,28501422229),(188,14526144870413),(190,8953285659693742),(192,24467488279),(194,11976533367837),(196,11977607109661),(201,9024343482413256),(202,6838365632402564),(205,14321487261326),(206,8319476780027949),(208,158763969405764287012009438745),(209,11702210941977),(210,22829384110604),(214,4438520929086411396),(215,2273153679652825934985),(216,40183944),(217,29220562574918),(219,8318019688487437),(221,1792258112626897789572),(229,8949636802314815),(230,33338487401),(231,33341614109),(232,17073758900404),(234,30783392300),(238,17135757508249),(240,6147421822282412088),(242,10066995192540174),(244,13976006909613),(261,8949360850665000),(262,7335878853892539431),(271,6766277557256221),(272,55390856),(273,16240656586797),(274,974563184882908608667791),(275,10878095473693),(279,24204364420),(280,30648916133),(281,30646815364),(282,30648912516),(283,15692245060228),(287,4512337619607069),(288,44849454606),(289,66974421),(290,62490254),(291,10351222039006726),(292,10351222040579590),(293,4439156313402465430),(294,8671255282409110),(295,1144918902468562336425092),(296,24473325190),(297,30917876903),(298,30915776134),(299,30917873286),(300,15829952974470),(301,8600134121515173),(311,33338479144),(312,2995182450250107400),(313,8742383975229588),(319,1995748864086720455825),(323,1182883605215121791514),(324,3769486031162471962),(325,12389920554525),(326,10492234943715371),(327,8177296429310505),(328,10492234943190538),(329,5372203513187933706),(332,34407002261),(335,2309344500429298928772),(336,12805221734026),(337,16105367754923),(338,16103756617354),(339,16105367230090),(340,66974437),(342,44849467918),(352,4476741065661993),(353,12388846812701),(354,3465172475251024423),(367,31855302285),(373,2180686582855100617861),(378,13763663172230),(379,8600133710196882),(380,8601641914812469),(381,3429151252153924664),(382,21244164633),(384,12803044293145),(385,16042431721685),(386,13215362726425),(388,34283291289),(389,1182883713794722009648),(394,5443132182320927758),(395,29032788489),(413,13213483679261),(414,62738063),(415,28635650213),(416,1040916718497013652340369),(417,8072368540183188),(418,17474107488793),(419,2182842919494381097),(430,5769115597764587565),(436,8775229331048584),(448,2001853407536357385),(449,10770410850248210),(450,10774259678341171),(451,33347194021),(452,10774259677816338),(453,13288005790361),(456,11758807251980820),(457,2162474519576435321506),(459,3970287446398942866),(460,4404043547412096684),(461,16654588274322),(462,16655125145234),(463,16655125669522),(470,16791486146613),(471,32795871285),(472,2179928567371789265456),(473,13449243297347103),(478,55413413),(479,17066897736249),(484,26881365641),(485,4512337620397582),(486,4263158111562269),(494,4258095333309968439),(497,1163698193149234830712458),(501,14320815146638),(502,10911423485731878),(503,4186036773160776233),(504,10066998415078414),(505,2310107472457124889),(507,31333126309),(508,7614282086575795),(509,8315765930383413),(510,2310318582052708383),(511,16241464002700),(512,25549431974),(513,13081841052814),(518,4472890088778287),(529,4439155487956083343),(535,105667),(537,6556807952885287),(538,8738942885065256),(539,7259960828305030),(542,34274632863),(544,3810949247288091113011),(545,13357530562201),(547,2301077618371229992090),(548,17553049613983),(549,1459475624742548958750),(550,28367202957),(551,3897525751764770854),(552,3248724269231258133),(555,7755020111804075),(556,2001149307240846345),(558,2310319543989600815),(559,25550480554),(560,33460399240),(564,4511925306416657),(567,1459475519189163994654),(570,17066525),(573,4600509985552413316),(585,14592731589266),(589,595813447149213152348541572),(591,4620286970984427562),(609,2310315555570870810),(610,7085618310226570),(611,25144671897),(615,17139786137241),(625,8738239961918492),(626,26218413711),(628,2310107888001245198),(630,7753776572461599),(640,17618139176593),(643,34276210352),(651,10877021731869),(652,25146241683),(654,11406619797654020),(655,30657319109),(656,28506688132),(657,2356453067808732438178),(658,8671395410424470),(659,8739562842305169),(662,88108),(664,8178677569393288),(665,16933632420999),(667,2198916658883004014218),(671,4620461521156008089),(672,5851777866760),(673,2356470166586377715354),(675,7755020648674987),(676,8671395412546198),(677,6633809408564682799),(678,28476211228),(680,10878116182544),(681,11551004387742229),(682,10951083498724414),(687,15970888681608),(690,3500504126356786308),(694,1922197201079376878724),(695,8775502729670297),(701,25950509608),(703,1182775522678407211540),(704,34288006815),(705,5121337978386658316),(707,16241455553041),(709,21380802696),(712,4620459733375084185),(713,55617600),(714,10915477798539807),(715,605636407630738981682190),(718,13357122403993),(719,66945712),(734,4088545415537160),(744,13218338632249),(745,24204364437),(747,41759368),(754,1182775028582410907161),(755,11969020535539732),(756,17615982764681),(757,7789308166874244),(758,55937172),(759,16797136956100),(760,15147331848340),(761,16797136153241),(762,16796599290004),(763,23376048437785),(764,17626457521817),(765,25011505813),(766,2310319818867506223),(769,32792193077),(770,7642263195390348310),(790,2310319545199137302),(799,8175850111397919),(800,8738802799124),(801,1903623935236419381279),(802,2165852236374370325),(803,1611509854265965987003404),(804,13449173378038811),(805,34149081280),(832,16448427742887),(833,17144227410085),(834,21246320680),(835,37769247),(836,4584396163355849361),(838,34409627289),(839,14539541818416666),(847,33461973640),(848,2310108438557911581),(852,34279874207),(855,8775502325964441),(857,7153549304070679044),(859,16248990365745),(861,6633809821015760937),(862,15216043187367),(865,12390749988904),(867,41492520),(868,16317309628629),(870,32939018893),(872,26488166565),(874,8953905074508462),(875,32662178436),(879,8953906156130998),(883,17613566848142),(886,7614282216328854),(893,3429327725530789010),(900,65131208),(901,17069315248670),(906,17626476960472),(909,34155126446),(910,64326293),(912,17273598334602),(913,27291900075),(916,1182883750150548782136),(917,7049672508346426),(921,7614278859041929),(922,121516),(924,109264),(926,28635902600),(927,17616384369796),(928,3429115242085687951),(934,22962926789134),(935,4602202692574348450),(938,16036245622425),(944,34154060974),(945,8988741414250158),(950,23395381294),(953,17549418646681),(958,65136361),(960,24333591173),(963,26335956475418),(969,8213794818171529),(970,44857597454),(972,3805764099281428),(973,13219151247924),(977,32677665966),(979,17625670315673),(981,16860476164749),(982,7436011783084557),(984,3501490389229841540),(990,33350330548),(993,2292092252676978202),(994,605636480077080976453161),(1004,16241461893165),(1009,4476741068554799),(1014,25954172462),(1015,26875318812),(1016,28501420683),(1018,1990149329749390343049784),(1021,34425137384),(1025,52260007),(1026,45164173),(1027,5588619149530911263),(1029,20438876701),(1030,10878116182552),(1032,3357094071376838196),(1035,6697905176271007),(1036,1903261743662215491101),(1038,158763969331689221216083416090),(1039,13449243308649534),(1040,13449243308645438),(1041,13449243307596862),(1042,13449173917031486),(1043,6556273527832214),(1044,1182883605215121791517),(1049,22186107525),(1062,8636211846025366),(1066,30646815381),(1067,203559),(1068,204595),(1069,3501490389229839492),(1070,7335878509758284834),(1071,4512337623286327),(1072,2310106169204566557),(1073,203529),(1075,28501420679),(1076,4263157303622170),(1078,16241463466029),(1079,28672418684442),(1080,45172365),(1081,28501690008),(1082,7258443085533208),(1085,217873),(1086,221969),(1088,45664479817),(1089,1533796184120371208),(1090,219929),(1091,213789),(1092,65372848),(1095,219935),(1097,8246431608559245),(1098,7330467011696779),(1099,16241455558701),(1100,16241463478317),(1101,31320526479),(1102,17209580414122),(1103,4205462954568150678),(1105,34558303977),(1107,14592733424269),(1109,217897),(1110,199467),(1111,4401363203525996585),(1114,1182881740580977405481),(1116,211759),(1117,217903),(1119,8670227172249238),(1120,4620001231375464493),(1121,4257389580781640212),(1122,1182883712692383404569),(1123,199475),(1124,201523),(1125,203571),(1126,10770410850248213),(1130,4476740126137873),(1131,211767),(1133,215863),(1135,21379690544654),(1136,196407),(1137,5847829379568165),(1141,4512334934207005),(1142,25953132703),(1144,201533),(1145,13288003157649),(1146,204605),(1147,2310319816176327197),(1148,13284239809582),(1153,57778329),(1154,222017),(1155,67221657),(1156,203589),(1157,4230174511228949),(1158,28361698446),(1159,27694530159),(1160,34145393775),(1161,215881),(1162,217929),(1163,1985390081178635332),(1164,213837),(1165,17475993402397),(1166,211791),(1169,217935),(1173,14680279575991322),(1176,2236207379969595496098),(1177,7444104811786046486),(1178,7732335187937758230),(1179,7588219999861902358),(1180,7516303143849202714),(1182,7732475925962986522),(1184,6555159626005533),(1185,25952084127),(1186,215929),(1187,2365785690349556040866),(1188,13694218962229291),(1189,6767926818665001),(1190,4620463931986651316),(1191,17693033718416),(1192,16105368540813),(1193,8636413163690666),(1194,13150431041165),(1195,64828040),(1196,12806296000167),(1199,217969),(1200,1903622876131693456920),(1201,13080230441617),(1202,11687544482191901),(1204,8988677133917858),(1207,3447165995216348298),(1208,2787748967574243398161),(1211,25809665553),(1212,10915890115400217),(1213,34416467657),(1215,88173),(1221,26881366665),(1222,8671810549818518),(1223,34426680991),(1225,33476143769),(1226,2300590312476094567558),(1231,17546997218948),(1232,7613657560721541),(1233,13833189533829),(1237,15966584522793),(1238,7047743511472136),(1239,32945055924),(1240,7158254834196),(1241,8811238468959898),(1242,15966584508457),(1244,23102519837),(1245,33325903889),(1247,4185192337487710217),(1250,27025814161),(1254,5850964174856),(1259,8950591339636744),(1260,5911824443227787784),(1264,16796192172697),(1265,16798201504940),(1267,32939009701),(1271,15970888659592),(1274,14179603914381),(1275,8949980942916654),(1280,1182882445436918717981),(1281,14871366020238),(1284,28639844517),(1285,32124522121),(1286,3843905729190507153),(1294,7614145035817543),(1298,25953123982),(1300,33470882441),(1303,8876241752596),(1342,13763254473232),(1344,17546996429457),(1345,6838367380127385),(1346,7610355528539721),(1394,13764328215064),(1401,34414080657),(1404,1182883747260162399758),(1459,28506688153),(1463,2310108438557112857),(1481,4758337853920645636),(1504,17486880005263),(1509,57774737),(1514,131283),(1525,1512339976114881812520981),(1557,8738255409540148),(1570,8812363819593),(1590,4403685648710821900),(1593,40184968),(1595,8319482680629321),(1596,19899906073),(1597,45673130569),(1598,9023571698924053),(1600,2198590496517460352532),(1602,33471426198),(1603,33341933209),(1610,503830906493042278422355081),(1633,32125834919),(1679,6200772609200665),(1820,310057506400271821763545144),(1859,3175539957498389006),(1864,16237696440345),(1867,8174891275718697),(1870,9024338508722836),(1874,13768086311476),(1883,62212749),(1903,8740318624148032),(1908,2254039801739206746124),(1932,8316591367289901),(1939,14592593963652),(1940,5119330265992800273),(1943,28360124552),(1952,51206285),(1965,31319214733),(1969,2254254776045591608849),(1990,4257390680574286350),(1998,8390129547567212),(1999,16799270754357),(2002,8671190059674791),(2003,5851883828957705),(2006,34154072750),(2007,9019453372170293),(2013,4402421487757457456),(2016,10492441101620746),(2017,8668436842228871),(2018,31602362568),(2019,4512342859349006),(2021,62218917),(2023,9017388024492057),(2033,66684561),(2039,34142510222),(2056,16386971770940),(2060,16449637537418),(2061,14595422980672),(2063,16379169266741),(2064,67215513),(2065,4115038294068507284),(2078,8986886527348377),(2089,51206253),(2105,3752841000827772457),(2127,8316592448919611),(2129,3536811502715556885),(2146,4403832713893959722),(2152,49897537),(2158,33065617046),(2161,6977933679333511),(2162,66974398),(2180,8740317004098064),(2182,4295746193206367394),(2184,8950049109503552),(2202,14591654439565),(2208,9023439901847597),(2216,2309813013807095421572),(2221,19493323295),(2222,9023997977327673),(2239,14587878474269),(2241,4295746327951757392),(2246,9023998812868724),(2253,20036262538),(2254,16654588274325),(2256,2292093077306236975),(2260,16860746704530),(2263,16448965138058),(2264,4258303820411736588),(2265,17626474054331),(2266,27836125838),(2269,213845),(2271,13833189533832),(2272,917894696594267584400516),(2274,2125489689979423114394),(2276,8670227166728839),(2277,16454879108267),(2278,33073499286),(2279,193353),(2280,51730597),(2282,16861283575442),(2283,25785823772),(2284,13238136261865001),(2285,29175148198),(2286,2878847006230347528721),(2287,23801450149),(2288,15147331818117),(2289,31869458603),(2290,55675557),(2291,28506688165),(2292,52529829),(2294,162603),(2295,17143959761079),(2298,8742593091709108),(2299,44862053961),(2301,51734693),(2303,26268053302831),(2305,30915776143),(2308,32139233480),(2310,14595419834932),(2311,62244971),(2315,44911245),(2317,8811239545853579),(2320,9058839049895598),(2324,124653),(2327,6838640511356036),(2329,11978433962127),(2333,41756302),(2334,16929599868057),(2335,4439155484330061838),(2336,17058161259048),(2337,16104159270543),(2340,13081847360166),(2341,32932193941),(2342,22967090191942),(2345,12186470390404),(2346,31869461163),(2347,31871062700),(2348,33348244140),(2349,22994559117),(2350,23124581002),(2352,34426681015),(2353,17486885510315),(2354,27835833483),(2355,25543126155),(2356,25550470809),(2359,29039080084),(2360,17626477220583),(2361,29032788628),(2363,34290893499),(2364,26268053304887),(2365,49114783),(2366,33461973652),(2368,3665026609326088),(2369,65383105),(2370,11978433175173),(2371,13449243308617247),(2372,13449243308622391),(2374,62246572),(2375,211839),(2376,10488935200347663),(2377,21380014731),(2378,33468265108),(2380,25952075418),(2381,13449243308613151),(2382,33460399252),(2383,3429002803709505077),(2384,13081847360170),(2385,4494221511301360290),(2388,32140284616),(2389,12806297577109),(2392,27832180383),(2393,12392631184013),(2395,66945695),(2396,8777913827689634),(2399,21380013195),(2400,25953123990),(2402,4265295268322889),(2403,31320004773),(2404,17625670332599),(2406,31332602023),(2408,13238136269738552),(2409,34274623126),(2412,6039335844072684591),(2413,8989020060222626),(2414,196473),(2415,11839114384521),(2419,27017948308),(2420,3500503712831706249),(2422,27017948305),(2423,29712019103),(2424,8423450695245967),(2425,29712021170),(2427,28636426900),(2429,196399),(2430,1117976814518756217412),(2431,3897948306243662481),(2432,34274623129),(2433,17626477228734),(2434,6777925770110070825),(2436,4439965969907002511),(2437,23380884744733),(2438,13484425394298928),(2439,3807240723739467801),(2440,7434091262669337),(2441,14388186930319),(2442,14252096446097),(2443,3176384370614745617),(2444,26749511816),(2445,8600679170529442),(2446,2364142396675182580260),(2448,11547632704197190),(2449,17556950855873),(2450,4620463863129810070),(2451,32796664995),(2454,8388202044153503),(2456,17626477194911),(2457,13238136266059289),(2458,1182883713795790499887),(2460,25953123987),(2461,17625667169945),(2462,33460399113),(2464,15959174705193),(2465,6904022703862214704),(2466,28636441241),(2469,14868009003144),(2470,27019522705),(2471,6633810580958368273),(2472,56729803),(2473,4402949244878872597),(2475,7614145052051977),(2477,13449243308358715),(2478,8777841881485974),(2479,64828052),(2481,33350341332),(2482,34283548319),(2484,25144671886),(2485,25144671889),(2487,65386689),(2489,33468265096),(2490,25543128217),(2491,6732608645453995),(2492,23932512403),(2493,3898442266671648901),(2494,52769425),(2496,6836922120737924),(2498,14969386984579120),(2500,174925),(2503,27835835019),(2504,28506688137),(2506,1182384384219665763208324),(2508,9981401530911),(2510,14521590422153),(2511,26268053304879),(2512,2783832318948374),(2513,17626476149947),(2515,17557083483807),(2516,34273584287),(2519,4512342859353150),(2522,57777865),(2523,29032788616),(2526,17626477228782),(2527,13238136257932841),(2528,3500961729889246852),(2529,44857597513),(2530,28506688141),(2532,16454879106703),(2533,1182883608653922597902),(2534,29039080072),(2535,16383207118025),(2541,66974452),(2546,24459399734),(2547,40184980),(2551,27824827531),(2556,15692245060237),(2559,17556937735330),(2560,2365785690005681306786),(2562,8742382893098132),(2565,16103756617357),(2566,13449243307570735),(2568,3500820990655270020),(2569,13449243307572271),(2571,33484276407),(2572,2310319753499799065),(2573,7469548514339352),(2574,17063674441753),(2575,4473914895443750964),(2578,8812355686965),(2579,3898583485611839620),(2582,7332601490144943),(2585,1182883750148394479657),(2586,1173551656132835307567),(2588,8949633556180527),(2590,6556823548657215),(2591,6202088480580111),(2592,16860476164740),(2593,32928516757),(2594,12117487982637),(2595,27017947271),(2597,34409627278),(2598,34139075191),(2600,14250881662618),(2601,67211921),(2602,12388846811673),(2603,13286388871822),(2604,17474108322320),(2605,15969948344968),(2606,17479206497820),(2608,34417516177),(2609,17063668103705),(2610,13286388872337),(2613,19364385929),(2616,49888915),(2617,15969947823752),(2618,25550470798),(2625,3898511326529268870),(2627,1182883750152165175352),(2628,17626474054327),(2629,29712021162),(2631,4403268670215775896),(2632,8740386001479320),(2633,16796187963538),(2634,17075377134260),(2637,24204335668),(2638,16454885153966),(2639,8742179559805102),(2640,4475326264253695640),(2643,37558921),(2644,3898442266670341773),(2646,131285),(2648,14592727393421),(2649,31856875685),(2650,2254473557982238286980),(2652,7083486392946823),(2653,16448965138603),(2654,16448965925035),(2655,16448964613799),(2656,24204364429),(2657,20438914697),(2658,12801165253133),(2659,32930617509),(2660,9016836249384972),(2664,2365368574519478876717),(2665,28494080647),(2666,7297072978272909),(2667,4258721903255246349),(2669,8739489407335951),(2672,8601641915345572),(2675,8174203805159465),(2676,16447756654218),(2677,8174198012534313),(2678,3428585057472503337),(2679,62215845),(2681,10774465837557287),(2682,4259643996797228708),(2685,4512337623284791),(2686,25952075406),(2687,1765021082466888523404),(2688,3501596493847543449),(2689,9024343484254936),(2690,62773988),(2691,25953918609),(2696,32123213455),(2700,978832084474884268047),(2705,49901219),(2706,3500680253165605508),(2707,7259957204161673),(2709,16861822276773),(2714,13766348841097),(2715,3027142627265470812689),(2718,25953917585),(2720,31318429318),(2721,24473325193),(2722,30915776137),(2724,24473325199),(2726,32125836455),(2729,30917873289),(2730,31320526473),(2732,31320526470),(2734,25952083629),(2737,25953132205),(2739,30646815369),(2740,31317904009),(2741,153353),(2743,31320530087),(2745,30646815373),(2746,31317904013),(2747,12805221734029),(2748,23398795917),(2749,31317904004),(2753,15897598187146),(2754,11496591528580),(2755,31317642895),(2756,33603536538),(2757,12805221734053),(2761,50684033),(2762,5851777874457),(2764,1211226879324912407914676),(2766,4259643996797229732),(2768,34410420881),(2769,15969947824776),(2770,8176613566001800),(2771,4185192348241653801),(2775,16655125669509),(2777,17626462249135),(2778,17556947698329),(2780,64072388),(2783,8741420820416660),(2784,13449243308651070),(2785,4512337623281183),(2786,48050836),(2787,26267917517371),(2788,25953123993),(2789,24204364425),(2791,14388186929289),(2793,8951012270366371),(2794,45656347156),(2795,54345361),(2796,55939729),(2799,24607800974),(2800,8949346196026908),(2801,27967176334),(2805,66945726),(2807,6556824489765010),(2810,8326484338696),(2811,55390868),(2813,8667955000596118),(2815,3500891359399975558),(2816,33074284182),(2818,3500820990654745732),(2820,6777925770114269721),(2823,37782065),(2824,15146913442949),(2827,25952083601),(2828,7473267286010446),(2831,17626476151483),(2832,13449243308357151),(2833,66945723),(2834,8388202044415633),(2836,32930613892),(2837,9018628733171753),(2838,11760318409367057),(2840,4259572110838493225),(2841,32929827469),(2842,33350342356),(2844,10464725373572),(2847,16108462350986),(2848,121575),(2850,31856872068),(2851,8809174861949587),(2853,14871640497319),(2859,34157218490),(2861,33347183241),(2862,4512232673412461717),(2864,65132265),(2865,1182883713795790499871),(2866,12531135705625),(2867,295536007888346133676176406),(2868,1182883712692385763871),(2869,1182883608657144085552),(2870,3429292609877126290),(2871,62218923),(2872,65131171),(2874,8953901983034518),(2877,32930613901),(2880,13238136269204009),(2881,44849454623),(2885,34156423872),(2886,55942801),(2887,17626477223095),(2890,8953906156134070),(2892,14595421407802),(2893,3898583485611842184),(2894,27835861128),(2896,13238136257932825),(2898,7436013396058153),(2899,1583184770618934664924228),(2904,1182881740580842401325),(2909,6131985085127708),(2910,605581066835980888338454),(2911,54043164),(2913,17488090857625),(2916,8808967500543115),(2917,29043274376),(2918,14579820421660),(2921,23391666737),(2923,14595410397712),(2924,28506622492),(2925,15692245060245),(2927,7614419918201476),(2931,16866929109171),(2935,3897807708345676438),(2936,66974428),(2938,2671062639776643596),(2942,17626476174523),(2943,25543127694),(2946,32943220404),(2947,12390349482628),(2948,32931145365),(2949,17273598859435),(2950,5588936221332884502),(2954,17625670871193),(2955,2787442124183280833038),(2956,66955969),(2957,28367202948),(2960,31320001161),(2964,2783833933757974),(2965,3898195767496872068),(2966,27831131807),(2969,3898476965178192529),(2974,2996169743513440806),(2975,16039733436553),(2976,8246431608559242),(2977,4620001234596689965),(2978,22076165223991),(2979,52769415),(2980,16867335973044),(2982,34426678943),(2985,33470901913),(2986,17488095859374),(2987,5588619080542999071),(2988,14592727393417),(2989,8775501788295826),(2991,13288405290661),(2993,16930540709017),(2995,25140474510),(2996,13768354746934),(2997,8740317007768094),(3001,33467740819),(3002,5443132182185135118),(3003,2787442124183145030158),(3004,3970287446398940309),(3005,4620461520215697049),(3008,67236560),(3010,64309909),(3011,4256187252598905352),(3015,34290890399),(3016,65380545),(3018,17626476934815),(3021,109185),(3025,41759380),(3027,7436158243466800),(3028,14818745019035174),(3029,171823),(3030,13449243305475131),(3032,24607800977),(3033,34288004767),(3035,8599858830199444),(3036,10464699625485),(3037,32677152940),(3038,17061789063693),(3041,12186470390409),(3042,16797136160921),(3046,28097992845),(3049,57750145),(3052,4474267033165332),(3060,28506688149),(3062,66975481),(3064,20036263565),(3066,12805624387215)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33766,get4 s33766 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33766 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c645ef25ba8e2977a4f60cf805e0f485ee558954e5478f3e31488524048e8ea4348bb54f91d6553472f67f91d668b471b0178091197c65e05b43432db8341197c06a602806a197999d0d0cc4e3e58341197c06a0cf82b219782ee6908402554abae68e8b66aca9a362e49fa5197c7da01a865e1009552aeba4f6bd89a3a684847e656465f01a99e60c18f961009552aebabb268e9a363138c590d0ce8a2958341175c6a2b8b449725d8f610e2ce962da81b29e542cf06c847905bca5a0b3816eaae83890f4ebbe07e885e25aa8e2977804e0cc86d6315a94217b8f628ea880ab368fae197a92a175438b01a980a01a943e50d9506590416f0e283d21b5871a125816e23b449760b816f17991f225d81faae9816d0f4c38a1f6806a684999e47599e50e2c38aab1898e185438b14a844e0f4895ea4588be0e2959e56d8f969b7959a56795aea488626024438b99c872d0b3c2ce22e838a12588ea01397d123ac06a6674497125804eba9982e60997c25fd8f8e404894240f93028dda6160248e722d785825e6404f0c8896e221990a643804d125c06a602806a1f684966849a466569012250ab824c0a376985ad1669044970c88c6e3e9899e94aaeb62ed82a2125438b58388ba11395b294c833225b8ca60e283e29b7967258b960259a9012250ab824c093068dd928a98580920178e7217b94ae3cf9782b408e8e1ab8af687348bb93d97d293d88ba25689fe2818af6428982e60997c22138e8e37aa23abaaa23122ee4f6185c06a60242cf0b3861622e88ea60b88ef5f897d247597f523ac8ea23b891a31b99fe675993a502940ebc8a4fa0e0a73eb9982ae3349302247953d246c8ee23a8c6e246998e66e93fa4ff838293caf2293eae664c082ae334952e247d10e794491b0c68c6e47594266539a2e508af2234fa6de8ffae662d780e6329930a55381760f590f61ab81a609448ef23a88ee6628f8e675993aa0689424c0a376246a616024491b0178e722d7953e1aba7ca8d048ef23b9022663992693c930a4af891a0248c421019869246ce8e0178e7254b8b5e9a7986923bcf8e47586262098092a56805e39c8b5e553994e1ab894e1608af6216a1b523ada02237d9c231b88de6a19a32520947ebc8a4fa34f90a294186fe2c8ae663f8807e55a819205d9e65237cf921898826024a95a017956a68c997e1ab8932216a22d22ec2ce1c6d61e1c69671228d61e1c6d60e475962d185c06a185871a5f697ea60391d65f2471b31b89ae01aadfe9ba8ca60de8cba0e28cf21cb97821c688a23a3a292250894e67148a364b994226199191c6c9ae65799a267a9a1624ca53d185c06a588960658491d659142cf185871aae4889660982ce017809260b8f8e5f886265f4489731b90a28908a127218af6b25ac5684184d6134a2beb909d9d0b3d82e0b397e25f094ee25386ae2dfa1b61608af50b3c2ce5f897d25f094ee20986ae216c9fa86742cf3f0a95a0b38f7a8b4471b185871a56c40f703d80911c6c962512871a59c966abc890a294197828b380920bb9fb63a388a11c6d6725879602583894e209a22d185c06a602806a1c6844e934aece24181a6216abae185485bbb381a60c6806a1f69552691995a679a3fe1ab8b7e05d930a43da67a09447db01a9a491c6cfc2b45806a8889a4266799e6189c826350461769299e61e59a3911ee5b2120444f01a9641102cde2b0444073e3a82696ea3b10fcc2d64d143c321781e27f743130b2871a9bc430b962ad4e9e1429711d87d9074cb3681e41cb2db8de618541c39c8afd22c5416fb7f89ca2ce406b0fc8069044c41a454406b05b82963e3908a01a831231b81c26088c4204497e20c8830a937a5da5e682ae606885a0f04113070806a608816e04497f64a088dd044c3120c281c24e993a223a97d201a9822074816e0a5908a40d81122708a32102937227981ca1b684062e490a63848e1687b440b2488c42225440764a82890c2ca2e070c312074829640d811227081c2266a5deb6141c327081120a590360c481d2344816e07088320c241c3102816e01a8296074831226389c20449036344a2fe310908a33781c25538382404ab8e394930249590de2b3955a07ea36a53e431311381d2405a6d6101abae01a81120e7816e0a5965a58b83824048f0eae3430b102953d074c8ea0c48c6e0c281d25f093e264993e697f41d30c4830a0a5903605b811227090a6483a042a2981d22d78fc660643c337c83c2aea41d33298ca20a5892a31b816e42288ea01a831aaeba6ea0f5885e06981d293d847a9e6a69a97f80e6513945a2a0946111ed9b6663940266c41d3069abae0a5903623a806a05b89c226b81d224a8f8e422998a66d99b220c8c423a5a86a2b488ba3788b2e66a8a52047a8b50c2c30a0c4829624a811240d89c2429816e8108b5e10283df16094fd0c4d0160c4829605b908a0f7840656cabae93d965a11f962d0f7c1120a5903627090a605b908a10195b2587abaea2992c1) (ReplayFast.packedGroup 6 0x155a93639a83ee155819a3dea2121af41f30178585065c37e065809233482be07c82169be90d224a9a5e05f99fe2dd8a2aaea89523e58c8d07cc0920df83ee4349561065c556017882105cd60e06590a2155817201780920bb8e6a39682be7f44173428a50602482ee0af8171065d60e06580920bb8f7a13f4197155805e0668e6a396868a52b4173155af720669ddd013c19605c97d21558e6aa4dab92013998a3e5998e24e90523f6a28d05cc1f202485560af8e6a05c90a205f8e5a7b6914e7f441731558e6a02482be3de8172bb5817e3969fce4539ed505cc556ae4804e17f872e08581723d2819a7a646bf05f9ed507cccd6a56855619f805e0668e6a07c94ee396868b05c9e9107cc5560c6ab92b088fb211189fa07c419715581961a290a239a8e5a8b2468b02482ee3de960e13fc55639a82be13f8e5a7f344ffa0d9669065e50601781961af94ad065c05e1558e6abdc819a56c855619f81961119e4a25ba4f60ccafea0f84197a4888a20178c56335896240b944a0659e49067c0f6033819e155806a13f8e6a396868a667855601a9a420af817e7ea914e7a4468b01a8886113812a1a299e51d2c2a2a5844ff01a84fe0279a4513fc06ab459dbe3de8749067c0ce1d4844e067806a602855631a88867f18e6a396817e13f9e91221c556208c19a05f8e6a1bbce5a7a4419f01a980a155867e335831ab0886ee7f1a52639a819e1118fb210b86e618d94191bbc31a1558e6a066817e1118fb27a4842e1bb86368298f611f6ce6a7ea4753b45806a76f8f7a429a2d113fd0e2402914e13f474b155819a05f9e991c6cfb2a228d928f140f703380f61f696721c683ee670af222d7a50602490a20af956a9be95e66999a7a3968f311c6d9c21c680920df90d26a1471b01784970fb956903dd9c203385561f680f612590a294180920af9672ba98b228909fb688787521d2a2d2a21a081125c0f61f68496024871a60b9a8668c804e1e69a011c6d66e58c8382434449703d87da3359672643982e51f831a221ac22680849623740f71f6982eae49671033c0ce0fa80f519dcaa6aea43df3e5a3fe470aead054cbaa05440f703386761c680f60f78a5a941809231b90a20d788220fb885254b998a66395e640c485322e82be9be95e621499f232099ed214d1d6686ab8668843df03383de296809231b8852ae2a79a0ab80e601f82f60a883ee23b892a246952e9beabea66a492b31ba79a039ab8a0ab95629be891f697939a633491b3e38d42985884e494a51eb10989123bc32231baac6256addd214c3ee21445ff17f872d214c09221499ba54b998a9bea41a66aab862dd988ab0c8b8e5b3a295214c0920af85fe55899fe9be9a5eae18a2a2dd9a722e39fa6bf4a29517fc2be3338f8e1898f4a54f8afe9beaed10f7c0ce0178e722d78a5a17f83ee558952e214aaba553951e25183dd214cc6e214a79917fce722d7805e0df83ee558952e54f88ba0c38952209aac6547a3fe16093064c38af646d911eb8683ca17fa19d225c95616040f719d8896428a50603d960d225d60e19d83ee22580923de82ee0af966aa0d9fb1225c05e52b471b67080ce19d871a31a90a259ca95a0fb835e2258a590d7c3223e9a79a29faef60d7a675225d0a2a5680922088b22680956a68c86fe9be96ce6998a2a8894823ab188951c6c0ce19d967220888ee02482be31b871a9e680e655aa6fa4eb48ef0179569214c95a27f8af6b2d884e9a048230fb80cd19dc06a667806a2088852113832219d9a420af83ee554a5da9b998a668d80e64e6467701a812a19d485301a9a460278675208c06a1f6882201a87da4298c6a113943667983ee554868a214811e2e4a5da0d88c2e3f888eb2628ab9214c68a6909a365b3ab862dd8a2a68e8b8e8a5468bb46abb21a2482311383ee6799552a2995e61a2da36ae19a39197c95267945ef3a28f29144c06a19d43d30cf83d105bcb663e140cf05b80ce197444b397ab39033c0ce428833e94183d302482ee0dec2b67ed40cf03397d2033982660b88ee024805e10094ed033c33e0338a5a66e99c217b896e93da532977998e0de83d20248cce11299aa319a76a33c851266c444b93d998e404896e0cc83e2069840254babaebd899b257c99250f4e4f666399ba017844a0f4952e66a992625091a917bd9ba0cfacca17b80920bb82b67e445ef017a8a9033c33e29685ee033896e97797961a2844a02488ee1009561112c96e977a76a5e5833293383e293d83d2081844a2998fae13940cf17b833e208840223a8cd6017a76a54f91d655389620e4944a960a67237d80ce14a886d208c4021c645ef0ac833e100882225ba4f621485ee02482ee23b956268babaebd89a723b099763a2990123bcf8e5b748536a19a6655a885201790c202448230cf871a20888eb02482ee3de82ba1cb91e655848233358c560178e7254f95625558b5e47588225538fea258839299c930637da3fe14a951d1c6da86680956aa268626)) (q (ReplayFast.packedGroup 6 0x4d847d71f58ad9408c85640848a316b88a102accd602a4a7f01a8a7d072d0860725043024904145ac91645a435b01f83593aaceaaab7527f3e8a649291c97a291527725392e1139ccd613949c701a89c5217c1fa217a7810a5c83a0a5450f0e088e614344072538405496e5f61754807aa484a20cb8805473c8e668b507331d91cd18ac1b218a46b31ac9071495c3f24cf51074419a49492c862982523f37aa831141cdee03c8505480df7e8758bc687d51fb20ea77e37c80ee4b9915614151f3613a77e658455b67b855a67c48a305388a1189cf921894faf01a8fad454c33e2ee915147bc3ee55851e70fe974d474c3c67734ccb690a03668d9a3a332a5f90c2ca2a30f8a560c249c7271882a20c96b9473c3220b59341472c49660b51c305f9ea5469cff63fe8ab24ab417b05e94d542fcb9281046170fb8615144c512185460b01a860910fc06a10f509b4838c9aa298c6a99d8f4e0c89099237d08e42f405b01688dd42dd0b65544f3f5d3908e5dc4b7b3cf8b79467d0125d051530bb8f7a0ae50d742490d5453c40241d510701a977143dcc5669050e33e9a479435d08669250d35da806a69150cb5d8806a68e50c3602806a5a4507741d966942dd08e55a4aa72a9964541dd08659c43876929a126909a3a0e1980903fe1baa9280fd41cc82a27d50533769551410d80601a968940fd7fe01a968540ec60258b50330fa98193cecf3a5f04687a3196690f4c40259c435f31b8cd60b786860d743870e183d1408c33e4a58836678501742084fd1a2d4d21a2968d209d7165da88265cc449b5db973e251968d093d76a55883ee6094243126963d08bc22ea1f9d0d08bc24e08b82427384ff303c91053fbd1c2b86465f19798093f1d76a3eed7160ae958d3ebc60a5904f87404893aa194f6fa88a8e93d8ccdab5e4f5310096413d0e8e242d4f3b40491ed3ccc17e2d9a30a09d9ed13cacc6e9e64f1798690413c4c1ca5be4c033c4958d102ca52300840a2b14f1310394d53c3d29621a4b572d59551376d74e0fb98092d5d642100974d2d4cb562d48c129a84dd35d580f25624a2301a9759266cc2e376466316c8632266a4a900bcdd2198802d287e15e7dc8bc685b47d72878a221f54547256896a1514eb3053a5bd3abc3ea57649872619bfd3a8ddd67a18bc67a645a31689e9d037cd8a037aadd364cdd2198a4c5340cd02256a97d037cdc6aa080de364402f00ba4c5266cd22349899a12a4e97140a2353a1e162a6b9e89390c22aa8c4e0f020ac5130ec4ce131a231089cc3a770822673d4dcfab3aad23734df783f9d9a134a235377de0e79a84d273d46533e7a77a1949071373cd9e3fd4d93036913d35fc636281402f374998600b84a9358cdc61c3402f00ba4c28d74d433628ff534fcd8a9044b1f3e78b35228c8a28d992aa2c74d139889c392c7e3662c74573850a23615ca04933bcceeb9ea0dd33bccee12f9f4e8124cef74d84ba75f4c8781284be8374a432908a3e0068d2212a4c838aca16615f9e8d2cbcb2e8ac4aff2bfa2a5316e07274d85028124c4f856a06a15ca28d30ec21e08e9d112f6c4a61288d2200684652d0c4a2129802eac14b3741badfab854b2f81c85728594b237bc85727c54b1f39090752c5e2a681b85a27a24aff858857281b4a6738f8dba3628a663af4aa7423964102acc5602a4a836979a7e2a09a7129cd6be29c970529fd76a422977129cc4765cc4a673ac885e10b866aa004a3736ea4c528bcdba3729001280cd3aacc49cb1558545266c02e152499336e8d8a383498b020ab0903fc32a203405701580fd261c00e6b942232619cf60889d11261c22a08f9dc124ac12604b8c7a8e449230d39d99246dc8271a8bc66d248df0d382c1228c63e38f888716ba815208c0be208485336585c6ab3482309981251f6c1de269a8951d9c766af09746248971d1bdc5561bd47675ce975224e97211d4c752b5d96f11d4c6ae1aa94cd1cbcc664bd471b0c68dcd1afce8a5d7456f15b9e9d1a2c3f656245ff17f968252d840e55b45ff4bb94ce0fe9485161d4d65a483f656345330fb95b113fda460279809126c09e568437b2b48e8a2d983790f4d01243793021d9437b33790390d7cbda3158cd681142b30b9ae0eb2341f379a80cf81285a288d404f01380ce07c82b20f4805e155817e0669e9d0acc2b207c804e0cf806aa5682ee0de99950acc1f2013833e0ac85327ed41f3033804e0cf835e42881f201782ee0248f7a0ad9fb20faaed6aeb849a25daa0d126cec24889fad07cc1f2a2a435f01a999e07cc5560ac833e3968e6a07ca56605f9e9107cc55639687d9067eb9611780960d84197155871905ccd2abdd40f73ee8499013c0f6033819e013817231b8196428a5060fb835e07c952e9be95e632141f3941809242883ee15581f25798e6a2148a023b09222396a32907cc5560668e6a05f8e5a7b6419731b855606581f213fa6fa39aa93666e99aa05fa41a2dd950a66c8b8e7aea78a8ba44ff) (ReplayFast.packedGroup 6 0x11ca56e4ac97320c68c6e95bacea20e82da25d8fda4e9921a11d83dd0b6c83a2ce936e4e4ace224e82d911cc2aa5a443df4cd889d0aac3de0aa93d50f7d6be0aac2aa47b976a0aac3de44283de0aa86d6284908227f897a0578472024835e0fb88b911cc83a310861e0fb956a37a8ff10f7d7320aa86d627f897aa2e8a1242089060c3883a0f7872a18184b611c87ea46d93069ad97711cac092310acd25dc43df05797410aacc6e05782aa0f790824838a06326ac9644289060fb883a0c390820df951e11d8dea9d0a0ea556872e38443df44283be0f789be31b872a0248baab258a191cac3ee46f9569187c3ee55343df31b86124278c9ab25910a20ea0f60fb847654742ab05782a90b6cdea89242ab5d094d65c18fe65cc415fab1ab921ca8baa31883de25683229a282aa97b815e9e68ee60b68af639c8cd61818b5e4c888ee3998896609982e5f097d237a85822139f2e187a0e9225c89647b976e534970225581aa46c48972a783ee55a88965474a9f2f888962a796e52f8d71a2a7cdea2138c7d23bc20a2e188210f7eb920f7979aae483de609ab920f7872a3188baaab18606b2597e2a7597c11efcdea83a44b73358c620d7935638384b50f7cd0eb11872aab187be5da83ee0f79539181ccd639c8c6218143dfa569082559951a0f7835e54a47bfab1872ab1188ee3188baa1ef8e72a56ac962d789fa28683ee2f846073be8e12b2d8a9e1818e7a3dd8bdd2f8d5122259541286d3e2259c3ee54747bfab1872ab1188ee3188baa39ca95ab258b5e27e87be25996ea2259735259c83a4f8970a36b8dea838a04e89284beb2d9d8123bcc622ea89fe284908239cac9623b976a4fd83ee559951a0f786a211d952a83082de4ec48ef2d7890623b83ee2599332544496720e951e11d86a222748ef24188ee5ba85825cd48ef4e9883a4f947bf28687be2f8472b25987163ca88eeae2872abac4967ae492666099266024ab92ab189662bdac464e092e94fcd7c210197e1259d266ab18a1242089fe259ab925e680924bad2ea60b52674fc92654fdc3ee54e53f3024aac64fc8af6b1193fe40193f62bd53ff31092b25dc973210197054fcc09227f8a12259908231b8d0e4fc93f712583ee54f91bf31091bd4fcd3a64f9883a5cc53e729c889d4f8c83a11d894a83852eb5f097e23108405499d1ee5da51bf101951d46ec9524e751b37ca9f0a12e9ef5455d316932a8d5442c3ee54f500f304ad953fcd086b314fe72ca81aa46f416f0e08cce42798d60fa816e5e6abae62e4f870c18ff2699981a404abae3f69a4e4bc90de46c43570e08cce017a8a63198b925e59082327a89a36a8356680816e67c4dab2e4a62a36aa79d0d5cdea0c182b63108b9ea0c8fe669e92d64b692ea33692668dd910a2948bee9ab8355290cc4229090765878f8659c4a43017909ea298a0a384897a587964e5808a2a37a84761a8a0ce290a1d1141d58e1b885065cc8edb48f9771141e56e427a8a6282897a5cc8eda5a4975a29c8f9240386a2141915646e4f634f8962e6758f920c19a3268690863d88602aeb9a214f8cc42a2997964208ca658b99d61809a32a32840665353db23898694f5c3ee53f523f421923d4ead4ca4ea9486534923e53153d355a953e55894ae553a8b248f53cba1ca87a65453c30fb97d14efd54e0fb97f54acd76a4219771186e0c64acaa9aaa4a12e873861a7c853bb4ee893225397454eed6ee24e97094ecc3ae7d851fb11d91f94ebcefa8fa53ab536908653453a71a886ca53053a30a88e7d401c3eea2c4dd796da745036c4a61289006375a9a6036a3994e7d51225594e536bc95625496e92f8cc622f88dad4e6c6a21b295114e0d826421982d2f8e3f6bc2ac522f880228d4a5e536bcc628fdaf8a2faa5e60b68dae8ce41ff07f9fdd3b9c3223ed917e3b94be7752986637b99a5286c5aaa9547bf28c82de3188be64f087be1ed8ca228684524e0a88e4e64e571ef8e561ed539b06da7294e5ef0e75c53831e7a3d22fa4e571e7af6d37cd96a2ca98b917acdf2395403300c85e94ded7e2609a3b25e653730b58362020807e1ef4e0fbc28e0e0d851d7475982d2a2ca8a87484f689648eb297a71e23a51d75f491d65f8419b15581994d8c0ee4ec525b496a3fd4d4c476844534f933aa4e0f8436b0da83610f9ec02217a3820f98cb204c534b10ca64d3a0c31a3a083e14d1c8e655353431cfa8094cec9763d04dbf3848efa36f8a494cdc9fa83d436b0da8c760498022020abdd2b2c31a2b2533316095414cbceca87848bb22e952d486ea92486ac954c8ef0a8fd8096a5a52fb7409e7e1409ecd2b2c3d68718ac91ecc43234c84263558f721ec48bb22e95694bdc8e268452ef01a9a414b8c06a62952cf01a99e51abc9961ab52c301a88e668452ab218883e61f529779f8fd27b852838aea241435da0220d98d53dbc8e668f46af2c08f6e002462b1ab86292d8d0d6691430b2d8830945acc3e9904adb42391691c8c722))) (q (q (ReplayFast.packedGroup 6 0x12e9d4500ee09e89e84ea76a403300e80da2bd803227f896e34240db036803a00c81aaaae81b293d896e0cca5de94c8a060f8a4ce9b78cb232e80ee3058cf22d781fe0f4840233c8b5e9b7962e580815e59a41ff55a954e547815e55841b306a803206c840214c41b306a80322a841ab036803a00caaba161a4f625b8332977a532281a4ce0f8a6de32c8cba03b8c165da8cf22d797725d09706057c94216040ef204867a034a40645f820629a8cea2d2403f25cabd500ec03200e803e576840253f403f5af803b00f86d627f8976444815e00e80da00c901a10093d100fc03a03b81b203b815e00e80da00c883606a9082a568a064fb847600f8402075403f9b78c6a35e803d075e8b255841ab03b815e00e80da00c840206a93d103bc032587815e00e80da00c81d6420907652ba95a281a6debc8809224193ee327907631a908258b96720e090123e58e8e41293024c290de45d965a1758b86069964e0aa80ee37b8b7900fe0de0ec83ae782803e7d941d705281ab94190a29b78c6a2818c9ab2593ee11da1060ec83ae787803e7da415f00e80da00caac606a815e06cc40254f41ab00c80da00eaac605781aa42081b106ac032036803aab1815e06a90a206cca0625885f906ac032036803aab1815e1008032036803aab1815e20d85fa258880627f81aaa76951d06ac836548956611d8dea1f9a0de1be83b222f85ae782415f05781aa587415f420815d06ac14a428815f2818962406414b59a960259c883a11da3fe2538406bd4930500ed73200c80da052958e00e86d644489fe25d974205783f61a2923e5a5415f4ea94d900ed3ba00e908228193ee5dc8f9646792f23a38aa900ec03a42897423b6976900ec836281803a11d93ed052c0da00caac65cc958e16189622819082428976a5dc97063148405036c03295b80da17ea56e40640db95b858500ee0f6036aa867e740372538e8e496403300d80322bd911100cc036ba980364288a121b586962818906bc88b5e9b78cc606a824e00c89be4fbaf460c68bae1c6814a039807e02f81a6049872e057886ebc285de393803a05d825243b90f245c92322c28ad267c9a7a3a3aeed00ed53e5568476120af56bba403300da50606a824e9b78c9a4288a121b58c7ab258a063298ca2327af22ae481fe00e80321cb9d3a0578e3ab8488ce16b85b20a781d65f8981e53b817611d81b276e41d744281ae11d9f127c38afa76e415f31e91a500ccb9600c81d500ee50a00e88ee0574033ac48c7a0aaae12233853a00c8c2e30c82462d6a412400403331e837249f807e00ca54639f42ab3fe8ff630a8fa23829f5a2d641d731ea6be0d8a53ab8a83260758246ba4424f9b78c9a4288a121b58c7ab258a06241af22328855295ba646adaa77a9388e0a39da5e21cb9d3a2acaf0a093829f25997c1093c24e5f8981e53b81b20aaaeed093d10a06b84767c19ee613a9d0906ac0369b78c9a4288a121b58c7ab258a06bc8a5060cf855627081aa09389be0efaf462eb871a01f88225e0872e0a7874210491224788a72488890284042abbd58481093c1aa00da6de32690a228486d62818906328855295b8f9eadaa4e2382872e29282fe5a497065d0ae525d841ab00d90a228486d62818906ae4a4ee53597325a497725c1830e3e581aa3a3aeee45e9176447930a32483c9075eee631ea6be74e892a1e493160c981d611492deb2085dd057eee6ac48c7a0d892ae0dc82d6b8a831e014ae12b64403b919a50a23b8e7e0d8403700e8af600d89fe25b8d8d00ec036057803a25b824d00ec03a093415f00dab8a0abaaba05782da241896e25c83de12591ca11c97c20aa94ed11ccc6e4018471125c3de0b6896e4ef43df0b6897224194d65dc82aa5c142dbae282ae31babd6281908200e82da0f784725f094ee60b89420aa44730e08ce21259012251ac424c083ee8dd951e1608b5e39c8cf20248cc62e78c4249c8ae22f343df0b6803a4ef42db00e82da5d0403ba91a5de00e42dbaf5969253597725c189460aacb7e160403700d98ce00d8af6284909e42089fe2418c6e0aa979a0c68fdab3a96be0b698d653f91aa62cae8e0f793da01343df4edaf462eb807e0c682ca014847e9f798b90b6c15e62480370f799fe05782aa0b683de609831a31ba56eb3a803625d921a3f689062eb847668b9a865588f964048e8e1b2904a4c2917649daeee69c81a61c6915627ea62d0f7cc6e0f7831a95bacea00d890625d8fda486847237a939a680953e2dfa34111cc31a20e84766e88dbe1ef414b052a94e0f54037bd18bae01f831a9ba8b3a27fadfe9338ca600d86d6081a76a04943df0aa97e205782aa0b683de241883a5fd84724e091d660b835e4048dea0248c42394447305782aa0b683de5fd883a31b8612427ae3225e8c9a2848092b25879a5f094ee5f4847637a817683a9e0a3bea6c6170a9c10f7c9fe1b597e2af5883a11c97c260b89320f744735ec97fa4f283df3a385f6a7642db5da815e) (ReplayFast.packedGroup 6 0x22aa45e0c782b112dc4b61dd876e823461331e8ffd181dc029a99b3d0c9c27609b8abe0c985c28e8432709d826e8159b7a8148c660c9864a3b7a05d0c9c99a2b140db0c9860613480d9181dd9212fa06517ec02a9468e623538e264a345f700c863639a844515bc5f615a856d17de08215d9e01168c5a28209e02169a0a9168c5f6168a2c917dc59e1669ed917ae0921669eb9177c07e9bd44333ed842a10c89a20cc8815176d08a235884a9a1ab8d175c192111404b175804a50d45d701a9385174c5d244c8a59012cd56109804a0098d3210c93fa175a95a39f8f821d645d74fe8d561098d3210c90a23dd875d0f4cf960f445b3348a939161c09e40fa84a410458300a842ea08455b236ae8a1ac4553667853301a97150dae9c24f1ab5e119416f09d8445011c01a0c6ab920b58f020da402b05b80323528d2e39b9e8234b802a119804505bd43e01a938d011ca5a35280461118fb205b8549145d0da03a45076838a2a6814447177844629644b7813878a895449709da0410f3c97aaf543770dd83ce07144071a58406104448bba1848a82a857a805448b15a859e863447333589d9115c42e498444b112a1da8798ed287a444b1128ef23b7a1f1112d32e87744138c18eea3bfa30d101cee23c1a3090fddd0278084f27b343cb5bc975225596810f0c57a7ba439b0e69db61699efd0e6c59e1669dcd0d5dde678a84ee78e434718e86e9095c346748857a63c41cf3ecaaee44c416f18f863a122403300c86e20738a12420aa7a25d897e0f08fda25b8962aeb91120e682560fd840605b9a2e11f9a7105bc03201780920fd83ca0ad8c461b881cea9e897e25d896e3f6abae25883c20e682564448a1210190820ef92aa104838205ba66a0d58f869f244130f28032073aa7a25b86e225f897625883c20e6825601792aa0fd80923d898910f2c0321b881cea9e897e25d89620f0839a0959112017896e024966a0f295d9101cec259c90d663592221a8a1ad0fdc0321b881cea9e897e2589112284896e42089061049769095ef462eb831a31ba5feb999406095a9fd0e6cd321098d4e11242ff1a88d75073c1ce00c86e244442bb0df87e1073c0321b8ab2607382fe1a1840507fd7963278da9073c2fe0ae81fe00c86e2293805e02481ce0e6ab8a3ca82ae039891d0e6ce125b398266a19a2e67f98ce69790129438a2a2dd8c3e37b93064898a89073c03231b810601787b27f186e23c08a4e28ca45e014abfe14d85ce1768456b20a38a397879e38b836205a80e606981ce2a042ff10182ba00c86e201789fe02489060bf896a256839a48d84963e38cde3338b9e40e8382404a6b64c093064c292724a292be0fd96023a385821a88dea2b98f090e6c0321b889fe0bf895a25a840601780923338c422e789060ae8a4eae28f2a5b382ae039935a338837e0e6848211cac4240493028dd92722f3abea6588ae21604473afa9a190e6ebea69942ff10182ba0bf839a00c805e024923611c84973ab979911cc3ca0fa97f648f97e10f2c0321b8961e58b883a290439b0bf8032017809231086e227f84060ae895e48d814a4fc9799052ceae0fa81490bfc032017809231086e227f890607f82ba1018a4e38496ce0bf839a12083ca11ca6b696e9379120ce1231b84de62c950a2dd8a2a62e8b8e8b944735b38c420f2ac424c093068dd928a489a3b219d99ed0f2c5ea675ad3220ea2590e6ce1268098d6699839a20e8a2a89642ff00c8c6e041805e1ec9fc63c08a4e3108b9e1b889fe241895e28ca45e014abfe14d85ce1768456b208e5e8e28e2e1e7816a9f381a607382fea2683ca5e693f260b43cb338837e0f29116446928a46d926e491855a47c8df22ca8a5662c44075da82ba00c86e227f840611c896a12080320178092310977256397425af918a5c1448300c805e0248a4eae28f2a0ab80e6afa975911cc40600c86e227f89060ae841300c96be104958e5d08862141441300c805e02496be3108a4e3f797725cc919e3e2440700c86e227f805e02482ba257895a4ff96bd0aec032427ab4107fc0321b88a1207f99ba07f80321b889fe241805e024909e420971601397d267085163e38cce00c805e29399aa2dda41a0eb82b907fc0321b889fe241805e024909e42081fe5da804e33382be6099a8623883ea68b966a2568a4e67f9a5e3e58b7628a82bbaea83b232341ff00c805e0248f7a1b889fe07f804e18988e210182ee0ae962e256961d101c04e238862600c8a4e101895aa129a19101e84a67b41ff00c805e0248f7a07f82ee3ee41ff00c805e0248f4a293988a5d641b307f81b10fdcc5249243df37b9a5d0f4c94e0e2432783d9d5e13a9ff50b6d15e89d42ab0aa884e20797dd0aad7c620e97cd0a7d082427804d093c75e9558c05091d29a40042077379cb62f19b6907fd1ba538894e4e741b355094f2252952106acc8675f415f05784d213aa1221c39ff5057dd5e76a84ba1c39d45052c14a58740ef252881e64840db)) (q (ReplayFast.packedGroup 6 0x169a4b275041ab73984ba73a40ef00c8a5a06a867a0aa80ee73c432709da84d0aac032296867a03b9dee12f9e0903bc032296859a92ca05900ec1b200e89fa00682e61b7803229682aa03b83560fd84da13c8c5a8139fe210a8e820c99dee19e8576b1886627ff43270968326a6d9eed0fddd3275f856a166859e7589cf216fac610d5c0ee0aa81b200e89fa00682e600c8a5a1f7850213b84d674d9d2610a8e820d59d421989d2a15d9ce6096827674193dea6d43570b99d3606c86de00c8a5a169857a7399d2aabb87162d040ef0aa81b200e89fa0b9801a0d892ae3c086de00c8a5a11980ee365835614084d63969d590d5c3561368e5a7624357396a0ed0aac01a3c082e606c86de00c8a5a0aaa9ce1198d2636582b20b684d289ca232169857a79b888685242db7699d96169857a73e888675942b383ea11a169857a784888682d42ab06c86de0aa82b212842ab0b98f29057c15e826856a85f415f167857a80340ef1e7aec62f6403b0068f020b981b21b78032296803a1198d223658d8a03ba2be8c5a27a15e815e8efa18503bc03206c86de00682e600ea3a23c08466362ab462968226810827605f92f9006c0ee0b981b21b78032296819e00e89fa0d58c5a10e801a88c84ea765401b00c819e0068be503bc1b203b82760d582e64f783560aa80320b68a5903bc3560aa82e606c803229684360fd89fa0b6801b0b9836206c86de00c938aad1a5da9a68e3a006985639aa93637aac625f380ee1f7443700c8a5a8e88ba698cab4a0b643f70fd856e168859a751a01613686627fd43579be8e110aac2e606c86de00c8a5a0d582aa10da982827443710d859ea68a31638c88850aac2e606c86de00c8a5a06782aa15a859e14a84eab1885be852452b76985be75942ab00a804a06c89fa0b9836202281c600c819e4ab825a815a0867be83c60aa83229e6880a31887490d5c032296819e0ce835615d859a8039d3e81586621349fe90b9c2120b944c313b84c2782441710584ee47144177f984d681243577a39dfa79b856a12e83561989e110b9c1b2047827a09b803229694520178e129c882e6396841512ddf360f1a289105e3027b08af28bc42e7047945206c82e627e827a098abc609b80322968226385809a47083c605f9dcd036c0da2c543cb8c0a116135a2650b9cbd206c40db17a859e1699df500ec0da3aa803a0b984ee13c9d910b9e63a81942db2f988f2089cfde37b975506cc0322968a1227f82260678f021198d263658d8a0b682e610581b212a84b60f2852a84c857a86f452b00c8a5a14a857a83084d6216452b84984d682b43cb86a83ca87944b712d84c630e84ce164a27112dc4b684684fa83b44b7164856682c44ab00c912506cc03206c8515105d36a00c8a5a09c851644b866a10584fa131a11a3b5a11d105c416135a0c283485a67814417879a1be1699e550f2c4d683442e700a83ca08980320678f021198d8a0b6936a365842627f8a122968c6e427a5fe7d689be0b98ce609c8b8e1458a8e3969f390b9c032089819e3c08466284909e3629f5a36582e629643cb08980320678f021198d8a0b6936a3658d2627f8a5a25c85467d6851609c82e71ad84490b6c22600c819e3c0846634882daaa28f2a2f642db08980320678f0211989fe348896a12b82b331b8105089c9fe00c8a5a08485d23ec814eba08d2634d8226381935619684a625681cd089c14e31e810608993563c9a4ba0d8422719684a9084c03239a41cf00c81ce29641b344aae8105cca7e2d8401b30187421d7a33a006803205c401b7cf801a026c0324bf401b3018742093875e0ac808a11188b6026aef233582ee0c69f3e01f801e0068c320b6ae2a4bf802a1d08c060bba042012875e8ce8d460938d2a11188a63758d3a0b9852a084858612d81b242f8e0a10541b30f2822606c45871d0824e111852a1d788a600a87420128c061d7a33a351824e34a8dd62719dbe34e8d2a38d8e068c642db00a8c061d0824e1d782b2022844622d809abbc8cd60bb831a8ce8d3a00682e6229807e007902a34a8c3230b8c1a012908233985de1a8907e9ff861e38085e214a86f216182da271881e67946a342987420938c060ac808a1118c2e306875e22d809abbc8ce6177a33a34e8d2a30c8e0a3ff44b712da22d161c586633409b1d0824e30182b202284461a88a5a14a8032327809a3068bde1d788a601f801e006a33a40a8d4630c82ee0c6920e33c9082084ac7e1ac83ca013822653094c6533881a53643cb12d81b227386160f246b341f8b323b146a37cf868b15592fd1a1c74223c829d0b9c44612c852a18c87fd0acc742301875e0a882b20b9461f1878a5919ec59e1699ded187c446a748fb1105c4160b6c2daad342b30acab7200a87420128c061d782a20c78fe201442b300a87420128c061d782a20c78052093a33a40a82b21878bd600a8c26330a2a20598445187cc061d0875e914a3390b6c1aa0b6878a7f884da74c42b300a804a) (ReplayFast.packedGroup 6 0x23a48db392822500bcd92417802d112c8fe01a88f9104d2c2236440711284063bd8411236d74e2369741198cc5e3da8965155c55619845eb15585e90dac5560da46af15586ad17ec55617e496b155a98106ac55606a43471558345115c45629649671558e55067c556067403300c8a59256c556373494b1558b35250c5562c749371558eb124ac556ab9491f1558d01240c5562e948f7155adb523bc55689a467f155867d235d2a629648bb155941122dc5563d548ab155904d227c5564024897155aaed223c556bfa40a315580a1063c556063486f155a4ad216c556929484b155aacd208c556be1481f155af99205c5563684813155a6351ccc5561cc480b155a58d201c556a6347ff155a7f11fac556ba047e7155ae151f8c55639147df155a881076c556076432b0ca8a591efc556ab447b3155ab9d1e2c556aba449f1278a591d6c556ac5474b155a9791cac556a5d4727155aa211c5c556ae5470f155a9351bec556a5946eb155902d1b9c556a2146e3155a6ed1b6c55692146d7155a3a1172c5ca29645c71718a59114c452296446f155846d16dc5b629645c31708a5916ec5ba29645ab16a8a5916bc5ae296453b14e8a5914bc52e29644631558461119c556119445f155845d1afc5561b946b715586e9150c55615046b31b68a591a8c55639a454f155854d152c55615245cf1738a59061c186296418b0628a5914dc5362964197420872d055c1960558a59180d26a4c390450dfc9820df89827e143df00c8a5a2fa8601011c3de01185451a0e57e014466309ba5bd187d5ba37a9609180c092161c586180858e1649eb27b58bc6776460348085a677445eba218d9eab38361178c8028ed879e93745df256a542bafa491161df763a885967eaa29a2f1a2c50ddce3e089402b00a8375115c02a115456f00a8a4507bc02a07b454700a933914fc02a2b240ff00a80fd14ac02a3d0450f00a88f513ac02a1a044df00a8935130c02a4ca44bf00a9505128c02a95c449700a888d0b8c02a0b8448300a941910dc02a2ce43f700aa7010f7c02aa80437f00a853d0d5c02a1c9432b00aabfd0c9c02a0ca41c700a81c50c0c02a3a742e700aa5d10b6c02a96d42bb00aa389089c02a356405300a805106cc1b213741ff572964a37b95d5052c01a017814a1b7822607f82ba02482b600c8e6a3b08a5a4888e5a7f2a2c289a83b27b442bb00c8e6a1b78ec20068a5a396965a4888f3107fc05e2e3af2207f80322e38e6abc88e12aeb82260068a5a0b698ce06c82ba69742db0b698b237982b90b6cdea0ae903259342bb2dd8e5a8c0422705286de00c97720ae96be0b68b8eaebaf2238482264ac92fe39aa3028c589fa8b882e625596f663b97010b9cb765a142db05286de3b096be0ae97721a5801a00c92fe39a82dabc8827a5c18e8e76b958e03c97590b6cec238482264aca30e3a396f63c497010aed77205286de017801a00ca8a62e490a24bf8e6a07f8ec25af958eb5fa2668c288621af41b337a83dd052c05e024830206c91120068032296814a6359a026a1967220e923668f91da2398f61052c1b2284908244489fe006803229682da3e3814a57683ea5e691da3f6850e62441b327f8a12420911200680320b98a59052cc4233389fe28490822e7801a00c8a5a05285e625d895e0ae8f6e40e414b310803229686b62849082444801a05293f2476abae06c8ec2487886286b430327f89062849082444805e024801a56396be5da97723118dea2188e52467895e25693fd0b9ec2e4a1895a48d81b218083ea3ce41b359a960206c962d0aecfda3e38cde241801a587960256c895e0df830258ba6b640493064c3927a49b911e2b38a520ae8b1a5968b8ea1642db00c8a5a59a99fe3e582da14383ea68b896260942db3f6a8c506ccf8e143401b00c8e6a06c8a1200691129be805e42796ce0b6809106cc01a017809206c82769bea042bc896ce42782db633848263541b30178092006a6fa5b396be9be801a00c8a5a62c8e5a05fa361041dd2a7f684d27ff401b00c8a5a0b9801a31e81060d881b21b7a6e612883720c592ae06a8cee39a803b0aa803a02280ee0acc5a68169fee1349d410aac59e0aa9d8a12e9d590aac4ea12fa0ed00ec02a0ac803a134a05a19e857a0aa9ffd00ec02a7fb85a615e803a0aa9fd90acc02a75085a615e803a74a82ab10bac0906acd0642a40ef00e859e73f84ea79c403b7399de21349ded006c2e606c86de00c801a420803a1108f2a31b90be810ac9639a8e1209da9ce08984160ec84c23bb9dfd00ed06600e80328e8801a42082e606c86de29684663498d96ad18f2a2f6849603b81aa0aaa27279b85a688c42ab3bb84da76241ab83a8eee83b40ef03b850213482b103bc2da08984d675483b273a403b00ca58e3628f02119401b0b981b21b780320068f0239e803a3848eaa31da5da30b8326abd80ee06a9f4e74d84ba75441ab00c8a5a06a84ea1349de2169a4b27fb41ab00c8a5a06a859a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c4261b7815e3428546023808200789faa3880321b588ba02480ee42781061e880f6008818e1cf8d46153825678c95de0aac93a570418f9b4a562195834615c82560dc90ea5774107109809604140ef00c80ee067815f10986de0118d8d03bc0ee42898ce20f95d903bc31627e80ee008c6de00c987e03d819e11784620088d2a1cea4f634240f70c589fa10986de178871e03d810714a8d0903dc4261b780321168d0aa7ea5320cc86560d18cba32f80f623640ef200987d036cc263078bb617f4003428800203398cd000c6de00c800206680d9000c0320c586de00090a203b84da18f8106063833903becb633b819a03b4107378841613681060638541041c4d613b9fee3b29ff1000c31627e803211184ae0ac90a20f080020418822b2d82aaa2b815e0f18dea6094003428803200085250f0d0a200c85260c586de0f0800300098cd0f0c526041812e2ac815e10584d627342b30ac8c4d0aadf1a2c8859e0f041071498cee0aa849a04184d215e9fed12bcafe12b857a167a00912be17a15aa091126dd2a15e9d410f0c3c27c6431727e821242790a219e864619286321b78032225844678c86d63588316a39ab460f88d0a396849a07c8deabde91d2609449b8ac8e96766431700c868a111803212684660259d220d88315126c03211186d622e8d2236784ae1be8316095849a0259e4d126de3222fa13e126a98a07c9e8d0c5c1fe07c8315228deba15da179225c6de1ecc19a00c467b191864a18c86de00c867a00c898a067884a1ef85eaa2b8d22066aaa678c85de1ec849b1268dea5e683c63969f323f49f45126c19a126af7a4739e923b29e9521bcd961f9c09611946fb31b86fa11092ae3ca9f4912be9fa0f8832e12b47b332081f307c9e3a169a17d07cc57a15d9ec1033c03200080ce42786a2052819a07c40cf1ec81ce00080320338032228821214947b3000803208481f315081f10dce23a15d9e75073c0320dc80321db819a00c814a2668a0a25e86a2073476f00c909e033c14a066400300c8002033819a12ecb3e05240cf000837200c400300c80ce42789fa1a8814a1ec85e6066844618c8e5a00c819a270817a7a49ea677f9e1612e876e1f480025afa3ba53f417b05f817912eddfe12e9e151ecc032033848b427814a1ad40cf3f080321eca8a605286deb118e121a880ce22584891ecc0321a887b1122c15e3f584891ecc70e00c819a35f84451c3c6b600c46ef07592b20fb93810a7c7e222b829d19ec19a111415f0578b2d187dcfe1349e15166c21e08e9d150e6c39a7b29e6e3f39ecd0e6d2963f298d9033c59a033420b0c7839a169857686241af082819a53594eeb6b817e06b9dc517dc19a6b98d12bdc459b168833a3f5854319e9e72166a059033c5a20cea9923f580cd0e6c39a78a857a79c439b0e6857a7b08fd67b6439b78e8fd6790431f4a0a2ba88c8fca88f43171a8819abdc86ed0a7c7e21f9a436150423314c970d012c03a1c5831e01282321ec827a42886b617d8a0508cef22154404b0c7804a00e8716b2d8e12b308e72319886e4eb8cfe1c3844603686da14c8316427814a5c5829e0e6823254b43171bd999a76f811e2e8a27d012c31e00e87161a884460ce804a1bd86be09e863e80880da3b78ef2828859a7b4404b00e8716111831e01290a25148a06046c6361ad404b00e831e0128be60c5811e04686b61518d8637a99b90c5c31618746fb04b80c6a9aab8a12b431f00e87160dc403b1be803a0c783731a881390c7c67ea77881620189021618532024999503cc6be1adac46052403b00e80f258383175c583ea10097d254ba56e05240f300e86fa1bd86be18e82822e486a21c380f214c985903cc5325c39606664896e03c9d9900ec6fa067853200e86be5c3985a18c896e33b403b1be801a1ad863231b83720c783160678bae0d8acde361803a33b46fb1be819e27646fb1be89db1a884451bec6fa240825658349cf13b9fee15e9fd90acc2b215e856a82242b3801859e85d40ef03b82aa0ac434baeaa7120d249bf425a779044c112124455b242855917cc74217c424f1d0824d1d3cb824d84687319adbd176e9ea174450f1a1803111cc91617644330178471016c74e016442b10c850d027c01a02740d310a80d10ddc42e0dd499b2838149247c91e00c498343980491fac7ea00c45cfa2285cd25ccdca28048134d2881104ecfb204e486b328913906fc1be432477f3c3877e25c886925fc006159c566157857a70245676ff856671e497727798a525cd02258f496f01a88f266747075d6806a68d45ff03880510a8cc061d782ee0a8a92515cdf6e851a151149c5721499ffe167a14d149c56a15ea059136e9ce10585260aa84da1409fe1149c2aaa739d321359d2510fc43e17f4013456918e1c1870a0048d161484147388814214940d305180d201449676a38cc1250dae23d69c4d0ddcdba0dd472b1ca8941184cfa618448ff034a90523ec082341846d23ac11e31e8b8a) (ReplayFast.packedGroup 6 0x21f84f60d395c1076c0061578032309a37e3038c1e2ae839600c8cb2309825e0f140d308a80d2076a42e0019c12720855e00c9b6630983726b2a37e71584f60d389de571437308a80d272c81da90b80067049c8215785ca7368aee7318ab23bd9cd108ac1da3078c0e7ad85c22b0826e06640d3076a42e034860608a8032081cbaa08140d3076a42e00184260349c6a15780320dc8397b07821f0e586ca62940d30768cb22ea8c26034891a08782aa09c825e79783d602483150aac4262ed8c1e3038aba2ad87be0ce421f2ea955e90b821e08add6e25f421f2ea803208740d3076a42e001808e109855e00c85ca0aa82362f183720348aee3bd9b562ac9b59034cbb66a5839608a9b020349b36132ac1e629439753f86c655443732ed8c1e303833a2e48ab90aac1da1098baa2ed80320aa833a087955d0d1ebee262433b04283290aac03232c8baa3078c263038aba087955e0979e5e0f1421f1b286ce62741db0768baa02482074bb9765076cc0e30782062b08d8a063821e076818e3038c1e0818ac236282aa181891a0ce819e0cd421f0aa86062469afe0ce821e08d433b92a85c615d80050aac6960aa42070638a7608188520ce834618182ab0aa800e6bf434721487422ea8a9a5ad83c27049b3e700ad4a485433b063820621482122ea84160aa92ed0acc00e6b884fa1319af2aaa9ad10aac60600381d9081c18e2ea819e00c820601a841669081da2ea806a690800e181817602b827a55442676bd9c7a0ed9b5d081cbaa5d9823608781da063823606783aa00c8082109800e02b8afa1818ab209e85aa729974e5af8cb232b8bb22ed8c223098c0e1bc8eee3b28dea0819cae5da929e4b4a3de23283e60e59c89087dcb22be9afd067c19e099891a08d821e1699afd099cbaa5d9419f2ea84160878092067421f246823616981db6b38bc66ba419f2ea92ed063cbaa3088c0e0aa82b2063819e020821e1f781da23e826616183de0e78231099c9420d1833a6b387826bf421f0878d9eb82421f0678082b2282aa0ac818e0dc8032303819e02084262ea8bb63088516099811e043846a014853614b821e1d484163419dbd105db666bf83b67204267067ae4232c80323078c0e2ad808230983160f58266b1c43c70f58315067c41600c8c0e3078ac2362ae0a06382aa7978baa0f183ca08c853206799960ad83b26b344173038c1e2028ac10f2c3ca6d9877271543cb1dd878e6d143c72ea891a34481fd0f0ed9a2a643732ea9b3e6ff9ada1819c121e383b65c4421f2ed8bb21ce821d0d1c9426d78782736433b39385962509b3e1e09c110accbaa2ed89263078c0e0ac8ac22028335087c532068821d0cdcc9a32c80323038c1e2ae8cae32a8c2679783164d983d6193a6250c5cb9210f42b332c8c1e3098c0e020ae421c58ab600c827aafbac720f5843d0aac89a0238c1e303ae563078c0eb908ab609c808e064abeea61418371e81826ff423b08e9ae61579ad908ec5761589bfd087db4a720876a70641ff024963a01a9585067c532581418f025ae35057c63e931410741aad2903de23615f9e6903bdda6765857a759400300c800212240bf4278149012c1fe05740030008b5e1b789fa01280be2df8b6655640bf07ea8a20f88cba0cd404b0008b7e00c8e5a02f90a20c586de27e956253b804a03b883a21394ae54f80f654b404b42886de27e80022d7909e558956a39c955e3108dea00c8ff255380ce1a8804a177a24e254953d03dc5e203340bf1b794fe2df8001008dc3a9209c81000c0321a88032000802201280be17a93721198d8a225810602f8002008804a225803217a93721198d8a10980460c589fa17886de18f863a03d818e06785a608784d63b29e19087ceca79d419f00c89fa1b7831600080be17a802201285e210980464dc8466362889618e80f6063863e0678eca88e419f00c89fa1b7831600080be17a802201285e210980464dc8466362889618e80f6063863e1358eca840418f063a0fa7a3a23212da28a7cd87d208794e5063c5a679b9e127a89dca1f483c65f840f704b80f68aca2e289ca11a7d083b21f483c659f40f703d83b206784d6893818e7cc419f8439f12063c21e0f194b5041c31600c809a04b815e03d8576041415f07ca2b104bdec279c84d6785412371384d66ee410782e84d685340f788d84d683f40ef218a83902fc03239680321b78316000802201289fa02f819a03b40bf1b7a98602f40ef03b8df60ec80f615d823a166834675a40f75219d221e7880253188361ee40ef1879e71032c54e3498d460da40bf000802201280321b583161b789fa020884a1ef812e04880c202f80ca3488d2634a8d9e0f28aae42790a222e8b86024a9a63ad82361a48c3615385de3ef404b00c890225a880606786d642888ba012850e3f18091008c002008986a14396bd008c0321b584260c586de27e815e42790a222e810634285460078082023802220087b61baac6a153825678c95de0aa95bd)) (q (ReplayFast.packedGroup 6 0xab7aa862b04057020818e0058032003879e32c8cae14288ce0159c3a6fe80a7705887e2799a11015c426063800e1ea879e0058082031850a03a83aa1d08a763078c0e03480562b0ac82aa940571098bb20188dc644daadeaacaaaa08985e60298e1a01b89de01d887e01540776a99b1613d8e4101bdc6a6b99aae71f9b1e01b813e13d8076ab59725015c51a458916643191ea1129ae66ab822213d8055034c426063800e1ea879e0058082031850a03a874229d9c127009bfe6fd9ada3c7806e21f80d20189136aacaaaa7039b120299aa208681464589196431870a015883603e40d306380826ff800e1e79bf621f87aa0058cae32c850a23380323088c0e3ff89c668440c700c8c2230380c63ff80d227181da08e9bfd076c51e62940d332b8cb214288ce70e9bfa7129c166e8887e1339891031c50a03a803201880c62ac80d26b89bfa7109c567059ba2714813e2858d723c78e22106916e01d40d3034823a076822a6b4423b32b8cb214288ce6fdaf4e21f92ce5c7422b0769bae2bc9bb1076c4c625d40d36ff9c7e3ba9c6d031c1da0319bfe6b99ba66ab80d271f41db6b89bfa6e89aaa71480d304f84ca22c40c700c80d20319add034ccae32c850a233887e034806a277af4e5c740d362199c6bd387ca13d9a99031dbf66a99b9e70c823e2778701020c18e00583aa003879e025842632c8cae3088c2617085aa17180062338082031880e02e9c7a7139c2e6bd9bba21f87ca61b80ae1348ab26b040c72ea8bb63038dc6886864a505aade9e682e902ec0723088c2620380ba0348afa6b780c66b440d37089bae031c87e21940bb6b88afa7104083063800e1ea8cae00585c632c879e16a88ce00185c202e808203440bb3078c0e2ad8ac209e800e0058cb216a85c200c80961098caa2ed80c6014816a19186f1020cc223038ffe01c80822be9afe6b79ae26bc887e3f49a2d020cc22309880e3038ffe72c9c427089bae72987ca3f499fd01cc08271a4017063800e1e787aa3078c0e01c81422b0885202e8016060c5a60bc4017063800e1ea879e01c81420059c7a03480b28ef8005050cd8a20440d3063800e713879e70b9bba1f28c22309880e1ea8c0e3ff820e732812261e40bb0058e5a6bd4073005800e21b805a6b980676bd85926b6405b016836e6ff405b16385a670240173078c0e005805a25fa4b60aa82721e28ac1016cc1e3039eb62b08ab609c8199005c86e003c0d2367805a24a8066016800e0059ada08e85a6001a9de702401732c805a30980168df8c0e3078aba30880721bd88460f140b315e85766bd407300097a9019c05a30980168df8c0e3078aba2e485f5016c016003805a0cd9bfd016c18e00c80d230980168df800e1e8874232c8cae019a42eb1980062339bfa6cf9bf66a8a61e21f9622570806a20a81da0164067003807216a85ba019407332c818e0348c26005a37e00387a232b800623383366fe9b3e6fd9ada987887e0ed957d005c00e06380d21e8874232c8cae00588526fe9b3e7009bfe6fd807202c85ba17280062339ada21f83b608a40b30348d9e21240170348d9e212800e005800616aa42e019dc027028afa6b6401729d818e034800e06087a21d0842632c8cae2e6841e14288ce019ac669ce9bfa6cf9a8a7009bf67029b120a48072285887e35a81427e091624659212005919a1c48a3a02e80b21f38f222f08bbe2baacce0e98229019ccae32c850a23387420199ade6b89ace6ba887e01c83ae08ac03208a406732c8cae14288ce00c874204f824a6d49caa7109c220ed8066387887e148973a5a991622158d65092ccb232b850a23380321d0806e2be82666d79c4e70b887e08ad73a5a9885620a82c2076c01243f418371a9bfe71e85c2020cafa6b9400f06380d21e887421098cb232b8bb61a581820768006233800e75b85660ce80822ac822a71a9c7a2bb9c6d08ac18e00187a208a887e7089c2e2bb9c2508ac18e0018696159803232b8cb21e888ce08a89de7109c462bb9c4d08ad8861b29545020c69675b856600c8d6e08a9b5a6d19b4221f808108ac4269ce834608a9c2a3bd9c2d08ac0323078c223098c0e21f822a6c9808291f422b21f8032948916246590ae466822a020824a6e8422b71287ca6ed408327784fa621400f32b8cb206380d21e881da23380060608082003869632a8baa2ed8c223099ade6b889866b3851621f89de0849a0e5ce98860ad82b213e962203f80862039af2043816a19caa81076c182063800e1a580d2367a42e6b889866b381da6bd884a16e41db2ec8c1e30381da2ad83763b59af9076c59200c89de2ac9af213e83ae5aa4183063800e1a58cb232b8caa3098c9a8df818290b9ae22619ace25984f6277834ea779af61648032571418306380d23038c1e2b0800e36781da6b9892a6ab9c3a13d8d120039ae6309a37e1a5803217295c606089f24519c85076ccae32c818e03487a22338006309a37e0038caa32681da6b79ae26b38966) (ReplayFast.packedGroup 6 0xb1488d6007866a8d7a396bca80a608b851253540afb909001029c66a2d1815a1f1408f26a90e210f4077021ade232889be3358c6a42589729818082010a7b604e85d201d814e366a8d68cd811680c866a176a396930ad3a12c808e360a411023dd2e004986a7d787623bb9f7a809878686f40874258c6a38a40834258f9e31a8032020aa0617e4083425803293b802631a856e1ca80420668515010c08612184ba31a90960218f9e020af1ea29ade23288042400408331a909638a80860238082174ade2328a60619a89bd020d096023a7b60098d9e0b880a619a8081029e7b636790960238c6a38a808600985160298f5e4b48081029ecf69ed408f02390960a3408f8728c6a4258e2a021a7b60098f9e023909a48389aa329adfa3d185b24008a2e0dd85d24f382b9023cfae56391e65a440874258c6a38a9096bc090963e78c6a09d8b922e3ade232889be1948f4616c900228b83761fb8445020efda26f407738f8e261744043425a60626fa4129548d3e34985d219a85d9009c42e109909631a802638a85d1009c42e109909631a802633f8e2a05b402731a909610b8426009804238a85d501cd38601a943501bdfa27e98af277540673158cd6a478f2e92584e5018ca0600089fd015c05640d90b5015d03607594d600c90824448a06084819a05e8e5a7a4934625780f1008cbaa008809208180237e5802100bcbaa2ed84420ba40232ea8bb6008802e0088baa003a3ce01887a2246805606780320199aea6d49c420eda3ad019ca2a1c140572ea800e8f3802201887a22468056109808e170857a001a3be053806621280da096a4b5019c14e8ef85c2023842634986da15580d9018c0560088baa003a3ce32b8bb22ed8c2230981361cd806602385c2018837e1ff891a349857a2218005019cbaa003a3ce01993ce0084067067891a00c83ca15440570088baa003a3ce01593ce08d406322d85c1015cbaa2ed802f025879e0bd40230189c2e7138baa003a3ce72a80563088c2671e802e001a3be2039bba1f2802209982c5008e3be6ee807271387ca16a84222ea800e8f39caa28586e60088d723c7806621ca9e646890b245290ba01b8e1a1b69b2901ccbb236d8db27359cca362837501bdbba02d800e3088c0e124848e188812273581aa2649cc9019cf1e1f2874a2239cd66ca8db618880b612481124508e1a46489caa79863621d9c9500bdc7a70b9c4e2ea800e8f39caa32c8cae142802e21f88ce00c89e214140632ea800e8f3805632c8cae018a3be00188ce00b806604f8afa3879c6a7089c4221f8746148a3da11240672ea800e8f38065018c0560188071019daea6b99ade21fad31018cc22309880e2ea800e8f38056018806601b87ca0608baa003a3ce6ba8a2a67b40732ea800e8f38cb232b85aa00188ce02e406f6b885a670e406770685a66b740636e985a66b4405701885c2023842632c8cae2ed8c1e30988ce015a3be0538d26014884a21680e1018c5c201886e63968c223039eb63ff80660019c2e0839c7a21f9a2d018c0660019eb62ea800e8f3806e797807272a9c4e6d79c2e7329ac229e834e018887e5894073170857a018406f170ac661ed8715019c5c202384268ef814e4a8888e349884a03640632ea800e8f3ac66246405732c8cae23388c618d888500bc0b271e857e6b940236bf85a673640170168066261400f1de800d004eda6087400f32c8cae0638742003879e00580320208022015802e7009bfe6fd8afa6b685b600188ce21f9a12624844a20a8012477402f0638742003879e0058082008805600c806216d800600b89ee629402f00c84fa13d89ee01b802e7089c2a6a98aee2ac9c2501bdc6a0319aae2bb8ab271b406301889de01c406339398a613e84f60189aea7299ab62ac80ad018caee2be9aee6bc8ab26a3405770e9bfa7109c1600b800616d8afa6b8402f00c8cb232b850a21f88ce6849892112869a4a491dd008c082005802200185ba702818e0039c4e71e89de3088c261e78056203808600c802e735806262984fa3589cc9018c082005802200185ba702818e0039c4e71e89de1e780560218c22309880e19680321ea8c0e3ff8dfaac3aa8a6ca9ac218384f66114023063800e1e780561f0808200583aa00c87aa1d08cb232b850a233806200880a670e40637049bfe6fd9c0a3c7887e172870a6b690b204f91669078521008ccae32c818e003879e14288ce308805600587aa0258a761098c0e01d9c7a17280623ff9c7613e8021018c50a3088c26203808632c8caa2ed806237182d205a80fe01b40c70349c7501dc032025842627780c670b85ca01d9c2a034c4fa62940771428c22309880e0218cb232a8bb60188dc670c82d2388816a03f8075031c9de00c80d1015c082063801600c800e1e78cb232b80c600188ce01585ca71e9c0a7139c2e27780d321f9a11031c08206380160ea8032003879e02585ba71e9c0a7139c2e27780c61629bb9031cbb22ed8c1e303849e))) (q (q (ReplayFast.packedGroup 6 0x8480321018ce60a7805a0269af503ec0f202fa4b503ddd7a0d4a1a903cc002084876e14540ef4049a1100fe9ce13b803d03ad05698440e3417aa9a842401b4278019037cde63129c71036c06a1aa9705034d20633c8cfa10f8c6a4208241019d99e5d38026434806639c9a423de9dbe0af80d243280da2389a1203795522dc9fc20bb8fe2433a60243082027b140df5d3999e03688e26848026434806639c9a42985925248e80d243282be76f8f7a2d987227f087060bb90be9809015036c026434806639c9a4203490ca76f8f7a2d9a2ad019c02643481ba5d380660348b8e2e19a425549a360e88cd631580f205d8de60549e8d019c02643481ba66790ca0199a423de9dbe0388026434974e0af80da430905200990d20278b925179a35036cc6e985925248e8b5e9809a12238879a72099e681ea74e2948e7692640674328026434999e01c8cd631580f201980de68480da483831a420ac2210a933e679995a1bf8e9203a9552120a4e6417a55688540eb667802643480de68499e61bf806603c8c5633581ba5d3821623487069738152955817679840db00990d20368065037c0de019c0f23f0974e59080ee03a80669d4860903bd99e5d39642679a92204080ee68440f33f0999e5d388e268480de59080eaa4880ef21e860903ad74e93d8609037e602036d0c210c9051034d99e5d3a6163d2a3764b680d203780d9034d99e3d2974e0af8bba3f08f7a5d390a605c9fd603482ee5799551038d15259040db3f08bba3de999e3d2974e0af81ba0369a12238879a7ec9c8267982ee810ad1e31b81d1036d99e5d3802643480da69080e267991521899642420a6025798511038c026434999e5d380da690a6168dd92da76fa4c2037d082b4098a5036ccd62ea974e39c8b8e2248511034c06a667804e2389a126909a4618999e693d8dd9031ceb610140bb38f84561289319023c06a420808e554a8a601a817231a9082023955268d80ba2e38cfd02ec06abcd9a42333910628a8b76432a3ee2958e8a490922e4898eee45a408f01a808e1008aa5023c1720858c6a420808e185a4fa810871a9db807e2e581f6049408f01c806abcd9a4202e821605c9082be98ca2329861631a8d1a93ea0421c6a76ebb9808eba3807e2ac885e1608ff6b2e89ad02ec06a420999e0319a3605d8b7e085817231a9a4a185871a06581a643298a617b80ba49390fa18b8251031c2be05c8b8201a81760d28eee376a5020c6a67902ec6c61b2955102dc42610b85d102ccb6658d40af4328b6e1c1408f31ba4de9e68f4e99da0421e9ae7e43840873628466025a695020cbc6287857e8a640770c683d6193a6e9017c38e07a83d5012c65e6924043149892a00e403f1358502749403b00e803e15f85a6850403f78a857a03d403b8539e7215da235006c3ce006870e284401b00f8c163ed8faa3088032009a8a612e801a01786deb118cfe384ac96084881e09e8042012803a1d6808e6338dd205f812e37792fa3bb81f100ee9c217c8039012ec6a3dc89ca3678445010c03212e803e3058cfe2078cf63278fb63ea802601881064188212a298e12b1180761b780ce1d68e4a0828d9e0b6403f00c80260108d260208086a298e12084803e0338d9e06c804900fc042348808612e86de00f84a6084a8a60098e12349808200c80ae367844609b84da63340af0218212a298026384803e017801a0108d2ab0f803202ba78a369889e23b934225a40af0108d2202184ba1b7803e1298212a298026384801a349808200c98ce02c906e3afa8c22e38c9e33f8c122d3826202b40b312e821200c98cea298e120068ca233e827a02bc08e374817e396812d021c086af5408f06c80ed021ca1225e870d012c31e012857a24fa1823f3a185020ec3e00c8082ad989c901dc01a0178981010c042284404b012a28289f8fca89c404b012a32e3f4a315012cfd63f3a311010c0763048c6e3158042af58212033804a020844600c802625e808633e819a23b8c9ea6a826eadf82563d1960a3df82a1021c2761ad404b0208446b0fa56e009906ea448ca24078cfa3dc8276093a9c2a0f4043020804a0104083b0f80321d2907a25e8949012c92a00c404301d8c56b0f8032009804241ba9124078f720da81b9010c02601d8c66264821200c804a0828c6e00c884a00984660258041012c032212807631b8c6608480261b98256396804901dc212b0f8032009a95a33d8cfe018803e328897a41b874a207844601d8b8e1188f463dc836901dc032018897a1ad40430959669009cc6a009804201d808200c856e1ad408301080761bc8076425afda1944077010a7b600990963e78c6a0208086b788c9a3288ca6335a60626f80763d78f664b4830202c93ce1ea80ae4008a6603788ce023a4fa99880b6100844d02dc5164fa875206f8a727c040b304e85d2053a0328cd87ad02bd552029c06a5354077b788ca226f90969818cd6326808602080429ed8f9e31a897201d80ae201acf6) (ReplayFast.packedGroup 6 0x42080266918de6ba6a95a679840280d964231b831a483871a0708c9a23f801e384935100cc0024208026691abae1f6a95a432995a0e78e920c2400b00080260189a460158de6002803a5908c6e0c6809a6798032aeb9502432995a0078e1248689323a4847684780e28484033000806200e964202699e60099a46015955200c90ca354801265691fa00740333128a56007a77e8e7803100ec002018833e01199e62d580020188056aebae9a432803aaca90f5011c00201580622dd8cd20099a46b5092d64b6923a48c8402554abae432ab2a9e18ad26908e924b28046656403b0cc89a200e406301890920008096018806a01597320cc89a2026958e10394d6aebaf62bd983e243280da39d81a6274409b268833231b8d1a00ec03abd9409701a80965d980623e48832015a5a24b692e68dd922a02694d61038676563409b00080563e4abae43280ae295adb203740970008062002890a0158c4a21c8096008868e0074097000800a242806220c806a0158c563358e722d78fea47f86ba4ae8de601180da5c18a96432abae535840e0d7958d011e95a3358c5600989a601186b213a403b0f8803a0f6400b026809601aa6020028c01026c09601a9741025c00202595520029a11025c03e265a4d2021c086024c00259040871008043000974d00fc002684400b26581b621e800a0e49026aeb931e9b5a4f61aba5a6a3a8b02071a8e22a1818a0cb80429e48f46026ac8204e826200f801d020c5161738d96397406301a80265da4057288800268d40470008e724298d522e5403b32c80e900ccdee2e0aa6d007c0024b896bd006ce7231580aa09e8272055400f37f8dfa0d54003000801a052400300082120284003084805602087b200380321458086007895a018803a00086e617a8256bdc86b6396864218795d9007c0821ec800e00c801e00686ee02087b20038032007851600680561098092a2c86b64ac8046453409302087b200380320078516006805610986b607580464dd408702087b200c8516018895e1ad408300c806204680bd000cff60508bf6000406f28c82e5016c00e429404307881dea4f90963b0402f9b9a52a18480e60ab8de294040233cd81a2025401f3969182010a18d000c80a1ed8d8a000802e1cca82e3628466007806e00087ee34d854e20287b600b87323708d3e9668c6a008404315d857a7b640231af86f6362804200887be1fc80861a49e3209a81e6095805a27580b1000c06e202866236284661b587be31c80021af80c60248fa641c8082afd8c2e0cc83161b440831048e5a4618ea2020a2c5024cc72000836a3c68a761d08fc21048e5a0244003000a5923fe8f9a0da40c7396937274881fd024dfaa8b18c8a8a6406f2028662362846600786d61ef912e145858603280c641c80921a28b0e5578b9210481fe248806d031cd8a119801e1459f8a153403f00fa9ce03184e274c40c713c937d02dc08e3cf40974bd974d01de2aa167a095015c032006814a025800ea5680c631aa6de084819a32980b604e85a2111805601d8062091863628d86e23b3a03d01dc01a05280c69b78ca602d805600c819a084844604e800ea56809600c80627cf807618d935e3f8854901dcc06b7387f5015c0320668212003803204e85a211180565c584020fb960e5f4ab920c6807622a40c7031801a052803266e9716670952e421804e239998e01889624f040c700c80c623c80b60339769031c09600c846200c80c6006814a03398ce10eaf7a77c40c7031803202587fe003875e301808a4e840c7003a95a3de40bf0038a1102dc0961188031025c00e00c80b619f80be0258e7e0a6871663982ed02fc01a02f80b63678d963628032205867e348814a024819a03199ba05e8399031c5860318f4a082815e8c640c7bdeadea5da40bf02d8d9e35040b708480b5015c05654c40b7006814a028c032066813a11186b618d8061026c73e1cd85361148051016ce8622885a615e9e3500bcd2a34e8e09005da4a2549809003c03203c801602f893600089fe084800204e801600c884a3498d221ef80be03c87ea059815a1e4800e00b8d261fa816205980320a788ae330897ab2b402f000801a339a36a031401700081ce02f800227f80f2016809a00ba4b6005402f38fa441005c002005822e00c821202894ae00b900e02d8362025805a36288f60b2853e39e844203c809a1f889fe2d6a3ca31b829e3398aba06b40a344b835203d80fd005c03203c809a1f8805a362800227f8212056872602889629428a6e11b8016339829d026c00227f80f2199809a08b803225780fa4d194d503dc35204080f61639cfd040c5921699ced03ec05a00089fe00c809a03c866608b821244b8d8a03e94ae0d480ff4e59cf503ec7e60d8409b92d80f1016c02e00089fe03c80324da805a19994fe08b84aa3498929016c0f200080321d6aaf225894fe08b815a94287ea349846500bd0a23588059005c02e005405b00080fa03c89fe196891e)) (q (ReplayFast.packedGroup 6 0x3ea6e604a811e0068111005c12600a808e01a80320248c6e005831a07792c650189062e4a9f6015401700a806a31b81263e5808e0418016ae19f8e9d780560698a522e4811e01e828100cc12600a80329b583ea0414033023806a00f80ee0e0a4f20d09302015abb24378b2500ac072010803256383fa1038106029abae04580625c1af62011a6d60779732049974203d919e20b908eb5883421ac80562e4828a00a8285018c04200c958e10380a60fe8106aeb81161798062049908e036809a00e8c6a02b973293d833205540af8ff930646d92f2007409b3f081ca0168099018c5e60108032563840e02983fa041abae04580620288026319abb22e4973200e90920368e92b5f97660c18f9231480962e7807e294840a2b1a70a4b9407f3368366302405f2af8aba3788a522f24033010803202983fe041831a017807e034974200880ae049806200980d620980e65cc40af017970601080d25d0890e00c80a6467908e043804201f812e034974200c80a601797061a9847200e908e24380220ff8106206a73e5cc93024c48fa6267a6e694aa376482835a5d98a5e02b8055034c05e5c1804200c80a60ff8106980a4f6bb381265cc81a64238036007407f0179706010803202983fe0418072034a602934aece0498906042811601f8149042c04200c80a60ff810693d97329808126423805e0f49705034c05e5c1804200c80a60ff810631b80725d0890e03480d60c4a4de9e681260b5919e423810a3e984de043c2ce045410b0108126423805e5c1803202983fe0418072016871a0b381ee04540d301797060109742243803202986a60ff81060c68c6e01c810a00e80d201880ea424801e29c921a2df8dea186a0d68329b9a04ca0cd034c05e010803202983fe04180d20168d19042c0260348435017c04200c80a60ff810601c898e5d0801e01780560028126423810a12f973293c93024c1a3764a2a77e00e932693e98f65d9410b010803202983fe041805e0028126423898e5d08916467801e1b0812e008884211c89f600e91f60eea51e9449731017c04200c80a60ff810601c805e12f9731017c04200c80a60ff810626397420c6805e01c890a04889ea06883f24cf81920498f96042a47606981fa7e38115042c52a0c6805e014885e043a9721908109048c042007882a00c80a60ff810626397420c6807203981224958125048cada01040e71f0812e1bfa5ce955a1fd00cc01e03997060108122041814e049a73200e908e24b803231b80721b1812a5cc8f9605480562e4811e23a8116b5f87fa50ea75d054cf9601086c624b8b76ae18dee0458b8e0798b5239dacd504ac12a357401b3358019039c042048810605381269cc803a42386aa00781529b9a52a039811e0ab80562dd8dee1fea502045ad1a5d9415300785e6010892e5cc8a720c3a3fe20a8fed053c1220418042009a2b600e403304881060108072049919e423a73200e80325c18e8e94d930a49192beb41811623a80562dd80bf0bf801d00cc0420488106049a73200e908e4679742244801e00ca6e604780562dd814d00cc0420488126007908e5d0973202f855a00c414f01086c637b87fa0458b8e0798b5239d8f15048cc6e010831aaeb8116054814e04981565c1af62077973250188de048414f0538041055c0425d0890eaeb8116049919e4238bfa015847a2e481a65014153aeb8116010a60293da4d2bb381265cc8906069908e1e5414f9a6806101fc31abb988c294e807e07b414b00e805a46a872e01540cb01a83ee03241334168a91048cb92015410b09f822e029407b39cad3500ac18609c807a91d83f60ca83d60428ca600280f1001c0220b58c6601c831a00183d60528cb204c810e4ab4007008801e01082de0488cce2e782d60b2803e0e08072069802a21781ee029afe2033811605d869e2da8bae0398006094803a43b802634780ee04940070298b6a2b48cda033869e069831a31980e6043934e094858224190ee46b923a34788823a6888a0a59e2629480061fc80e1052e4761a04147029806a04d806a03f80a6bd1805621c802201a82ae0b781220408c3eaea925e48a874e007413b04d80a70298139050c476830413f041804b0fa8091000c0020124017000801503bc00203b40b700080b5019c002019408f000808d004c002004413b000955101cc00201c41370008dd904bc00208c41270009105048c0024bb411b0008cc9045c00243241130008385041c0024304103000a03503fc0022d540fb00084fd03dc0021d94023000802103cc00232540eb00086f1038c00267940df00089b5034c00226b40cf0009959032c00260240c700089b902fc00226c40b3000999d02bebaa44087825f540ab00083be0fa80d1028e6ca5e58009026e8a60154097000811eaa1801e1dfa0e5011c00a26981de2e4abc500ec00243440331aca1a1002c002018974e0008062015800a4208032554803a2fc8f5100ec002018995a015800a00c9552) (ReplayFast.packedGroup 5 0x19f5a00a806a03380022e1801639c82f9005c1a60008a5e004800a001812600a806a37e801e00d80e29da8c9a44f83320c8813d000c02a0098116005abae041806a012802a01a803200f80260458016aeb800a001ad1a00b89062b7800100bc02604580162e39206327805600a806ab468b2630f8b9e00c803eaeb8106004800a0018126337807200b81e6b128d5e2d38e760388a523e5830e180402f01a81022c980562dd80ce3a3802e8aaa2ee0ebafd27ef402f4818c9a0158c6a7d68e3628faa0a8a5a2d68ba83b20318e5a7aa83229b9802e02e818609b806e23540330098116005abae0418b8e0158012001812600a806a21c89462dd83ea024ad1a2c981024818c9e00c80ce0378e8e8b5a2de7d68a3d00cc1e6b128b4e39d8a52bd69306007922637b9169005c02a01a801603380a600981160028012001812604d80feb96898e0388cd200f81760e0814693c930293e910e2c140170298012001812600a806a005a51e8ffa73e038803e93d8135005c0a600181263a380562e08012005402701580060068b6e0498e8a004a3ee48e80174ad80bd004c00602d400b00a806a001805a00280a600485e6006811600581fa1c68085005c02a01a800a04e401300280a600a806a04d802a01a80ce00280a6001805a00a806a023812600e8f8e03f8d1a241838a0528115002c006016802a01a808e00e812600280ce3a38012041abaea29a95a0458ec20158b2663eafb1004c06a0278049002c00600a806a0238016045abae03e400700a806a009800602980120028032a56802a01a80120158b760028106009803a31280060298b260fa809202795e6045811a3b38309004c0060298b92319802600e802a01a8012aeba8a601180a29a6abb2045908203380e20248b263368b663a48f920c18c522e78096017807e2898a522fba8b68dd8de24b6a665004c02a01a80060298026004803342080f9004c006a2980a5001c02a01a813600a806a01c8006038808612f80d5001c00a085802a01a80629808012001af45004c7c20028c6600a806a01980720c683f24cf801e004921a03a8142033401b00a806a033801a00a808e0498016029806a0388b7200c803e03b838293c930a4918041018c02a01a8085010ce8a334a49a2ff837900cc02a01a801602983ee041898e021401b00a806a0338016029801a0328029006c02a01a80ce00580a601c84be021401700a808e2c4806a00580e2bd88106012802a01aaf62))))) (q (ReplayFast.packedGroup 3 0x3b0802a01a8126004847e00f8b663a28002002807214280260298b928aaa2de229a22a0ec9ebe16fa42e8c28076825853a16b8756101800e02c40272d9ac5abd58629008c02a01a800604980120058116006847e00f894e255801f038a4f60414017000800a31a8b860058022009801e8da40273a98a5e079866e195a952020402300580022e1802a01aa65a9e7810632780a9005c0022e180169e7801f327a769005c0022e1800a31a8012001802a01c9f5a005a4ca8da8c9e32a8cb632e8ad61258eba9ae8dfa29880c20bea3c213087d60c98052013802203182a62314017) (ReplayFast.packedGroup 2 0x12001812600a806a0058116006847e00f800202983ee0f4801d000c00604980160458e8a00a806a2d9801a1798ec20008b928aa800a004847e00f83ae0ec80f239c9fbe7af886a0228686793400b0088006005811600685e6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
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
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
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
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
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
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  intro h16 h38 h56 h62 h78 h84 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33766 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z788 16),(zp true [26,41] [16] 1 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1407 u92 92),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z165,(zb 9 2 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1009,(zp true [7,21,26] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1545 u62 62),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,5,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z348,(zb 31 3 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z348⟩,⟨Z1155,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1155,Z1155⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2675 u120 120),(zp false [5,17,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1267,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨(R u38 Z1965 38),(zp false [6,9] [40] 1 0 (by decide)),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u56 Z2858 56),(zp false [6,18,23] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zl 62 0 [63,60,54,46,30] (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z905,(zp true [31,62] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1424,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1424,Z1424⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 18 1 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1089,(zp true [7,26,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1587,(zp true [22,28,31] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 38 2 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z367 16)⟩,⟨Z1179,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1179,Z1179⟩,⟨(R Z1779 u102 102),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z573,(zp true [11,26] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1307,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1307,Z1307⟩,⟨Z2038,(zp false [9,24] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2949,(zp false [6,51,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.sepC 63 (by decide)),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z957,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z957,Z957⟩,⟨Z1472,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1472,Z1472⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z268,(zb 23 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z268⟩,⟨Z1106,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1609,(zp true [25,26,28] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 44 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R Z401 u80 80)⟩,⟨Z1195,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z1859,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨(R u56 Z2793 56),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1323,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1323,Z1323⟩,⟨(R u56 Z2068 56),(zp false [17,30] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2997 u126 126),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 3 0 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z993,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R Z1514 u94 94),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [39,54] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z321,(zb 26 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z321⟩,⟨Z1133,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1133,Z1133⟩,⟨Z1625,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z480,(m.conC 9 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z480⟩,⟨Z1218,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1218,Z1218⟩,⟨Z1887,(zp false [3,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2837 u120 120),(zp false [5,51,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1360,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2173,(zp false [18,57] [40] 1 0 (by decide)),Z2173,Z2173⟩,⟨Z3052,(zp false [9,39,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,bk45.2.2.2.2.1.2,(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R (R u16 Z800 16) u48 48),(zp true [26,62] [32] 0 1 (by decide)),(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R Z1411 u92 92),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z178,(zb 13 2 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),Z178⟩,⟨Z1056,(zp true [7,22,26] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1575,(zp true [22,25,26] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z352,(zb 33 2 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z352⟩,⟨Z1160,(zp true [11,26,31] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [5,18,51] [] 0 0 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 62 5 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1279,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z1996,(zp false [6,23] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2865 56),(zp false [6,18,53] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 62 1 [63,60,30] (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z926,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1429,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk43.2.2.1.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 5 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.1⟩,⟨Z1094,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨Z1591,(zp true [22,28,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z376,(zb 41 0 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z376⟩,⟨Z1183,(zp true [11,38,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1784,(zp true [35,41,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 (R u38 Z2737 38) 56),(zp false [5,23,39] [] 0 0 (by decide)),(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1311,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R Z2046 u111 111),(zp false [9,33] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2970,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2970,Z2970⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z962,(zp true [7,11,21] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1484,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1484,Z1484⟩,⟨bk45.2.1.1.2.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 24 1 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1110,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1110,Z1110⟩,⟨Z1613,(zp true [25,31,35] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 48 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1200,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1200,Z1200⟩,⟨Z1869,(zp false [3,6] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2797 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1327,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1327,Z1327⟩,⟨(R u112 Z2093 112),(zp false [17,54] [40] 1 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 5 1 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z997,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1518,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1518,Z1518⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [51,57] [40] 1 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨Z331,(zb 28 0 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z331⟩,⟨(R Z1143 u94 94),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1630,(zp true [26,28,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z495,(m.conC 2 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z495⟩,⟨Z1222,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp false [5,18] [40] 1 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u56 Z2843 56),(zp false [5,53,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z767,(zp true [22,31] [32] 0 0 (by decide)),Z767,Z767⟩,⟨Z1365,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨Z2178,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2178,Z2178⟩,⟨Z3067,(zp false [9,53,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,bk109.2.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1416,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 15 1 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1067,(zp true [7,22,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1579,(zp true [22,25,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 35 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z356⟩,⟨Z1167,(zp true [11,28,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1286,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z2018,(zp false [6,30] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk49.2.2.2.2.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zu 62 1 [60,58,30] (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨(R Z931 u84 84),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1433,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk107.2.1.2.1.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 2 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1098,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1098,Z1098⟩,⟨Z1601,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1601,Z1601⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z385,(zb 41 4 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z385⟩,⟨Z1187,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1187,Z1187⟩,⟨bk107.1.1.2.2.1.2,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1315,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1315,Z1315⟩,⟨(R u38 Z2050 38),(zp false [9,54] [40] 1 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2982,(zp false [9,18,23] [] 0 0 (by decide)),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z87,(R u112 (zu 63 1 [59,47,31] (by decide)) 112),(zp false [17,53,54] [] 0 0 (by decide)),Z87⟩,⟨(R Z983 u84 84),(zp true [7,11,28] [] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1490,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1490,Z1490⟩,⟨bk109.2.1.1.1.1,(zp false [33,39] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zb 24 5 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨Z1114,(zp true [11,14,31] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1617,(zp true [25,31,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1208 56),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1876,(zp false [3,23] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2828,(zp false [5,30,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z676,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1342,(zp true [14,21,59] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z139,(zb 5 5 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z139⟩,⟨Z1001,(zp true [7,14,22] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1525,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,6] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z335,(zb 29 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z335⟩,⟨(R Z1147 u94 94),(zp true [11,21,22] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1637 16),(zp true [26,31,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2628,(zp false [5,17,18] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z505,(m.conC 8 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z505⟩,⟨Z1241,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1241,Z1241⟩,⟨(R u38 Z1944 38),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 Z2847 56),(zp false [5,57,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1383,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2203,(zp false [20,51] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3075,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1420,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 17 3 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨Z1072,(zp true [7,25,62] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1583,(zp true [22,26,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 37 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z362 16)⟩,⟨Z1175,(zp true [11,28,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u38 Z1744 38),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨bk113.2.2.1.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [54,57,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1302,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1302,Z1302⟩,⟨Z2025,(zp false [9,17] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z936,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1466,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z261,(zb 22 0 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z261⟩,⟨Z1102,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1102,Z1102⟩,⟨Z1605,(zp true [22,41,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z392,(zb 42 3 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z392⟩,⟨Z1191,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1191,Z1191⟩,⟨Z1833,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1833,Z1833⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1319,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1319,Z1319⟩,⟨(R u56 Z2059 56),(zp false [17,20] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2993 u126 126),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(m.conC 3 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.1⟩,⟨Z988,(zp true [7,11,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1507,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 26 1 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z310⟩,⟨Z1125,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1621,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1621,Z1621⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,54,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z471,(m.conC 3 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z471⟩,⟨Z1212,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1212,Z1212⟩,⟨Z1882,(zp false [3,30] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2833,(zp false [5,33,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [14,22,28] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [18,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z161,(zb 7 1 (by decide)),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z161⟩,⟨Z1005,(zp true [7,14,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1536,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z343,(m.conC 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z343⟩,⟨Z1151,(zp true [11,21,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1643,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1643,Z1643⟩,⟨Z2648,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z509,(m.conC 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z509⟩,⟨(R (R Z1252 u84 84) u120 120),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u38 Z1956 38),(zp false [5,51] [40] 1 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2852 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z780 16),(zp true [25,59] [16] 1 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1398,(zp true [14,28,41] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,63] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3099,(zp false [17,18,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92),(zp false [17,20,30] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u16 Z789 16),(zp true [26,41] [32] 0 1 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [23,39] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z172,(zb 11 1 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z172⟩,⟨Z1014,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1014,Z1014⟩,⟨Z1572,(zp true [21,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z349,(zb 31 4 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z349⟩,⟨Z1156,(zp true [11,25,31] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [28,31,35] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2676 u84 84) u120 120),(zp false [5,18,23] [] 0 0 (by decide)),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1275,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨(R u38 Z1966 38),(zp false [6,17] [40] 1 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2859 56),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zl 62 0 [63,58,54,46,30] (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z906,(zp true [35,41] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1425,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1425,Z1425⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 18 2 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1090,(zp true [7,28,31] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1588,(zp true [22,28,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 38 3 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R u16 Z368 16)⟩,⟨Z1180,(zp true [11,31,62] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R Z1780 u102 102),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,28] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1308,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2041,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2960,(zp false [6,53,57] [] 0 0 (by decide)),Z2960,Z2960⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u56 (zu 63 0 [62,59,55] (by decide)) 56),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z958,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1473,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1473,Z1473⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z276,(zb 23 1 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),Z276⟩,⟨Z1107,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1610,(zp true [25,26,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z403 u80 80),(zb 44 4 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R Z403 u80 80)⟩,⟨Z1196,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z1862,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1862,Z1862⟩,⟨(R u56 Z2794 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1324,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1324,Z1324⟩,⟨(R u112 Z2080 112),(zp false [17,39] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2998 u126 126),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 3 2 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z994,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R Z1515 u94 94),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,(zp false [39,57] [40] 1 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z328,(zb 27 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z328⟩,⟨Z1134,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1134,Z1134⟩,⟨Z1626,(zp true [26,28,31] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z485,(zb 55 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z485⟩,⟨(R u56 Z1219 56),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1888,(zp false [3,54] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2838 u120 120),(zp false [5,51,54] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [22,26] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1361,(zp true [14,25,26] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2175,(zp false [20,23] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3056,(zp false [9,51,54] [] 0 0 (by decide)),Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),bk45.2.2.1.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,31] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1412,(zp true [14,35,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z180,(zb 14 2 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),Z180⟩,⟨Z1063,(zp true [7,22,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1576,(zp true [22,25,28] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z353,(zb 33 3 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z353⟩,⟨Z1161,(zp true [11,26,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2680 u84 84) u120 120),(zp false [5,18,53] [] 0 0 (by decide)),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1281,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1281,Z1281⟩,⟨Z2006,(zp false [6,24] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2866 56),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 62 1 [63,58,54] (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨Z927,(zp true [35,62] [32] 0 1 (by decide)),Z927,Z927⟩,⟨Z1430,(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),Z1430,Z1430⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 19 3 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.2.1⟩,⟨Z1095,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1592,(zp true [22,31,38] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z380,(zb 41 1 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z380⟩,⟨Z1184,(zp true [11,38,59] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 (R u38 Z2746 38) 56),(zp false [5,23,51] [] 0 0 (by decide)),(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z589,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨Z1312,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨(R Z2047 u111 111),(zp false [9,39] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2972 u62 62),(zp false [9,17,53] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u112 (zu 63 1 [62,59,47] (by decide)) 112),(zp false [17,39,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z979,(zp true [7,11,22] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1487,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1487,Z1487⟩,⟨(R u45 Z2312 45),(zp false [30,53] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u102 102),(zb 24 2 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R Z296 u102 102)⟩,⟨Z1111,(zp true [11,14,21] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1614,(zp true [25,31,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 48 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.2.2.2.1.2.1⟩,⟨Z1201,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z1870,(zp false [3,9] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2807,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1328,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1328,Z1328⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 5 2 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z998,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z998,Z998⟩,⟨Z1520,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1520,Z1520⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [53,54] [40] 1 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨Z332,(zb 28 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z332⟩,⟨Z1144,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1144,Z1144⟩,⟨(R u16 Z1631 16),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z499,(zb 59 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z499⟩,⟨Z1229,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1229,Z1229⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2844 56),(zp false [5,53,57] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [22,35] [16] 1 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1371,(zp true [14,26,28] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2199,(zp false [20,30] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z3070,(zp false [9,57,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,bk109.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1417,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1417,Z1417⟩,⟨bk107.1.2.2.1.1,(zp false [24,39] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 17 0 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Z190 u84 84)⟩,⟨Z1068,(zp true [7,25,26] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1580,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1580,Z1580⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 35 2 (by decide)),(zp false [24,33,63] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1170,(zp true [11,28,35] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1731,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨bk113.2.2.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,59] [16] 1 0 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1287,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2020,(zp false [6,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 62 1 [60,54,30] (by decide)),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨(R Z932 u84 84),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1434,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1434,Z1434⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [29,30] [46] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 3 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨Z1099,(zp true [7,59,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1602,(zp true [22,38,41] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.1.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z386,(zb 42 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z386⟩,⟨Z1188,(zp true [11,41,62] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [5,24,63] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1316,Z1316⟩,⟨(R u56 (R u38 Z2052 38) 56),(zp false [9,57] [40] 1 0 (by decide)),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z2987,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z88,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u126 126),(zp false [17,53,57] [] 0 0 (by decide)),Z88⟩,⟨(R Z984 u84 84),(zp true [7,11,31] [] 0 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1503,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1503,Z1503⟩,⟨bk109.1.2.2.1.2,(zp false [33,51] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z300,(zb 25 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z300⟩,⟨Z1115,(zp true [11,14,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1618,(zp true [25,35,59] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2574,(zp false [3,51,53] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 48 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.2.1⟩,⟨Z1209,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1209,Z1209⟩,⟨Z1879,(zp false [3,24] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2829,(zp false [5,30,53] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z677,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z677,Z677⟩,⟨Z1343,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z141,(zb 6 0 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z141⟩,⟨Z1002,(zp true [7,14,26] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1527,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1527,Z1527⟩,⟨(R u112 Z2475 112),(zp false [3,5,17] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,(zb 29 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z336⟩,⟨Z1148,(zp true [11,21,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u16 Z1639 16),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u56 Z2645 56),(zp false [5,17,20] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z506 u78 78),(zb 59 3 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),(R Z506 u78 78)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u38 Z1946 38),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u56 Z2849 56),(zp false [6,17,18] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1384,(zp true [14,26,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2204,(zp false [20,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3077,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.sepC 62 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z883,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1421,(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [24,63] [40] 1 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z194,(zb 17 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z194⟩,⟨Z1076,(zp true [7,26,28] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1584,(zp true [22,26,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z363,(zb 37 3 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z363⟩,⟨Z1176,(zp true [11,31,38] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R u38 Z1749 38),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨bk113.2.2.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1304,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2028,(zp false [9,18] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z941,(zp true [59,62] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1467,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R u38 Z262 38),(zb 22 3 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R u38 Z262 38)⟩,⟨Z1103,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1606,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1606,Z1606⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z395,(zb 42 4 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z395⟩,⟨Z1192,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1192,Z1192⟩,⟨Z1837,(zp true [38,59,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2787,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1320,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1320,Z1320⟩,⟨(R u56 (R u38 Z2061 38) 56),(zp false [17,24] [40] 1 0 (by decide)),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z2994 u126 126),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 0 4 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z990,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1509,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z315,(zb 26 2 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z315⟩,⟨Z1127,(zp true [11,14,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1622,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1622,Z1622⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z472,(zb 55 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z472⟩,⟨(R u56 Z1214 56),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1884,(zp false [3,33] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2834 u120 120),(zp false [5,33,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z688,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),Z688,Z688⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [14,22,31] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z162,(zb 7 3 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z162⟩,⟨Z1006,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z1006,Z1006⟩,⟨Z1540,(zp true [21,35,62] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z344,(zb 31 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z344⟩,⟨Z1152,(zp true [11,22,25] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1647,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1647,Z1647⟩,⟨Z2652,(zp false [5,17,39] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 7 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),(R Z510 u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u38 Z1959 38),(zp false [5,53] [40] 1 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2853 56),(zp false [6,17,30] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [25,59] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1399,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨bk43.2.1.1.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3100 u92 92),(zp false [17,18,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.sepC 60 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u16 Z791 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),(zp false [23,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z174,(zb 11 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z174⟩,⟨Z1042,(zp true [7,21,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1573,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1573,Z1573⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z350,(zb 31 5 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z350⟩,⟨Z1157,(zp true [11,25,59] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,31,38] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 62 3 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk43.1.1.2.1.2.1⟩,⟨Z1276,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨(R u38 Z1967 38),(zp false [6,18] [40] 1 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2862 56),(zp false [6,18,30] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zl 62 0 [60,58,54,46,30] (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z907,(zp true [35,59] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1426,(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),Z1426,Z1426⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 3 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1091,(zp true [7,28,59] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1589,(zp true [22,28,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z369,(zb 38 4 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z369⟩,⟨Z1181,(zp true [11,35,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1781,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨Z2731,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,31] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1309,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨(R Z2043 u111 111),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2962,(zp false [9,17,24] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zu 63 0 [62,59,31] (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z959,(zp true [7,11,14] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1475,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1475,Z1475⟩,⟨bk45.1.2.2.1.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z285,(zb 23 4 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z285⟩,⟨Z1108,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1611,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1611,Z1611⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z404 u80 80),(m.conC 4 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R Z404 u80 80)⟩,⟨Z1197,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z1863,(zp false [23] [40,46] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2795 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1325,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1325,Z1325⟩,⟨Z2082,(zp false [17,51] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2999,(zp false [9,24,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 3 4 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z995,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R Z1516 u94 94),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp false [51,53] [40] 1 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨Z329,(zb 27 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z329⟩,⟨Z1140,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1140,Z1140⟩,⟨Z1627,(zp true [26,28,35] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z488,(zb 57 2 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z488⟩,⟨(R u56 Z1220 56),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1889,(zp false [3,57] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2841 56),(zp false [5,51,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z750,(zp true [22,26] [32] 0 0 (by decide)),Z750,Z750⟩,⟨Z1362,(zp true [14,25,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2176,(zp false [20,24] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3063,(zp false [9,53,54] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,bk45.2.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [28,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1414,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z182,(zb 14 3 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),Z182⟩,⟨Z1064,(zp true [7,22,59] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1577,(zp true [22,25,31] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z354,(zb 33 5 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z354⟩,⟨Z1164,(zp true [11,26,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2681,(zp false [5,18,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [51,54,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1283,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z2009,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2009,Z2009⟩,⟨Z2893,(zp false [6,20,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zu 62 1 [63,58,30] (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z929,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z929,Z929⟩,⟨Z1431,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1096,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1599,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1599,Z1599⟩,⟨(R u113 Z2521 113),(zp false [3,18,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z382,(zb 41 2 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z382⟩,⟨Z1185,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1185,Z1185⟩,⟨bk43.1.1.2.2.1.2,(zp true [35,41,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 (R u38 Z2750 38) 56),(zp false [5,23,53] [] 0 0 (by decide)),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z593,(zp true [11,62] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1313,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨(R Z2048 u111 111),(zp false [9,51] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2975,(zp false [9,17,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 63 1 [62,59,31] (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z980,(zp true [7,11,25] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1488,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zb 24 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R (R Z297 u78 78) u102 102)⟩,⟨Z1112,(zp true [11,14,25] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1615,(zp true [25,31,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 48 2 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1206,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1206,Z1206⟩,⟨Z1873,(zp false [3,18] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2813,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2813,Z2813⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1330,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1330,Z1330⟩,⟨Z2102,(zp false [18,23] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 5 3 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z999,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1521,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [53,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z333,(zb 28 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z333⟩,⟨(R Z1145 u94 94),(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u16 Z1633 16),(zp true [26,28,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z500,(zb 59 1 (by decide)),(zp false [30,33,54] [] 0 0 (by decide)),Z500⟩,⟨Z1230,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,23] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2845 56),(zp false [5,53,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [22,41] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1381,(zp true [14,26,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2201,(zp false [20,33] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3073,(zp false [17,18,20] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk109.2.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1418,(zp true [14,59,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 17 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z191 u84 84)⟩,⟨Z1070,(zp true [7,25,59] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1581,(zp true [22,26,28] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z359,(zb 35 3 (by decide)),(zp false [24,39,54] [] 0 0 (by decide)),Z359⟩,⟨Z1172,(zp true [11,28,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R u38 Z1742 38),(zp true [28,41,62] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,59] [32] 0 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1292,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2021,(zp false [6,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zu 62 1 [58,54,30] (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨(R Z933 u84 84),(zp true [41,62] [32] 0 1 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1435,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1435,Z1435⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩⟩,⟨⟨Z244,(zb 20 4 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z244⟩,⟨Z1100,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1603,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1603,Z1603⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z389,(zb 42 1 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z389⟩,⟨Z1189,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1189,Z1189⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1317,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1317,Z1317⟩,⟨(R u38 Z2053 38),(zp false [9,63] [40] 1 0 (by decide)),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2988,(zp false [9,18,63] [] 0 0 (by decide)),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 0 2 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R Z985 u84 84),(zp true [7,11,59] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1504,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1504,Z1504⟩,⟨bk109.1.2.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z308,(zb 25 4 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z308⟩,⟨Z1122,(zp true [11,14,38] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1619,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1619,Z1619⟩,⟨Z2575,(zp false [3,51,63] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z455,(zb 51 5 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z455⟩,⟨(R u56 Z1210 56),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1880,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1880,Z1880⟩,⟨Z2830,(zp false [5,33,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1353,(zp true [14,21,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z159,(zb 6 4 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z159⟩,⟨Z1003,(zp true [7,14,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1531,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨(R u112 Z2478 112),(zp false [3,5,18] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z340,(zb 29 3 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z340⟩,⟨Z1149,(zp true [11,21,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u16 Z1641 16),(zp true [26,31,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u56 Z2646 56),(zp false [5,17,23] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z507 u78 78),(zb 59 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z507 u78 78)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u38 Z1949 38),(zp false [5,33] [40] 1 0 (by decide)),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u56 Z2850 56),(zp false [6,17,20] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z778 16),(zp true [22,62] [16] 1 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1385,(zp true [14,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2205,(zp false [20,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z3078,(zp false [17,18,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zl 62 0 [63,60,58,54,46] (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z894,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),Z894,Z894⟩,⟨Z1422,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨Z2242,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z2242,Z2242⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 17 5 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1077,(zp true [7,26,59] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1585,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1585,Z1585⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 38 0 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z364 16)⟩,⟨Z1177,(zp true [11,31,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1755,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z559,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1305,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z2029,(zp false [9,20] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2942,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z945,(zp true [59,62] [32] 0 1 (by decide)),Z945,Z945⟩,⟨Z1468,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1468,Z1468⟩,⟨bk107.2.2.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨(R u38 Z263 38),(zb 22 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R u38 Z263 38)⟩,⟨Z1104,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1607,(zp true [22,59,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z398,(zb 44 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z398⟩,⟨Z1193,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1853,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1853,Z1853⟩,⟨(R u56 Z2790 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z618,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1321,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1321,Z1321⟩,⟨(R u38 Z2062 38),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z2995 u126 126),(zp false [9,23,51] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 5 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨Z991,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z991,Z991⟩,⟨Z1510,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1510,Z1510⟩,⟨bk109.1.2.1.1.2,(zp false [39,51] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z318,(zb 26 3 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z318⟩,⟨Z1128,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z1128,Z1128⟩,⟨Z1623,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1623,Z1623⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,6,18] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z475,(zb 55 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z475⟩,⟨(R u56 Z1216 56),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1885,(zp false [3,39] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2835 u120 120),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z696,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z696,Z696⟩,⟨(R Z1358 u94 94),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2155,(zp false [18,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z163,(zb 7 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z163⟩,⟨Z1007,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z1007,Z1007⟩,⟨(R Z1541 u62 62),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [3,5,51] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z346,(zb 31 1 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),Z346⟩,⟨Z1153,(zp true [11,22,41] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1660,(zp true [26,41,62] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2662,(zp false [5,17,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z511 u78 78),(zb 62 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),(R Z511 u78 78)⟩,⟨Z1254,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨(R u38 Z1962 38),(zp false [5,54] [40] 1 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2855 56),(zp false [6,17,51] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,(zp true [14,28,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3101 u92 92),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk45.2.2.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u16 Z794 16),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1410 u92 92),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z176,(zb 13 1 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),Z176⟩,⟨Z1044,(zp true [7,22,25] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1574,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1574,Z1574⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z351,(m.conC 11 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z351⟩,⟨Z1158,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1158,Z1158⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [28,31,41] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2678 u84 84),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 4 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1278,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R u38 Z1969 38),(zp false [6,20] [40] 1 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2864 56),(zp false [6,18,33] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 62 1 [63,60,54] (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z908,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z908,Z908⟩,⟨Z1428,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 4 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.2.2⟩,⟨Z1093,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1093,Z1093⟩,⟨Z1590,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1590,Z1590⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 38 5 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u16 Z370 16)⟩,⟨Z1182,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1182,Z1182⟩,⟨(R Z1782 u102 102),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2734,(zp false [5,23,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z579,(zp true [11,41] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1310,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1310,Z1310⟩,⟨(R Z2044 u111 111),(zp false [9,30] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2968 u62 62),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z960,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z960,Z960⟩,⟨Z1477,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(zp false [30,51] [40] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 24 0 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1109,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1109,Z1109⟩,⟨Z1612,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1612,Z1612⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z405 u80 80),(m.conC 10 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z405 u80 80)⟩,⟨Z1198,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨Z1867,(zp false [3,5] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2796 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1326,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨(R u112 Z2084 112),(zp false [17,53] [40] 1 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,24,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 5 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z996,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R Z1517 u94 94),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.2.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z330,(zb 27 3 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z330⟩,⟨(R Z1142 u94 94),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1628 16),(zp true [26,28,41] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z489,(zb 57 3 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z489⟩,⟨(R u56 Z1221 56),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1890,(zp false [5,9] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2842 56),(zp false [5,51,63] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z764,(zp true [22,28] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1364,(zp true [14,25,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2177,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2177,Z2177⟩,⟨Z3065,(zp false [9,53,57] [] 0 0 (by decide)),Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,bk109.2.2.2.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1415,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1415,Z1415⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z185,(zb 14 4 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z185⟩,⟨Z1065,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1065,Z1065⟩,⟨Z1578,(zp true [22,25,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z355 16),(zb 35 0 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u16 Z355 16)⟩,⟨Z1165,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,18,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,28] [32] 0 1 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1284,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2017,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 62 1 [63,54,30] (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨(R Z930 u84 84),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1432,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨Z1097,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1600,(zp true [22,31,62] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2522,(zp false [3,18,63] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z383,(zb 41 3 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z383⟩,⟨Z1186,(zp true [11,41,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(zp false [5,23,57] [] 0 0 (by decide)),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z606,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z606,Z606⟩,⟨Z1314,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2049,(zp false [9,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2976,(zp false [9,17,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),(zp false [17,51,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z981,(zp true [7,11,26] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1489,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1489,Z1489⟩,⟨bk109.1.2.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 24 4 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1113,(zp true [11,14,26] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1616,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1616,Z1616⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 48 3 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨Z1207,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1207,Z1207⟩,⟨Z1875,(zp false [3,20] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2827,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [14,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1341,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1341,Z1341⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,24] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 5 4 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1000,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1000,Z1000⟩,⟨Z1522,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [57,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z334,(zb 29 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z334⟩,⟨(R Z1146 u94 94),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1636,(zp true [26,31,38] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2626,(zp false [5,9,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z501,(zb 59 2 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z501⟩,⟨Z1235,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1235,Z1235⟩,⟨(R Z1939 u102 102),(zp false [5,24] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2846 56),(zp false [5,54,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [22,59] [16] 1 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1382,(zp true [14,26,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2202,(zp false [20,39] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z3074,(zp false [17,18,23] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk109.2.2.1.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,38] [32] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1419,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 17 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1071,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1071,Z1071⟩,⟨Z1582,(zp true [22,26,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 37 0 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z361 16)⟩,⟨Z1173,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1173,Z1173⟩,⟨(R u38 Z1743 38),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,61] [16] 0 0 (by decide)) u62 62) u126 126),(zp false [53,57,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1301,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2022,(zp false [6,54] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z934,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨Z1439,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1439,Z1439⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩⟩,⟨⟨Z247,(zb 20 5 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z247⟩,⟨Z1101,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1604,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1604,Z1604⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z391,(zb 42 2 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z391⟩,⟨Z1190,(zp true [11,59,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1318,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨(R u56 Z2055 56),(zp false [17,18] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2992,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 2 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z986 u84 84),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1506,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1506,Z1506⟩,⟨bk109.1.2.2.1.1,(zp false [33,54] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z309,(zb 26 0 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z309⟩,⟨Z1124,(zp true [11,14,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1620,(zp true [25,38,59] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z459,(zb 54 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z459⟩,⟨(R u56 Z1211 56),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1881,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2831,(zp false [5,33,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z160,(zb 7 0 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z160⟩,⟨Z1004,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨Z1533,(zp true [21,35,59] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [3,5,23] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z341,(zb 29 4 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),Z341⟩,⟨Z1150,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1150,Z1150⟩,⟨(R u16 Z1642 16),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2647 56),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z508 u78 78),(m.conC 0 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),(R Z508 u78 78)⟩,⟨(R Z1251 u120 120),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u38 Z1955 38),(zp false [5,39] [40] 1 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2851 56),(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z779 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1397,(zp true [14,28,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2206,(zp false [20,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3089,(zp false [17,18,53] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zl 62 0 [63,60,58,46,30] (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z904,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z904,Z904⟩,⟨Z1423,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 18 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1082,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1082,Z1082⟩,⟨Z1586,(zp true [22,26,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z365,(zb 38 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z365⟩,⟨Z1178,(zp true [11,31,59] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R Z1778 u102 102),(zp true [31,38,62] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z565,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z565,Z565⟩,⟨Z1306,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2032,(zp false [9,23] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2946,(zp false [6,39,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z954,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z954,Z954⟩,⟨Z1471,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1471,Z1471⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R u38 Z267 38),(zb 22 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R u38 Z267 38)⟩,⟨Z1105,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1608,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1608,Z1608⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z400 u80 80),(zb 44 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z400 u80 80)⟩,⟨Z1194,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1858,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1858,Z1858⟩,⟨(R u56 Z2791 56),(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1322,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1322,Z1322⟩,⟨(R u56 (R u38 Z2065 38) 56),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z2996,(zp false [9,23,53] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z992,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R Z1513 u94 94),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z320,(zb 26 4 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z320⟩,⟨Z1131,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1131,Z1131⟩,⟨Z1624,(zp true [25,59,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z478,(zb 55 3 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z478⟩,⟨(R u56 Z1217 56),(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1886,(zp false [3,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2836 u120 120),(zp false [5,39,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z724,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [14,22,41] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2170,(zp false [18,54] [40] 1 0 (by decide)),Z2170,Z2170⟩,⟨Z3047,(zp false [9,39,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z164,(zb 9 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z164⟩,⟨Z1008,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1008,Z1008⟩,⟨(R Z1544 u62 62),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [3,5,53] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z347,(zb 31 2 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z347⟩,⟨Z1154,(zp true [11,22,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨Z2668,(zp false [5,17,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z512,(m.conC 6 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),Z512⟩,⟨Z1255,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨(R u38 Z1964 38),(zp false [5,57] [40] 1 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2856 56),(zp false [6,17,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1404,(zp true [14,31,35] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
