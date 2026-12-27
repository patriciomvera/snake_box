import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 6493992582353198022670) (lf 57349)) (node (lf 2080612379) (lf 954870335600754742) (lf 2080612379) (lf 2080612379)) (node (lf 12886392984) (lf 7527136360068471586846) (lf 12886392984) (lf 12886392984)) (node (lf 1777875) (lf 950350790370050062) (lf 1777875) (lf 1777875))) (node (node (lf 13745036271621) (lf 3522841) (lf 846766900637040676) (lf 13745036271621)) (node (lf 1368103) (lf 927820693310242832) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 113257751363624) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 950367284521107492) (lf 6241755165) (lf 6241755165))) (node (node (lf 81605370723237347941498886) (lf 3522881) (lf 8560081975002093977638) (lf 81605370723237347941498886)) (node (lf 1062952877562298508) (lf 810731499300388888) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 128107668906181) (lf 8264979114614571089974) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 122608163471420) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 3482023) (lf 1044942872669356094) (lf 12013756563)) (node (lf 102816619602099) (lf 12214255644) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 1144026463994839116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 7674611221371986198536) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 7674692289463813898254) (lf 1597575)) (node (lf 10478164998020038557708) (lf 900825489529700416) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 102816351084699) (lf 10604183582) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 1098994317085540366) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379382255801213173892) (lf 3260709) (lf 103364830937148) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 9664004112) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 819750797746552878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 116009617309734) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581174410) (lf 3440973) (lf 8707908129171172032550) (lf 7600842271574581174410)) (node (lf 34637770743823) (lf 105563317338136) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772262603) (lf 139650191573046) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 130856849883198) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 13690830876) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632368042000) (lf 950337595827666952) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144045712428351662) (lf 1044909887320473608) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 106113677910161) (lf 14228414548) (lf 106113677910161) (lf 106113677910161)) (node (lf 1423171021246464028) (lf 98964099989544) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1008925627771322520) (lf 1044951121959649300) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 10403045515) (lf 3211569) (lf 8560036937906308562980) (lf 10403045515)) (node (lf 90068884532267569981440010) (lf 837748703581650960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7822338331541218279556) (lf 116559910174766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 950362886877184042) (lf 942147) (lf 942147))) (node (node (lf 10035389090457605750792) (lf 3359063) (lf 8560090987698906873904) (lf 10035389090457605750792)) (node (lf 131403384971431) (lf 139648178307096) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 139650460008506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249672) (lf 8559919828922833928200) (lf 15638249672) (lf 15638249672))) (node (node (lf 3691192343) (lf 123158389325852) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 918821190502776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 122604673810440) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662549) (lf 747685508469276684) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 8560081965106489327636) (lf 4764852231)) (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 927847081589604392) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 122609506451536) (lf 1810587) (lf 1810587))) (node (node (lf 9731940491) (lf 3391803) (lf 7674692301558441803812) (lf 9731940491)) (node (lf 15906349227) (lf 1143993478646005776) (lf 15906349227) (lf 15906349227)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1004400585250062384) (lf 7315726437) (lf 7315726437))) (node (node (lf 114909770817677) (lf 3539297) (lf 1062947375842574386) (lf 114909770817677)) (node (lf 1369129474381430800) (lf 109955994943516) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 61028331806795) (lf 112163608428616) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 87970057535496) (lf 15772246187) (lf 15772246187))) (node (node (lf 1261056275853262856) (lf 1597480) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512780695877238806) (lf 98966650126366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 950352989259120652) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280365750) (lf 8560081960708442816524) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 155655) (lf 16443613405) (lf 6494001589552452780046) (lf 155655)) (node (lf 3959676955) (lf 12214362166) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 9371810767442782191646) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 1004399483456716814) (lf 1777815) (lf 1777815))) (node (node (lf 40134926082057) (lf 3473693) (lf 801732003874881574) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 711647908646338576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575921) (lf 15033172008) (lf 4362575921) (lf 4362575921)) (node (lf 14832804045) (lf 1044957720103157796) (lf 14832804045) (lf 14832804045))) (node (node (lf 96216999387271) (lf 3227973) (lf 8707664934791293583398) (lf 96216999387271)) (node (lf 34637904994347) (lf 7527055291976643887128) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 7379562420672666271798) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1044951124644003900) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3309941) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816619585683) (lf 102262634922012) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 139651802185806) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538181550126) (lf 7674638242969750470664) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 1335443) (lf 140204243271902) (lf 1062927584633274382) (lf 1335443)) (node (lf 10551960982613777399822) (lf 12885450816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126003273486450842) (lf 819750793317302312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510288969) (lf 1004392886789505044) (lf 6510288969) (lf 6510288969))) (node (node (lf 900803498022609028) (lf 3211559) (lf 1098981673909780540) (lf 900803498022609028)) (node (lf 57727649128487) (lf 7379481334988652527632) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412128261) (lf 837765196256067630) (lf 46734412128261) (lf 46734412128261)) (node (lf 8302034753247350751392) (lf 1004417077253636134) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9346855575561) (lf 3408207) (lf 801734196321468458) (lf 9346855575561)) (node (lf 61027123585063) (lf 900803496411463704) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 105565599039546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1099000917779185732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 9663963152) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299813) (lf 15033171996) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085573321) (lf 87970057707528) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 8707800026287440527368) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 6936723450620822208532) (lf 13221568645)) (node (lf 123705863905425) (lf 15033720928) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685107381) (lf 12214255656) (lf 12685107381) (lf 12685107381)) (node (lf 761883) (lf 1071972719723921428) (lf 761883) (lf 761883))) (node (node (lf 13624500363) (lf 3195187) (lf 6567833613938326896676) (lf 13624500363)) (node (lf 12550758539) (lf 7527172381168909221904) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 139649654702126) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 950367284923760682) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 3359067) (lf 8560136023695180660784) (lf 97316511015053)) (node (lf 1071953480082866342) (lf 819741997224149020) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130306155323589) (lf 900825486644019264) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 6493893499862860808200) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 6641611579735509680158) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 16443416757) (lf 6567779557548658819084) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 801722101693562900) (lf 9597689991)) (node (lf 1466531) (lf 684626310882066448) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 1144019866924613672) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 130852622024787) (lf 2056403) (lf 2056403))) (node (node (lf 13758505101) (lf 3195197) (lf 882795691482005540) (lf 13758505101)) (node (lf 15906250917) (lf 819738698689249304) (lf 15906250917) (lf 15906250917)) (node (lf 57729259970569) (lf 112162266251316) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 950367285326413872) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559497) (lf 3309929) (lf 1044938474622795836) (lf 114910844559497)) (node (lf 106114751783057) (lf 8053391388) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929465414) (lf 116561655005256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639370194860933196) (lf 6493992579054663139336) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10805780631) (lf 13087653934) (lf 10805780631) (lf 10805780631)) (node (lf 12282388631) (lf 7084369466302363254814) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 950362884863918092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833451) (lf 7674692288364302270476) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1106053) (lf 137455329968316) (lf 6936741461720796839950) (lf 1106053)) (node (lf 12550627475) (lf 900827140340645946) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 918821193455861790) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 116008006696974) (lf 1827015) (lf 1827015))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 1044926383753330726) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 9371657637358869921808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953460897) (lf 17046683688) (lf 12953460897) (lf 12953460897)) (node (lf 794719) (lf 1071979317867429924) (lf 794719) (lf 794719))) (node (node (lf 96217938911371) (lf 3211591) (lf 8560136018197622521894) (lf 96217938911371)) (node (lf 26941189316623) (lf 98966247473176) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 8265060179407863906358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1071972722408276028) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273753084066) (lf 1008911876090232860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523123217) (lf 14228062292) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 8560090965708674318344) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 872488965) (lf 8523620417) (lf 747685509006147604) (lf 872488965)) (node (lf 8191075032088930599054) (lf 1008916280780783688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 927837185984806952) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1004396185324437524) (lf 5973286937) (lf 5973286937))) (node (node (lf 5033271307) (lf 3162411) (lf 1044949473497514064) (lf 5033271307)) (node (lf 57727112224777) (lf 8264952072126085890064) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 105564793733166) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1062972118746890278) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3244369) (lf 846770192595255338) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 113259898847256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 918836586618650682) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004648) (lf 1099005866588143720) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 954862087250813074) (lf 1144021517400522768) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363716799950764785684) (lf 17046683676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 950350789967396872) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 6936615359831718608908) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 8707610881700160389140) (lf 11074183301)) (node (lf 1008894837821472912) (lf 123158389522528) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559221) (lf 900822184887795752) (lf 12953559221) (lf 12953559221)) (node (lf 1007691) (lf 122606687879206) (lf 1007691) (lf 1007691))) (node (node (lf 42332338626571) (lf 3424565) (lf 8560081973902582349860) (lf 42332338626571)) (node (lf 11879669925) (lf 9371864802941729341456) (lf 11879669925) (lf 11879669925)) (node (lf 15503794375) (lf 100067638165556) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 1044951123436044330) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3539291) (lf 936845484885524528) (lf 114908697059465)) (node (lf 1450033) (lf 954849988058529820) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 9371873836529263165504) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 8781289765007005958152) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 107214061027368) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1062972116733624328) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 8560136008302017871892) (lf 10134610055)) (node (lf 10773348927599102173218) (lf 684626316250775568) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 34638576082975) (lf 13422362664) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 950352990869733412) (lf 2056347) (lf 2056347))) (node (node (lf 25839664226315) (lf 3326269) (lf 6567806593440074252326) (lf 25839664226315)) (node (lf 12684927117) (lf 711652306692849688) (lf 12684927117) (lf 12684927117)) (node (lf 99135754527527676485877768) (lf 123157382692916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1071979318672736304) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3244397) (lf 7674728343549600366652) (lf 1543675923)) (node (lf 32439284441139) (lf 927837185984806940) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644899552838074382) (lf 1144024264971583560) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941739) (lf 6494001586253917896712) (lf 1941739) (lf 1941739))) (node (node (lf 10268876937) (lf 878301994975412276) (lf 10268876937) (lf 10268876937)) (node (lf 1107986125593821334) (lf 819742001653530654) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 1004410478438940684) (lf 974937) (lf 974937)) (node (lf 2089211) (lf 9002857861673805905932) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 134156258083004) (lf 7674638246268285353998) (lf 1597573)) (node (lf 10478020865789331144716) (lf 12483584058) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 116558836432926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 1044957718626762766) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 3522847) (lf 846773497706807344) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 864770297587630096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 6863008546213539004462) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1004399485067329574) (lf 1843423) (lf 1843423))) (node (node (lf 113811198828687) (lf 3424585) (lf 1044926379994890278) (lf 113811198828687)) (node (lf 61026184060943) (lf 7084387477402337886232) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 122609505796158) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 13422362652) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1144037459111116896) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983758) (lf 8560136001704948105224) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 6125057704176870785044) (lf 2483134469)) (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738221977629) (lf 95665565057064) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564368537) (lf 116008409350164) (lf 14564368537) (lf 14564368537))) (node (node (lf 9597722763) (lf 3309867) (lf 6936723459416915230756) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 8264961079325340647440) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117111478853765) (lf 112161863598126) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647))) (node (node (lf 44533509398541) (lf 3424597) (lf 9002857878166480322602) (lf 44533509398541)) (node (lf 97318524477583) (lf 954846691940007960) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9371900854828492554298) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 6124949611188743929864) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 819741997224230942) (lf 12148170901) (lf 12148170901)) (node (lf 8265082710607389065360) (lf 1004399483054063624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 66528305913909) (lf 6493920523659648335884) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1105927) (lf 3244301) (lf 765693304674533396) (lf 1105927)) (node (lf 1008911880453030032) (lf 983107) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356244527) (lf 12482723880) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 122607358967856) (lf 1827037) (lf 1827037))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 8560090981101837107236) (lf 9887580933094851559428)) (node (lf 12684976293) (lf 123154966773776) (lf 12684976293) (lf 12684976293)) (node (lf 15503777927) (lf 102266661453876) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 1071972721200316458) (lf 1925315) (lf 1925315))) (node (node (lf 88520417976457) (lf 3440993) (lf 7231970451485188653106) (lf 88520417976457)) (node (lf 35737416572945) (lf 95660598951964) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 1008911877701107776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 8559955857719852957704) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 102265520603176) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 6715425577628246376478) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 1004380791624548364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 6936741460621285212172) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 7674728321559367811092) (lf 13356032135)) (node (lf 12148056197) (lf 783705503086903312) (lf 12148056197) (lf 12148056197)) (node (lf 69823216672815) (lf 112158239719464) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 950362886474530852) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3375425) (lf 8560054953404329705510) (lf 43432789811215)) (node (lf 846773498378748044) (lf 7600770210677578252312) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 128107132035271) (lf 139650057355316) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 122607492382770) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403094675) (lf 3211631) (lf 8707800054874742849596) (lf 10403094675)) (node (lf 92487031319406406334308386) (lf 918833285130780700) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 123158993305676) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941709) (lf 8560036922513145774088) (lf 1941709) (lf 1941709))) (node (node (lf 14563942553) (lf 12080930868) (lf 14563942553) (lf 14563942553)) (node (lf 12953493657) (lf 7822257243650597011486) (lf 12953493657) (lf 12953493657)) (node (lf 974919) (lf 950340894765252622) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 6051198666989325418510) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 90117) (lf 16846332141) (lf 6567779558648170446862) (lf 90117)) (node (lf 1946378259) (lf 1008913531129298998) (lf 1946378259) (lf 1946378259)) (node (lf 12886376600) (lf 7822284265248361283614) (lf 12886376600) (lf 12886376600)) (node (lf 1827033) (lf 1004393985898496014) (lf 1827033) (lf 1827033))) (node (node (lf 22541666230281) (lf 3375389) (lf 936838893184614436) (lf 22541666230281)) (node (lf 30239724216359) (lf 9663905808) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260913) (lf 1144027563506122792) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 950373881590972452) (lf 15101305045) (lf 15101305045))) (node (node (lf 87420906365067) (lf 3547567) (lf 6936777503711955402790) (lf 87420906365067)) (node (lf 1062952877964951692) (lf 837753097467265048) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 128106595131529) (lf 102266795671606) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 950367286131720252) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 1044949469739221054) (lf 7748434236364146507923)) (node (lf 133602945179827) (lf 100063611633692) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 116562057658446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538450182190) (lf 8781415865796572561416) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1204363) (lf 1148555360443678942) (lf 8560136005003482988558) (lf 1204363)) (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 139648580960286) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 116009215361044) (lf 5973385289) (lf 5973385289))) (node (node (lf 900799099506311300) (lf 3309861) (lf 936852087324147772) (lf 900799099506311300)) (node (lf 22542605918217) (lf 79172890591248) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505183301) (lf 9371765740242601426990) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 122606687076390) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7600842271574581174406) (lf 3457357) (lf 6936768498711723900970) (lf 7600842271574581174406)) (node (lf 61027123585067) (lf 9371810764144247308312) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980235) (lf 7379562422871689527354) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 134154579509310) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 13825064988) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 1004380791356112904) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372022478413690945710) (lf 1071931485487349768) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 7674584206371291693076) (lf 9463472261)) (node (lf 123705863954577) (lf 14228676692) (lf 123705863954577) (lf 123705863954577)) (node (lf 1423172670715232284) (lf 1144013269854748712) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 761939) (lf 1044957719029415956) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3244337) (lf 6567806592340562624548) (lf 11476787339)) (node (lf 12550791339) (lf 9371783738148436525072) (lf 12550791339) (lf 12550791339)) (node (lf 8412634141899923931268) (lf 123156980039726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1004406082405629994) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605734408) (lf 3424599) (lf 846773491130138672) (lf 10035389090457605734408)) (node (lf 131403384971407) (lf 1143997876692516888) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 1144016568390189114) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638233288) (lf 6051171642093026263048) (lf 15638233288) (lf 15638233288))) (node (node (lf 2080563207) (lf 1335324) (lf 2080563207) (lf 2080563207)) (node (lf 12685058213) (lf 10603528222) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 936823494854443016) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 846764700271607820) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617434119) (lf 3211535) (lf 8781442893991406600212) (lf 2617434119)) (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 1008911876090232872) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 127554087092307) (lf 2056415) (lf 2056415))) (node (node (lf 112709673787531) (lf 3440955) (lf 8560136017098110894116) (lf 112709673787531)) (node (lf 15906201741) (lf 711652306021744664) (lf 15906201741) (lf 15906201741)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 950362887279837232) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559501) (lf 3162467) (lf 8560226096787239862322) (lf 114910844559501)) (node (lf 1369129474381381648) (lf 112155286634524) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523106831) (lf 918844283200045128) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 936836692550746120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056275853246472) (lf 878300895061114926) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503480342) (lf 810734802398773278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 1004396184787566604) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 8781442889593360089100) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 155659) (lf 16443613373) (lf 6936723447322287325198) (lf 155659)) (node (lf 10671579283) (lf 13087719478) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 109961766567966) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 950357387439915022) (lf 1728711) (lf 1728711))) (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 846768000148668454) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 6715326490739862650896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702576) (lf 123153356161064) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810645) (lf 1062965521542905892) (lf 1810645) (lf 1810645))) (node (node (lf 96217938927759) (lf 3260741) (lf 846767993571999782) (lf 96217938927759)) (node (lf 26941189349391) (lf 7600842268271616311320) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 1044957721713770556) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 133603213631667) (lf 1144016568389681180) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 1144027563506466894) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 8560081958509419560968) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1597587) (lf 1148555360443678942) (lf 1071934784022233102) (lf 1597587)) (node (lf 10551960982613777367054) (lf 13087801408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126003273486385306) (lf 837765192095219752) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8120967257) (lf 950350790772703252) (lf 8120967257) (lf 8120967257))) (node (node (lf 1138699) (lf 3227943) (lf 114359947362366) (lf 1138699)) (node (lf 57727112241161) (lf 7600842263873569800208) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 9371783754641110941742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 1044951123167608870) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175854093) (lf 3440975) (lf 8560090984400371990570) (lf 26939175854093)) (node (lf 61026049777679) (lf 7822338305145354944536) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9371810782835944980538) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1071979320820219984) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 10939924496) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299797) (lf 123153356161052) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858284177) (lf 116009215262728) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 8781587002582412951560) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 747678906165018644) (lf 10000375941)) (node (lf 123708011454617) (lf 15033172035) (lf 123708011454617) (lf 123708011454617)) (node (lf 12685107381) (lf 100063611633704) (lf 12685107381) (lf 12685107381)) (node (lf 680011) (lf 1098994317488193556) (lf 680011) (lf 680011))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 6936768495413189017636) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 109960827043856) (lf 15772115115) (lf 15772115115)) (node (lf 5302198343) (lf 1144009971320422446) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3391835) (lf 8707709976285125509168) (lf 114908697059469)) (node (lf 1071953480082866318) (lf 864777994168942620) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 114912724033677) (lf 112163071557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 6936615357632695353352) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 6715398556030482104350) (lf 16443154597) (lf 16443154597)) (node (lf 1728707) (lf 1044909887320645640) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 6936714439023520940044) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 846758097967349780) (lf 10134560903)) (node (lf 1351717) (lf 6420151563962208682000) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 918844280247222312) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 130856850292846) (lf 1728667) (lf 1728667))) (node (node (lf 13758472325) (lf 3244349) (lf 936838887815757860) (lf 13758472325)) (node (lf 12685025421) (lf 900803493189877784) (lf 12685025421) (lf 12685025421)) (node (lf 57729796874249) (lf 918833288083767348) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1004410480854859824) (lf 7315693637) (lf 7315693637))) (node (node (lf 114910844690577) (lf 3342697) (lf 1062952873400713276) (lf 114910844690577)) (node (lf 12953460881) (lf 139646432772124) (lf 12953460881) (lf 12953460881)) (node (lf 100948774286038799349235726) (lf 123158724870216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194860933196) (lf 6936714436824497684488) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10268893321) (lf 95668451344430) (lf 10268893321) (lf 10268893321)) (node (lf 16577388723) (lf 7527091324072197799966) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 1004406080392364044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833403) (lf 8560136003903971360780) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138821) (lf 137455329837244) (lf 765690006139650062) (lf 1138821)) (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 9371864810638310735902) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023647) (lf 122605076463630) (lf 2023647) (lf 2023647))) (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 801734202898137130) (lf 79791760605869320014209028)) (node (lf 127005875364007) (lf 783705503087001616) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115489988768) (lf 139646433427496) (lf 106115489988768) (lf 106115489988768)) (node (lf 778319) (lf 1098994318561935396) (lf 778319) (lf 778319))) (node (node (lf 113810124955787) (lf 3293511) (lf 8707709970787567370278) (lf 113810124955787)) (node (lf 61026184060967) (lf 9371756720948718764056) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 112162400469046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927751) (lf 1071979319478042684) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465157) (lf 3506553) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 12885426204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 139652204838996) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452463) (lf 846751500897583112) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483101701) (lf 8120967233) (lf 846764700808478740) (lf 2483101701)) (node (lf 999887088878043286) (lf 13423370312) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738222026805) (lf 954858784151683112) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901657) (lf 1004399483859370004) (lf 8120901657) (lf 8120901657))) (node (node (lf 2885804043) (lf 3195179) (lf 6272640672762163413028) (lf 2885804043)) (node (lf 57727649128457) (lf 98965710602256) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 864786794020339758) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1071972720931880998) (lf 876645) (lf 876645))) (node (node (lf 44533509398543) (lf 3293521) (lf 8560136020396645777450) (lf 44533509398543)) (node (lf 97318524510375) (lf 927825094175735832) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 113262180548666) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 1099005867393450088) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 107212584583192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950764670996) (lf 139646433427484) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 123709085556881) (lf 1004393985495842824) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 7674485122781442850828) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 6494019607249497178132) (lf 13221666949)) (node (lf 1008911880453079192) (lf 1144037463741677664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581245) (lf 918836583665713192) (lf 1581245) (lf 1581245)) (node (lf 614427) (lf 93469226459178) (lf 614427) (lf 614427))) (node (node (lf 42333143932939) (lf 3506485) (lf 8781442902787499622436) (lf 42333143932939)) (node (lf 12685025451) (lf 8265069165716397735952) (lf 12685025451) (lf 12685025451)) (node (lf 13490512007) (lf 7084387492795500675124) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 1044957720505810986) (lf 1892547) (lf 1892547))) (node (node (lf 97317584773263) (lf 3318163) (lf 1044931877553029168) (lf 97317584773263)) (node (lf 35737416622121) (lf 10603446300) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 116561118134336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 720657313366704136) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 107214463729704) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327672045589) (lf 1071972718918615048) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523800679) (lf 747674508118507532) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 8707709960891962720276) (lf 11208351879)) (node (lf 10773348921001831055364) (lf 9371630615761105649680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216705583) (lf 954875276826345512) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 1004396186398179364) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43431850270731) (lf 3162431) (lf 6936741474914936373286) (lf 43431850270731)) (node (lf 15906349221) (lf 6420178589958019465240) (lf 15906349221) (lf 15906349221)) (node (lf 99135754527527676485861384) (lf 1008905280631341108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 1099000916437008432) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812111379) (lf 3309933) (lf 8560172059089269456956) (lf 1812111379)) (node (lf 32439150206995) (lf 11677319196) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405666967751) (lf 113263388508236) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726093) (lf 6567788562548890320904) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563877013) (lf 837768497676632116) (lf 14563877013) (lf 14563877013)) (node (lf 12953510069) (lf 9371765731446508404766) (lf 12953510069) (lf 12953510069)) (node (lf 729111) (lf 1044957718492545036) (lf 729111) (lf 729111)) (node (lf 2056435) (lf 1044912086343729164) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 801718803158679566) (lf 1138823)) (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124557991190806554) (lf 123155906297886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 1062972117136277518) (lf 2023575) (lf 2023575))) (node (node (lf 110510650499205) (lf 3178789) (lf 846774597218435122) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 900799095143464976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 950357389050527782) (lf 1827023) (lf 1827023))) (node (node (lf 6420178585566483398790) (lf 3457353) (lf 1071947978161766438) (lf 6420178585566483398790)) (node (lf 34637770743847) (lf 7527109335172172431384) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 1008906380142968886) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 127557509644350) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661834789) (lf 109959216431132) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750363153) (lf 17046683768) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983726) (lf 8707709954294892953608) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 6493992585651732906004) (lf 4630618117)) (node (lf 88521357598865) (lf 1144026468625399884) (lf 88521357598865) (lf 88521357598865)) (node (lf 11658630518499585720348) (lf 1144009971319816232) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101272265) (lf 122605479116820) (lf 15101272265) (lf 15101272265))) (node (node (lf 10403029131) (lf 3326251) (lf 747687702258040868) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 100065222246416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 117111747289221) (lf 918829989548884014) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 950356289807319082) (lf 942183) (lf 942183))) (node (node (lf 44533509398537) (lf 3473749) (lf 882798990016888874) (lf 44533509398537)) (node (lf 131403519221927) (lf 123155503644696) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 123157785346106) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638249700) (lf 6493884492663606050824) (lf 15638249700) (lf 15638249700))) (node (node (lf 1677910035) (lf 13087473688) (lf 1677910035) (lf 1677910035)) (node (lf 16443154611) (lf 837756396002148382) (lf 16443154611) (lf 16443154611)) (node (lf 941365585509941392) (lf 950362884595482632) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 64328208916533) (lf 6936642381429482881036) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 6567833605142233874452) (lf 1006706695)) (node (lf 303139) (lf 1597560) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 102262634922024) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 122608164274236) (lf 1810643) (lf 1810643))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 8707664933691781955620) (lf 9887797105876965343236)) (node (lf 11476967565) (lf 9371954874934276915216) (lf 11476967565) (lf 11476967565)) (node (lf 8486430125394151096454) (lf 837768494790950964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 1071979318270083114) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 3473761) (lf 8560136024794692288562) (lf 97316510998665)) (node (lf 11215908654132681310224) (lf 98959536488476) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707854107422429315212) (lf 9371954901322555981888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 738678308946083848) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261021641035644936) (lf 116561319460904) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437260579116744491030) (lf 6862999530218191224862) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 1004384090159480844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 765688906628022284) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1122313) (lf 3424537) (lf 8560226080294565445652) (lf 1122313)) (node (lf 15369412773) (lf 819734300642738192) (lf 15369412773) (lf 15369412773)) (node (lf 69823216672799) (lf 1144026463994478632) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321693) (lf 1004406082002976804) (lf 6510321693) (lf 6510321693))) (node (node (lf 43433863553039) (lf 3408193) (lf 6936768496512700645414) (lf 43433863553039)) (node (lf 1062952877965000868) (lf 86871619387416) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912455614601) (lf 1144013269855305780) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1004410480989077554) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3244399) (lf 8707908141265799938108) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 12080021532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 1008918474770874444) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 6494019600652427411464) (lf 1957999) (lf 1957999))) (node (node (lf 14563877001) (lf 13087703092) (lf 14563877001) (lf 14563877001)) (node (lf 12886393012) (lf 102265185058846) (lf 12886393012) (lf 12886393012)) (node (lf 581655) (lf 122606285078542) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 7674512145478718750734) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155653) (lf 16846332093) (lf 6936714440123032567822) (lf 155653)) (node (lf 1946378251) (lf 12214255651) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 950352989393338382) (lf 1777863) (lf 1777863))) (node (node (lf 40133852274697) (lf 3391773) (lf 1044925284241702948) (lf 40133852274697)) (node (lf 30239724199943) (lf 79172890492944) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592317) (lf 14227767336) (lf 4362592317) (lf 4362592317)) (node (lf 15101305037) (lf 1004417077119418404) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387275) (lf 3178821) (lf 801731997298212902) (lf 96216999387275)) (node (lf 1433647) (lf 10200875032) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 837769594302578742) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 1004410481660166204) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3228021) (lf 8560226106682844512324) (lf 1220629)) (node (lf 102816485367955) (lf 864793387331960860) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503516619794991923246) (lf 6936768480020026228744) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1335435) (lf 140204511772894) (lf 8707709957593427836942) (lf 1335435)) (node (lf 10551960965571011592206) (lf 12885426211) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 846779546229620890) (lf 1144001175227400222) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120901717) (lf 122606285127700) (lf 8120901717) (lf 8120901717))) (node (node (lf 900803497552822404) (lf 3326245) (lf 1044938478381236284) (lf 900803497552822404)) (node (lf 57727112241189) (lf 1143993478645350416) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336097181701) (lf 7084387489496965791790) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 950367284655325222) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7600842271574514024582) (lf 3490125) (lf 792726997066711082) (lf 7600842271574514024582)) (node (lf 61026049810447) (lf 8265042148516679974936) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 7822284280641524072506) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1044951125180874820) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 3539327) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412501) (lf 14227767324) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 950340894362599432) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 6494001592850987663380) (lf 10000343173)) (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559227) (lf 837769590141796392) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 1062965520469164052) (lf 761931) (lf 761931))) (node (node (lf 13624270987) (lf 3326257) (lf 6936741473815424745508) (lf 13624270987)) (node (lf 11745452171) (lf 105562780467216) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 9371954891426951331886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 116009885745194) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3473751) (lf 7231970450385677025328) (lf 79724190736521)) (node (lf 131403384938639) (lf 86864103194652) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 6124958618387998687240) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 12685058197) (lf 86869471985694) (lf 12685058197) (lf 12685058197)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 936836692819181580) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 9002803822876323872788) (lf 4765048839)) (node (lf 1368227) (lf 139648916504696) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 12885426216) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 127558315409512) (lf 1826971) (lf 1826971))) (node (node (lf 9731940485) (lf 3506491) (lf 8707709969688055742500) (lf 9731940485)) (node (lf 12685025445) (lf 83565568294936) (lf 12685025445) (lf 12685025445)) (node (lf 57729796874309) (lf 109963242962996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1004406082808283184) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773257) (lf 3195235) (lf 882808885621538876) (lf 97317584773257)) (node (lf 12953460911) (lf 123151745089564) (lf 12953460911) (lf 12953460911)) (node (lf 61028331806735) (lf 8265069196502723313736) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1044923083607834632) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 837765199141748782) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 9371756724247253647390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 1004399483322499084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164312) (lf 846753699920838668) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548883) (lf 15906611389) (lf 747675607630135310) (lf 548883)) (node (lf 10671579275) (lf 864793393975787578) (lf 10671579275) (lf 10671579275)) (node (lf 33539064422427) (lf 900806794946347038) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023635) (lf 950362884998135822) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 91270203031590) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 6862900443329807499280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559217) (lf 1144037459110920232) (lf 12953559217) (lf 12953559217)) (node (lf 1810637) (lf 1062972118612672548) (lf 1810637) (lf 1810637))) (node (node (lf 113810124972175) (lf 3293509) (lf 7231970444888118886438) (lf 113810124972175)) (node (lf 61026184060971) (lf 95667712540696) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 9371810780636921724982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 1062965523153518652) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 133603213598867) (lf 900825483422728220) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 123159530176596) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485231) (lf 8781442887394336833544) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 7158066364012550996100) (lf 8523817057) (lf 8560226076996030562318) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 107215269593152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 900815587817930792) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288921) (lf 1004393986301149204) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 3260711) (lf 130852622024766) (lf 1006739467)) (node (lf 26940786647049) (lf 8264925050528321617936) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 1044957720237375526) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44531361898509) (lf 3457359) (lf 8707664936990316838954) (lf 44531361898509)) (node (lf 61027123585039) (lf 112160387203096) (lf 61027123585039) (lf 61027123585039)) (node (lf 42336231399437) (lf 109963645616186) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 1062977070374420584) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 810731505810817156) (lf 9664225296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 1144037459110920220) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573265) (lf 950349690455752712) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 9002947931467330224136) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074117765) (lf 3457287) (lf 7231871355800711905300) (lf 11074117765)) (node (lf 123708011454609) (lf 15033983072) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548475) (lf 1144014369366392872) (lf 1548475) (lf 1548475)) (node (lf 1007699) (lf 122606553661476) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 3277107) (lf 792723698531827748) (lf 1155085)) (node (lf 129205167055019) (lf 900799098364952592) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217785703672605851654) (lf 6863008549512073887796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 950373881993625642) (lf 1876131) (lf 1876131))) (node (node (lf 88520417992841) (lf 3440987) (lf 8781496952580097933360) (lf 88520417992841)) (node (lf 1071953480082833550) (lf 918821190502694940) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306155323533) (lf 113262583201856) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 639585918038163464) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 10940039198) (lf 12282175639) (lf 12282175639)) (node (lf 16443154581) (lf 6862972508620426952734) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 1044951121154342920) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 7231970434992514236436) (lf 11208302727)) (node (lf 55528894308389) (lf 7600743184681767469072) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148511) (lf 927851479636181032) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 950350791846445092) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 3277117) (lf 1044925280483262500) (lf 918813498284261508)) (node (lf 15906349233) (lf 10200776728) (lf 15906349233) (lf 15906349233)) (node (lf 99135754527527676485877828) (lf 113261777895476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1044957720908464176) (lf 7315693605) (lf 7315693605))) (node (node (lf 7674638247921714299016) (lf 3178861) (lf 1071960072789671996) (lf 7674638247921714299016)) (node (lf 105564995960976) (lf 810743593928343580) (lf 105564995960976) (lf 105564995960976)) (node (lf 100949364644900102929465358) (lf 13422755912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 200118431940684) (lf 7674584199774221926408) (lf 200118431940684) (lf 200118431940684))) (node (node (lf 88520954912905) (lf 107214061633582) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282290327) (lf 8264961087021922041886) (lf 12282290327) (lf 12282290327)) (node (lf 9003002017000365523092) (lf 116007872479244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332411) (lf 8707709956493916209164) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 1204357) (lf 137454792966332) (lf 6936768483318561112078) (lf 1204357)) (node (lf 837756402512576650) (lf 1008913531397734458) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665770) (lf 113260301500446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826967) (lf 1004417075643023374) (lf 1826967) (lf 1826967))) (node (node (lf 84122371432583) (lf 3473695) (lf 846770199171924010) (lf 84122371432583)) (node (lf 127005338427527) (lf 810727101253877776) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 950352991003951142) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911367) (lf 3375433) (lf 8781496947082539794470) (lf 96217938911367)) (node (lf 34637904994319) (lf 6863008534118911098904) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 113261912113206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1098994320172548156) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509573) (lf 3539321) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929061900174174208146) (lf 105561169854492) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395977) (lf 15033368672) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407143362735) (lf 7231970428395444469768) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 882793497827508244) (lf 4630585349)) (node (lf 999887088878043278) (lf 1008918479804039244) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 35738222026781) (lf 1008901980485435432) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272277) (lf 950357387842568212) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885902347) (lf 3244331) (lf 6494001601647080685604) (lf 2885902347)) (node (lf 1400875) (lf 9371756716550672252944) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 9371810776238875213870) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1071979318001647654) (lf 942181) (lf 942181))) (node (node (lf 26939175837705) (lf 3375445) (lf 8707709972986590625834) (lf 26939175837705)) (node (lf 97318524510351) (lf 8265096191712208519192) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 927843785873408058) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196222757367775272) (lf 1071986468652433516) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 954862087049461892) (lf 878307490654584856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058227) (lf 783713199668396062) (lf 12685058227) (lf 12685058227)) (node (lf 123709085524113) (lf 950352988990685192) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 6567806583544469602324) (lf 13221798021)) (node (lf 1008911880453079184) (lf 983075) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1548469) (lf 927843783054671912) (lf 1548469) (lf 1548469)) (node (lf 1007643) (lf 116009886548010) (lf 1007643) (lf 1007643))) (node (node (lf 15944059559941) (lf 3522869) (lf 6936777502612443775012) (lf 15944059559941)) (node (lf 11879669901) (lf 113259361976336) (lf 11879669901) (lf 11879669901)) (node (lf 15503843527) (lf 7527109350565335220276) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 1062965521945559082) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817679) (lf 3375457) (lf 8560226095687728234544) (lf 114909770817679)) (node (lf 26941189333009) (lf 86869471903772) (lf 26941189333009) (lf 26941189333009)) (node (lf 8117504253868195217548) (lf 9371900858127027437632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 6936642379230459625480) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282224791) (lf 100066497314856) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 783713204634501150) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1071979315988381704) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7674593209172499939340) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 1044916484390240276) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 711647907975233552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 1008918473160097832) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1004399484933111844) (lf 1810525) (lf 1810525))) (node (node (lf 25839664226311) (lf 3211583) (lf 765703200279183398) (lf 25839664226311)) (node (lf 15906152589) (lf 7084261376612771282968) (lf 15906152589) (lf 15906152589)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 950362887414054962) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 3342701) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 32439284424723) (lf 95665565057052) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 6936723444023752441864) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780617) (lf 878304193998700596) (lf 10805780617) (lf 10805780617)) (node (lf 12282405017) (lf 7084387480700872769566) (lf 12282405017) (lf 12282405017)) (node (lf 680007) (lf 1071979316256817164) (lf 680007) (lf 680007)) (node (lf 2056427) (lf 9002947933666353479692) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 8523833455) (lf 7674647253467540111374) (lf 1204359)) (node (lf 10478164998020038606868) (lf 102265521111098) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916399648939) (lf 1008893186003435550) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 1071972719321268238) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110511187435657) (lf 3195173) (lf 97867272798258) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 927820693310341136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 950362886608748582) (lf 2089183) (lf 2089183))) (node (node (lf 7600770206283894702214) (lf 3375437) (lf 8560172046994641551398) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 102264782405656) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 9371954895824997842998) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 127558314950718) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 1144024264971190300) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396576851988690042896) (lf 116009886015530) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1076488969238724782) (lf 8781496930589865377800) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 6567779561946705330196) (lf 2483200005)) (node (lf 106113677910169) (lf 13826023502) (lf 106113677910169) (lf 106113677910169)) (node (lf 1423172670715281460) (lf 837768490630152232) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 15101272217) (lf 950367283447365652) (lf 15101272217) (lf 15101272217))) (node (node (lf 11476770955) (lf 3457327) (lf 7231871364596804927524) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 9371765723749927010320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 125908377182341) (lf 113261375242286) (lf 125908377182341) (lf 125908377182341)) (node (lf 843843) (lf 1004399485335765034) (lf 843843) (lf 843843))) (node (node (lf 10035389073414974177288) (lf 3490133) (lf 1044928579018145834) (lf 10035389073414974177288)) (node (lf 131403519221903) (lf 1008889887468552216) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 9371954898024021098554) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542600) (lf 6936606350433440595976) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 2080579607) (lf 2080579607)) (node (lf 99517816152213) (lf 864777994169024542) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322190992) (lf 1004406080123928584) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724918087124272316468) (lf 7231790286609372577804) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 6936768486617095995412) (lf 2617319431)) (node (lf 319523) (lf 17046683683) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 1144016568389681192) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 14966587454) (lf 1810635) (lf 1810635))) (node (node (lf 9887797112474035109892) (lf 3506487) (lf 846766894060372004) (lf 9887797112474035109892)) (node (lf 15906201765) (lf 9664659472) (lf 15906201765) (lf 15906201765)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1098994318964588586) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3490145) (lf 936846584397152306) (lf 114908697043081)) (node (lf 1369129474381430824) (lf 102258474024988) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707854109071898083468) (lf 12885884992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 747685508200841224) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573011789929414664) (lf 123158389325864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 7084360459103108497438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 1004392886252634124) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 6936768482219049484300) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13745036271623) (lf 3473689) (lf 8781587009179482718228) (lf 13745036271623)) (node (lf 15369281669) (lf 900799095143366672) (lf 15369281669) (lf 15369281669)) (node (lf 69823216607263) (lf 1008919572671741992) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 116009483092004) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863667727) (lf 3440961) (lf 792724798043455526) (lf 43433863667727)) (node (lf 1062946280492531852) (lf 711652312061558808) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1044951123972915250) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403111059) (lf 3285391) (lf 8781695117560772362300) (lf 10403111059)) (node (lf 92487031319405306755432466) (lf 98964099989532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 13691191372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 6936741458422261956616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969714099905612644488) (lf 837769597188259894) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565331554456) (lf 837756400163045406) (lf 105565331554456) (lf 105565331554456)) (node (lf 974871) (lf 950349690858405902) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 846764700405825550) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 90119) (lf 16846266557) (lf 738668408375377934) (lf 90119)) (node (lf 3959660571) (lf 12215148598) (lf 3959660571) (lf 3959660571)) (node (lf 34638710399027) (lf 864777997927317534) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 1004396184921784334) (lf 2023641) (lf 2023641))) (node (node (lf 40134926016521) (lf 3440925) (lf 792724804620124198) (lf 40134926016521)) (node (lf 56628540203047) (lf 1143993478645252112) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592305) (lf 116556286296104) (lf 4362592305) (lf 4362592305)) (node (lf 1843421) (lf 1044951123033391140) (lf 1843421) (lf 1843421))) (node (node (lf 87420906365063) (lf 3195205) (lf 8560090982201348735014) (lf 87420906365063)) (node (lf 26941189349415) (lf 7379481339386699038744) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 9371783759039157452854) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 1004417078730031164) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3277173) (lf 8781695128555888640080) (lf 15944596496403)) (node (lf 133603213615283) (lf 12482723868) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 13825409102) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 792708305369038856) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 1597579) (lf 140204511707358) (lf 8781496933888400261134) (lf 1597579)) (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126003273486450858) (lf 810743593928343592) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 5973385241) (lf 950349691261059092) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803498022609030) (lf 3162407) (lf 1062952876890751036) (lf 900803498022609030)) (node (lf 26940786663433) (lf 6641611572038928285712) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 102266258800686) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 950373881725190182) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187857) (lf 3359055) (lf 6936777505910978658346) (lf 1187857)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 8265006138411358617658) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 1062972120760156228) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 1008913528579162128) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 1144030862041055260) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 1004384089891045384) (lf 114912858316945) (lf 114912858316945)) (node (lf 8255348851) (lf 8560226073697495678984) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 6567788569145960087572) (lf 11074084997)) (node (lf 106113677861009) (lf 15033172003) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953559227) (lf 1008906378532012072) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 1062972117538930708) (lf 1007709) (lf 1007709))) (node (node (lf 11476885643) (lf 3162419) (lf 765702100767555620) (lf 11476885643)) (node (lf 15772016811) (lf 864770301345923088) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 11677925422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 122606955511850) (lf 1925349) (lf 1925349))) (node (node (lf 88520417992845) (lf 3539287) (lf 7674692308155511570480) (lf 88520417992845)) (node (lf 792729753094504590) (lf 783713199668314140) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 112713566560397) (lf 109964048269376) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 6272532570977943535624) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691175943) (lf 139651063988252) (lf 3691175943) (lf 3691175943)) (node (lf 16443220149) (lf 1144001175226744862) (lf 16443220149) (lf 16443220149)) (node (lf 942163) (lf 936823495659749384) (lf 942163) (lf 942163)) (node (lf 16443547829) (lf 6125057699778824273932) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 79187223900077411688054791) (lf 3408145) (lf 6936777493816350752788) (lf 79187223900077411688054791)) (node (lf 1400995) (lf 684626310076760080) (lf 1400995) (lf 1400995)) (node (lf 69823350956079) (lf 105561169854504) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 129757338665068) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787525) (lf 3178813) (lf 8781496945983028166692) (lf 112709673787525)) (node (lf 11879620749) (lf 783709901133414424) (lf 11879620749) (lf 11879620749)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 122607358165040) (lf 7047258149) (lf 7047258149))) (node (node (lf 114909770817673) (lf 3309923) (lf 936852081955291196) (lf 114909770817673)) (node (lf 11879702673) (lf 327708) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 113263120072776) (lf 61028197556295) (lf 61028197556295)) (node (lf 200118431989860) (lf 6125057697579801018376) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 88520954929289) (lf 1008913530592428078) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388647) (lf 6863008537417445982238) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 1004400582834143244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 7231970430594467725324) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 137455329968348) (lf 6567806580245934718990) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 878307492936286266) (lf 12550660251) (lf 12550660251)) (node (lf 67624059232299) (lf 112160789856286) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 1004406080526581774) (lf 1728663) (lf 1728663))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 936839992696242214) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 86871082516496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559201) (lf 983080) (lf 12953559201) (lf 12953559201)) (node (lf 1826911) (lf 1071972720797663268) (lf 1826911) (lf 1826911))) (node (node (lf 113811198713999) (lf 3342661) (lf 7674692302657953431590) (lf 113811198713999)) (node (lf 34637904994343) (lf 8264952076524132401176) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 109963377180726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 1062972120223285308) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 927847081589604380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 1008922872817385556) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411798191) (lf 7674647250169005228040) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 1089541) (lf 8523817025) (lf 738678309751390228) (lf 1089541)) (node (lf 88521357615247) (lf 1144021520621748288) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126002723126591642) (lf 918829986595848232) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901705) (lf 950352989795991572) (lf 8120901705) (lf 8120901705))) (node (node (lf 2885787659) (lf 3326247) (lf 1044942876427747396) (lf 2885787659)) (node (lf 57727649128485) (lf 95667175669776) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 8265006131814288850990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 1062965521677123622) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 26939175854089) (lf 3539279) (lf 9002812842170206535722) (lf 26939175854089)) (node (lf 91277957943850287122169894) (lf 918817894920978456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 112162668904506) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 1071984269629177960) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 954846693886673028) (lf 13087408144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764785700) (lf 983068) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 720654015100207116) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 8560036929110215540756) (lf 13221601413)) (node (lf 864779649745617040) (lf 123156242038880) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953559221) (lf 864793387331960872) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 116009618112550) (lf 679963) (lf 679963))) (node (node (lf 15944059559947) (lf 3391797) (lf 7674638258362913259556) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 112159850332176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181639) (lf 8264961099116549947444) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 1004417077522071594) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015049) (lf 3473755) (lf 9002857881465015205936) (lf 97316511015049)) (node (lf 1071952929991475342) (lf 927828389891653660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 927847084408291392) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 7674485120582419595272) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 7084333437505344225310) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728659) (lf 1044957718224109576) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 6494001588452941152268) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 7674692292762348781588) (lf 13355786375)) (node (lf 10773132748219717271556) (lf 83572547584016) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 69823216705591) (lf 1008916274136809512) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1004393987374891044) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3309885) (lf 8560226089090658467876) (lf 1171471)) (node (lf 15906250893) (lf 83570937004056) (lf 15906250893) (lf 15906250893)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1062972119417978928) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3195245) (lf 1098981670956548156) (lf 1204243)) (node (lf 1466419) (lf 864786790262095900) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 139651399532616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 8560027915313891016712) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805780629) (lf 819754099167117364) (lf 10805780629) (lf 10805780629)) (node (lf 16577388711) (lf 100066161770526) (lf 16577388711) (lf 16577388711)) (node (lf 729159) (lf 122604942245900) (lf 729159) (lf 729159)) (node (lf 8255266875) (lf 8781496932788888633356) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1335429) (lf 1126034063100707004) (lf 792711603903922190) (lf 1335429)) (node (lf 33537050976269) (lf 12482723875) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 927828392710619166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 1044951121556996110) (lf 2023623) (lf 2023623))) (node (node (lf 110510650499207) (lf 3490079) (lf 93469226287146) (lf 110510650499207)) (node (lf 819750800901554310) (lf 837748699420753936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 778271) (lf 1004396186532397094) (lf 778271) (lf 778271))) (node (node (lf 113810124955783) (lf 3408201) (lf 9002857875967457067046) (lf 113810124955783)) (node (lf 61027123601455) (lf 100065759117336) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 116560447045686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 122608700391486) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061901273685835922) (lf 1144019866924613660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773255855) (lf 7674692286165279014920) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044923084413141012) (lf 1409392645)) (node (lf 999887088878010510) (lf 13691543628) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 33539064504349) (lf 11677319208) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368585) (lf 950362885400789012) (lf 14564368585) (lf 14564368585))) (node (node (lf 5033517067) (lf 3260715) (lf 6567788577942053109796) (lf 5033517067)) (node (lf 32438747488267) (lf 6863008529720864587792) (lf 32438747488267) (lf 32438747488267)) (node (lf 125908377215173) (lf 8265060175009817395246) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 1098994318696153126) (lf 827459) (lf 827459))) (node (node (lf 44531361882121) (lf 3391829) (lf 8781496949281563050026) (lf 44531361882121)) (node (lf 131403519221931) (lf 116558433779736) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 116560715481146) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757233557544) (lf 1099008066416705644) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 954862087250813060) (lf 1008913529116033048) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170917) (lf 810734797835272222) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322191048) (lf 1004396184519131144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306045013) (lf 6124985642184786214924) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 6936741465019331723284) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 1335416) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356244535) (lf 954865381221548072) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 122606956314666) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3359031) (lf 801730897786585124) (lf 42333143965709)) (node (lf 15906250923) (lf 116557896908816) (lf 15906250923) (lf 15906250923)) (node (lf 13893165191) (lf 8264979113515059462196) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3408225) (lf 846774590641766450) (lf 114910844559503)) (node (lf 35737416622097) (lf 1144001175226662940) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 123158187999296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 7674512142180183867400) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159239) (lf 107214597963816) (lf 12282159239) (lf 12282159239)) (node (lf 34638307680295) (lf 9371729702649489375262) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 1099000913752653832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8560036924712169029644) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 1098959680723992596) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 79167521783824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 34638307647519) (lf 13690830888) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 950357388916310052) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603766799) (lf 3350935) (lf 7231889380094826070054) (lf 25840603766799)) (node (lf 15906349197) (lf 7379409281792660979736) (lf 15906349197) (lf 15906349197)) (node (lf 128106595147973) (lf 12080578612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 116010422616114) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422773267) (lf 3162479) (lf 8560226102284798001212) (lf 3422773267)) (node (lf 92484965266054652776169490) (lf 837768490630152220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 116561923440716) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941733) (lf 7674593206973476683784) (lf 1941733) (lf 1941733))) (node (node (lf 119307817394313) (lf 1008913530995081268) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953510041) (lf 7527109338470707314718) (lf 12953510041) (lf 12953510041)) (node (lf 778311) (lf 1099000914021089292) (lf 778311) (lf 778311)) (node (lf 2056379) (lf 720657313769357326) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335431) (lf 8523735103) (lf 846754799432466446) (lf 1335431)) (node (lf 10478164998020038606860) (lf 1144021520219095098) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399648923) (lf 9371954882630858309662) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1071979316391034894) (lf 1777753) (lf 1777753))) (node (node (lf 684626317392527492) (lf 3227941) (lf 1044932980823097394) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 1008885487810969616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1004406082137194534) (lf 1826975) (lf 1826975))) (node (node (lf 7600842263877932630150) (lf 3391821) (lf 8560226090190170095654) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 837753101628162072) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214411) (lf 12214796342) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 129757338239038) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325524299827) (lf 927853678659469340) (lf 64325524299827) (lf 64325524299827)) (node (lf 12396644407632502259728) (lf 1004379691844468744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1144045712696787118) (lf 936823494652968968) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 6936714443421567451156) (lf 4630683653)) (node (lf 123705863954585) (lf 1008922877850550356) (lf 123705863954585) (lf 123705863954585)) (node (lf 1423172670715281436) (lf 12080021544) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 14564270233) (lf 1004410478975811604) (lf 14564270233) (lf 14564270233))) (node (node (lf 13624254603) (lf 3178801) (lf 7674593222366639472676) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 102264245534736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670172896167502018) (lf 927837188803641390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 950357389318963242) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605750796) (lf 3539285) (lf 1098971775351898154) (lf 10035389090457605750796)) (node (lf 96218744414351) (lf 10201530392) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 12483231802) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 7674476113383164837896) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1677910023) (lf 13086556188) (lf 1677910023) (lf 1677910023)) (node (lf 134702322573477) (lf 900806791724859422) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322158224) (lf 116007604043784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724904574675183108148) (lf 9002677717688710758412) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617368583) (lf 3326221) (lf 7674638249566820237332) (lf 2617368583)) (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 918839882200645672) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 122608701145156) (lf 2056413) (lf 2056413))) (node (node (lf 9887797112474236461060) (lf 3359035) (lf 7231970443788607258660) (lf 9887797112474236461060)) (node (lf 12684976269) (lf 139647641436176) (lf 12684976269) (lf 12684976269)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773261) (lf 3514795) (lf 1044932977064656946) (lf 97317584773261)) (node (lf 1369121227842846736) (lf 105557411561500) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1695823) (lf 139650862661696) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 846764700003172360) (lf 16846250155) (lf 16846250155))) (node (node (lf 1261056275853262868) (lf 1335336) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578646) (lf 8264952079822667284510) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771093) (lf 1004393985764278284) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 792710504392294412) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133315338247) (lf 3490073) (lf 801730904363253796) (lf 40133315338247)) (node (lf 1026919682161262724) (lf 918813493921284112) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96114251527134608856891438) (lf 13825065000) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241820701) (lf 122606552858660) (lf 6241820701) (lf 6241820701))) (node (node (lf 81604190059559036492267526) (lf 3506497) (lf 7674638259462424887334) (lf 81604190059559036492267526)) (node (lf 1062952877965000844) (lf 783709901133512728) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912455598217) (lf 7527109351664846848054) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 116011093704764) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3342703) (lf 8781713131959281877052) (lf 12013723795)) (node (lf 92487031319406406267060242) (lf 1144013269854748700) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191291231262545068174) (lf 139651667968076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 765686707604766728) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 878304194132918326) (lf 1269787) (lf 1269787)) (node (lf 12215287960) (lf 9371783745845017919518) (lf 12215287960) (lf 12215287960)) (node (lf 103367511432038938879508502) (lf 1004392886386851854) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 6125057700878335901710) (lf 16846315707) (lf 16846315707)))))))
set_option maxRecDepth 524288 in
private def p35475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2664460485d852e0a6400d86cf059d211621f82db0e0a0b74131885d1e7e3ea413e805504f201447d285571eae14dc10b8b78887f1c1442a8263087e211417f804d10bb0f2c13f48459f0210fc7d487490756097c1e782f1245e3cfc7d280af0a6e1bac41bd1e9057910fe7c0870504c60bcc7cb843f080a102c7c783bf23ea005413f443f879610fa1d5cf8110aa3e248ec830b075601cc7a7443f85ea3cfc1798f971f02097c382827d10aa3e24131827f002201447ab83ab091248121d5cf8110aa3e24131830523b20c3414d87231f5509f61318399246210fc202827d04fe00541d58fad108a47d416e82f31f1e3e042058f9687570e64131827d04fe01447ab804d1e7e00bc9178fa5092a48c442a86ef07563e5c16c82f324363e047d48c2f015e14dc15e91ed23d509f6918843f0e0221747c0827d1e7e0bc44ba8f9684fb1c0442e8f8110aa3ea43828fad185e09f436f86c5073248bc7d284952462098c01d80af0a6e1da44b68971106e20fc4588909057a12bc18291d90ba2175414d8f57003a06d290ad215057925d62048f9e909321244ba5233932e229a918c25f1f020b7442ec84510ba3eb221fc39910aa3e2413192310e0209fc17982f505ba01447cb8f3f1f023d5c10b921b242222c441b88e7087d48c64228fad10ba3e047d486e910aa468c4b6921b106e22c4908522f84c60154383827ea45b1ba4915c5370ed530be4228fad1f521d247c0885d9f520e6442a8f8904c60b6416d8f971e7e0e7c1d58f8f1eae01440bd827f0d921bec383918d072a3e9c7d2855707ce0b0c29b8f7710ba3e7a422cfa9073221547c482630e0a09fc00a8019005e013402a80511e7e3e942ab8f570a6e21143a287470e923eac7c082d91f2e0e747c787ad23ea0e4c36e82c307ce1c647cf8f771f4e2176154830f185d21167d486eb0a6e1254382876912e225cc41f88451212217425785d1032e03740578f8105b23e5c1ce8f8d1f1d48a62418f9ea44f0a3402f8f4ea44b202c7d45223907e22aa910c1ef1ec5487e3a482baa43b3d8c0f783fc8ea71d4c3aa8672a4373e047c483091f3d48664538997117d485e45f835ea42b22c441b896d2345484e244835c887f122421f5211a41e0aec79f874905ea3ea2907c0af05714836454920b933222ca904c17506ed481e40f847e908321044665205842e02bc21d82b9240747b447352018932015438384c2a3ef126402a8707098921d64228874a3db265c458455d9152266446445578aba19742ab485584c60ba417282e705a23ea47cb8f3f1f0247dc8f68fa50e0e215413f51ff803a134c0d9863f0a2921568f68fa50e0e0ba47d482e51f2e0b9c79f82d11f0247dc3a4839907923d5c42a83b71f1d47f64a9885c90ab00dc10b8499015e097c2058175057e22c441b885510de03740ce852b0ba2131a8f6c2e71e7e0b447c080af05d23ea43a4825f05ca3e5c375853723da47f47c7840b23d20afa8fec03b092a0ef41df8f571f5a085c2ea80dd095e47ee42c91f9931624228f6c2e71e7e00ec1748fa90a6e1bac24a82e51f2e0b447c091f7015e1d2412f826304fe1b243828fad0ed625b44b88837107e22c448482bf095e101420585d51f1e47b47ab51f7815e1d2412f8263002a00bc02a827900a23e947ab84950dd614dc10b80dd10aa216441b883f1162242415f84af080a102c2ea8f8f1f5a47d63d68394a3e725c48f8c98b113d47be376803d04ed47b60bd8394a3d7215448280dd032e12ba8f4c7691162265c4b651e78d0618d435451e584be017c18e828ca3c721948f0c99f111d477e37f880e824717fc449899112850486090801b02453e8e6108add01f2361a7c6c7ad077e1f2a7c3cf6d1f2e0e9c7ab4f839f0e3e0c567858915a93e1e5658d610b1a359a7c1c5970b2235ca7bfc05d0e220a327bdcf7b1efe3e1c1918f8c9eff0c341848fa29ef73dec7c183171efd3d360618757059d3d1e7a68f471ea20c847c14f47865a0c8c7a34f4d9efe3d341928fa2a3bb1c8c3a887a2a3b7260448d51d99eee3e241838f80a3af1a6431d85b50d511d0e3a186c50e8147561ab8b0ca3a71a642e486350c393dbe15482a11edd474634c85a50a3e15fa8dac69b2369473e28084f70c393bae3ae879c9dd33bac774861c9bdb37b46f7861c900320043ff86dca39b468411c8517841a00b2288c5170c0a14428e5c4990bc61c0c2634af3860a03dc5794af98eb61d643394af395e603ec57c4737933624da39ac7370d621cd28e4c67f0bb2086c8e3c939238b264444351c38cf6086c35191c1910a266c4ab51bf8872122a8dec51b0a7546ee31d86990b5246cc32e86a6a3731a6c267851f0b4615fa8dbc7f70586113421551b5899e160a8d9c4cf23631a642d4857ea35f1ff441351ad8d3216bc34286a6a3571fdc40b47a18eba0b3a3cfc7a10d9e1e7a8d4c1e1234f223c4cf88769347225c4af89a2a34b081c21b8416884f1d843394425884e19c421251a38e921d9a3c2c70b0e9a1e128d0c1cf041608e28cfc78b0f1a047a8cec345053d466e37b87388edf1dbc3ba86dca3331a5c1009190a32f1dc43bb86dca32b083c119519388ae27c61b883de93df1f243e289f113de1b728c8c461017f071411340bb817602fc339518f84be0c8c20482baa31b05ec1c9518b84b609ca8c4c04b01d9) (ReplayFast.packedGroup 6 0x3ea493883431f3e3d3c241805f06b60a3409386b90d761dac3df852b0baa03b40278fa4a4e33ea47d5926f8e8e1d9a91cc0ad02560362914c1711eda096c7c48f57007a09bc44f898b11d648a241dc8f31162229c13481711eda096c1ea883b05121c2435c87151f3e001c02f8fab1e9e0af47c0875d0686030c1678405083a3e5c241847f10361e6a13acf771f1209a413a838f07261eb47d681711eda1bc4202825b24623e0420e8f9f1f2e120c1d4925d04e148c645888a705760ae435c8007051948a620292291f3d20fe20281711eda096c90f8f81083a48e47cf427591623e2413481711eda096c00a802b02de06040bd8f57007a20fc93783910d921e943d887ad1f5a1bc41d68275113e22844c5897d12e221cc4c3927124ea3e5c1709230a4ef17442ea8fa5098e14ac3b4527582e23db41d686f124ea48c67d492310ed549d60b88f6d075a00f46e28dc905c63cfc10b819d0ba21754939cfa504fa131a938c1711eda00f412d83ad0de209d4450897d130e22c47c082bd015e3cfc93882fb0f4e1efa938c1711eda00f412d83ad0de209d444f898b12e20bdc8d1526f880a05c47b68f57007a096c15d8f81083a3e7c7cb8f87090609bc936c89d133223041ae483f82e23db40bd8f57007a22c44538f771f12096c35986b905160a34003805f1e9e20fc2028be51f0210747cf8f971f0e120c13a925d913e262c475843c97cb096c15c483f82f63d5c0bf818100463e2413483910f621ebc3d68fad107e2f947d4483f8e8a1d2441f9259859e3e025f2c1711eda0eb40b88f6d007a096c3598275113e262c4758dc9245a3e0415c8f9f0812115c236846f1f2e4964247882504662f9292cc82519c548b61718f9f05c23cfc7cb82170906110a41fc7490e8e3e041a18faa907705c47b6825b07aa0f9c7bb82a1051513de05781711eda00e47cf825b113613dc15e82b90d661d2420284090822462c13b8fa91f2e3e3c1cc82ed04d23e2415782a11f4e3ddc38f83e7053a00741c744f7913605c47b680391f3e096c6e28dc9116a20fc46592591eee20ec13b826f0d6a1b7c37686f10dce1bcc1508fa91f5a3e9c7d28f8905da1d0c39d8f9709ee140436886d50e36102430e89051f1e0f5c1bc490587760fa40bf8392907749647bb88b3107622a44b6889b056a05c47b68039019a3e7c6e28dc9073249747d482fd06021d24376918b054a3e9c24689051f5a0e8c1d6922d1f1e3d5c7d2926b8df20fec20183e907d607cc931d1cf0c3a1c7439f49059eee05c47b6889b00721bb48c582a51f4e0e646e28dc90dee0fec20181cd24c63e3c1f883a10fbe1f647ab89050f96178c7d25263839a1bdc3d683eb0f9618e430e92618e3a1cea92ec39902e23db412d925d1f5a49848c586b105160f541eb8f8f04d21eb48c68391089a3e1a930c6fd073205c47b68dc51b920a841528f891f4e0bb47cb8f870e761d0c1cd86d10daa1c7438d8f8f231a1f2c1f4925f8c6e187292ec1711eda1bc41d4918b1f2e0a841768f88a4b3226c15a81711eda00e4066826524b23e9c38f925d1f1e497c93192611f4a24147d492678dea1cea482c49502e23db401c896d120a1d2429b922d09563eb426e919aa4c30e640b8926105fa499c18052698bc606d2933c3e724cb12341fd52618df20e6438f826502e23db46e28dc924c23eb41d68f5707ce0a748c680770f5e473c39e526382e23db437686f10de63ea47d68fa524c31eb424c9196a4bf1c7c0b88f6d04b6497a92ed2591f4e1c7c44d81711eda00e412d925d24bf09dc36f873aa4bb49647d3871f02e23db41d18fad24b71bdc39d525992da226c0b88f6d0072096c373918b04ee0abc7c4925305da468e8d18fa8a4af01e414e525580a6472a929c39904ca05c47b68f971f0e0e6c1d48f8f1f5a0f9c3d6918c8427084c108802ca4a31b843b3524f84be10242419204a49b1dac7d4524b8fee10b2924c74d1f55491e36b879a906b20d4007524582560d6a921c31706b949061088428a47f20e4007523d82da04ac559523b8f5a3eb291ccf972453120c21e5211931623aa4c2c199087622060ec885589020ff241bc98b12e11e9e2e885d51f4a153e24c85458aa2131a29ac4950dde1754257443f891e3d8a1d5c6370bd109f62a785450ce505c641b8f97087e3eb41d5802f009a3cfc02a8fa500a205c47ab4173932e231a0b8c21704fa21547c48dc71b8605c4914844282e31754377849511d620fc4388909130a06740cf84ad095e1efc0b881730c6214d429687a70cae25440f0884b909622021d5c837087e0eac40849898f7e067440cc87513110eae40c8f57106e3e5c21f8fad04fa098c380827f05ba0edc7c083ab1f1e097c20587a902ea0df490892379196262c45a52318f7e14ac9184845908a231a40cc263079209fc3808818a46b48842014819887e20dc408c8110cbe2062918c5d10baa131c7d2521b80ea18728f5c499098d47a638c873ca3b31c6439d490b892a12bc3df890b12fa261a422c99711cd20de1e1843f1f5a48bc7d286ef108a1c047d482f11e7e0b647c083ab0e92097c0578537106d211621f8fad245e3e94377849504c609fc16c82f105e600bc0288f8107563cfc7d48f5704be02bc3a485370baa0af425788b1132e241221fc43f108a0b647cb4c2f80e60a6a42bc36110ae)) (q (ReplayFast.packedGroup 6 0x96c378803d04ee227c4c589710f4e1bfc8d147a78baa3e942e8802b002a05c47b686f1098e1e9c3a0c52b1f52149e3a4876a871b103c0b88f6d04b60eec7d686f107320ee47ab803d04ee228c4a9890d114225f4439889f131621644b8889b132e22c41da8f9704d237146e48f3f042e1d047bb8527054a3e9c1c68397002a00ac0b7817f033a17442ea8fa5107e1be426291cf0e361b7241fc6c7107e14ac263438d82e23db41dd8fad0de20ee47ab803d1b8a37241f483eb0e8613748e7838c8e83018c13483e7072e007414b833b06663eac7cf8dc71f01149e1dc8f57076a103c0b88f6d04b60eec7d686f1073200f413b889b132e229c03182691b9224144ba828f0e121c4438a8fa71f560cdc77582cf0a4e030c2bf84cf0e810a3e13481711eda096c6e182cf0046030c1cb8f4f07aa017c1474dc382e23db412d8305066a489a4bacf9702e23db412d8f811b8625d49184dc39f020c6c7cf49059e7e0ee47ab83b51f2e085c20781711eda096c1dd8fad0de20e6401e8277114225f4439889f131623ac42c89711136265c45888a700c61d1441f852b120a03640938dc31f020af418f8fab231f1d441804dc388861204163836c920b1b6436381711eda00f4134825b000e002c057819d1f0217442ea875d1f4a3eac2638715002a0a3c1ea8396907f1d140b88f6d0de203740578f810eae4932207c39907723d5c1dd8fad081e07943f18fa68a8b134c016440f8f4a05c47b6825b0de200f413b88a112fa261c3de41e58da21b2439d406384d205c47b6825b1b8a37247c4806305420abc7bb8fa707ce1c7c14e801d00ee07941c7839707320ee41dd86c90f5e3d5c7d6803d0de209dc451873f12a613748e7890d071b3e940f9c4950baa12b20f2cf8902e23db403182a11eee0f9c13482af1f4e1c7c14e80731e9e01dc03c8021003a0a64182825b1b8a372420281e507260e641dc83bb1eae3eb401e86f103e63e0413b82cd1136227c36e899713161bd445888eb107e3ea20f9c25b01660ae445a898b113e09da0f2c6c90f5e0e1c30e83ff0c7e1cfa031cf8904d2018c1f381e5080a0e347c081f3053a05c47b686d10e461c7c7d58fa70dce15120f9c4051b8a3724008801d00f201dc039840f1e9e1ebc3d683870c3a07cc7d6438d9f12018c0f2838d060a1074914438d87ce09a41c6840f052d151613481711eda096c186874d057622d44c5889f04e209cc1cc803d231a3d5a207c40507ce09a40b88f6d003a01cc1c98f4f07320ed47cb840f1136227444f89971332262c45888c111d615147c0883b8616151e0598be48a8b3e7c18a8483107e0d6c7d4812b05c63cfa1c6c40507ce09a46e28dc90da20e343d787ad070e0a7c7d6801100f201dc039861d1e9e07cc7c0841d1f2e3e7c18a890483e705c47b686f104b60c2c05982b9116a262c44f8271075a3d5c0f981ac83cb018c1f38f8904d205c47b6825b03ca20ec2a38dc3059e3e048c786d10f5a0a7c7d6801d00e61bc41c78f4f07320ed405982711f2e226c4cb88b10a89463e13483e703ca48b26e1c2690d9e1b5c14f801d072d151e7c4806307ce0794134923d231e0074039838f1e9e0ed47cb840f1136265c45885471b863e0291ecf8900c60f9c0f282690da248b61c883b524533e5c4828f9e8a8f02cc2a3518f80c60f9c134829c97b3116c22b8bd89b8f1d348c74dc39f12018c1f381e5067e3e7c6e189051f2d370e7c48f4f04d205c47b683b507220e3c3d6817b1f5a3d5c16f83ad247a3cfa482c40f090649b241dc3e703ca09a40b88f6d0036008c055838f072e0ee41da86d11eae3e5c14f803d081e226c44f8997131622c442c85471f020cfc05e8f4f1e7e174e10b92388a8f05c47b6854592ea2f920f2c269060a079400d8023053e1b441cb41e5860a09a40f2829f003a01cc1cb8f4f0dae0c2c92c41e5860a1b3c39182cf1f560c347c040639f123ddc031830f1f3d018e7bb826902e23db412d8dc51b92018c4cb889b081e3e5c1da854504e600bc0008003008200f401c8fa51eae3cfc24c817b035a06d40f981e503de17842e986c90f621ebc05d861d005a134c03a84c30a8e19cc20f82370429174e0bd826902e23db412d918d072a0f54202841d05123e04454920b057115160b88f6d0de23eb40b88f6d0dda4892207c1711eda096c21882751f5a0eec2078fa90dda09c41398f87005e01040bd92691f49103e13487ad120a0eec0b88f6d04b637146e486fd081a09bc1398f870de61b9c8c68fa51f4e0fac24c80530bc6473c262440d8dfa05c47b6802f008200f401c8fa51eae3cfc24c85e30a8909d612d86f1075209c2031cf771f120dbc13481711eda096c45388b1107609d41cc83b9076a0eec7ab8f971f5a00f4137889f131625c4914922d1f0248c42078409081a49c40b88f6d04b600f413788a112fa261c3788dc71b8649d415e86b90d7e1d3c145828d0f7a1efc03187d10ba60f7c32b88d91336252a93ac1711eda1bc412d8007015e0a3479f86bb0e221efc7d385d50dea3e9402787a6a4e305c47b686f1234548b60b88f6d04b600f4137889f131625c4378922d0eba1d5c938522d82e23db412d8f891f2e00f4137889f131623ac93a922d060549d60b88f6d04b63e2401e826f114225f44c3889f131625c444e899911821bc405e82cf05c6) (ReplayFast.packedGroup 6 0x3e047bb833507ae24147a7490d8522001c16048ed84b6227c455827300020a2241fc1711eda096c1378271005e010401e80390dda1bc47d28f571e7e3ea47d6855123951dae24092068bc30c14199841d1f01177e908889e8bbb1bd4293c71f0e75108e3a6832501660af220fc3390e3e30ba147c05f063a096c20f828d0d621ae41388421051d107e12d88a71152265c4cc889b116609c4359828e881f30a4613838118550e364be88ec851f02cc18e82bc83031c543c1416f8d0617a206ec0790535018e0318dc3081e05bc1f38f771f3e0a3c1c583eb07d20e041ea806301ba0e347c081711f0e3d5c7cb84050302227c4c588eb05aa3cfc10b8440830305c47b68f57007a3e1c12d8dc51b9206021c6c1711eda3d5c01e8f871f2e096c6e28dc90846265c44d818184ee06043788fa7083e3eb206ec40f1f2e05bc1f38f771f3e0f5403181711eda096c06e82d705de3e0479f831b071a108a263c68b1025108e45388b1107d10760b88f6d04b6371c15c8fab01660cf47a740dd82e23db4134828f02de0e041f4838907ce3ddc2078fa90a4e226c4cb88a7083a3cfc01c825b07aa3e5c4588f9f107e3e044518953121a1bb41f58dc51b920b2406e83271e9e108c2e884f71f4a126402985dd243600b2211c1711eda096c0b783d5081e3e5c293889b132e22c41f38f771f3e229c41f8f81051e0b0c164826900c60e041c4841d1e7e227c4c58859130a108c29585371f4a126402984c7098200b437c91fe884705c47b6803901be049c1b640dd82e23db412d816f07aa103c7cb8fa90a4e226c4cb88b107ce3ddc7cf88a7107e3e04147842307020e2420e8f3f0072228c4a9890d113e262c42c89710dda177c4c285e11f4a14dc06e80070ed61d0635c82908bc3014c0da45df82e23db401c8fa90dda174427b8fa50bc6178440b452782e23db40b7828f07120e042938039083a3cfa293c40f1f2e05c47b686ed02de0a3c1c5838104b637146e4827703020ea47d38fad0dee49ac3e5873b0e86177c38e850e89ef125429b84ae883b012c91081ac881f05bc1f3828f080a018c20e8f8105da3ea420782eb1e7d107e37b8740881f05c47b6825b1f3e3ddc18d921f11620e364cb84f682df05c47b6816f245a3eb4378828f080a018c134841f1e7e00e42938f97076a10742468f811f3e0e3420783ad243a3d5a293c1711eda107c79f803902de48b47d686f1051e1014134825b0a4e09dc44f88a1131625f447589870882085c4c28f570ba20ee48c687a50f7d107e20f8fa902e23db40b7922d1f5a1bc4147840500c609a412d82eb05aa3e5c7c08527234609dc44d89971162487c1c68f9ea347107c7d4806305aa3e043a4816f05d63e5c29381711eda0a3c202825b000600f415f8f5711620ee44cb88e7087a25d624083fa884347b444d441f82e23db40b7922d1f5a1bc4147840500c609a412d922912ea107c2108f971f023e7c293838d246209dc44d899711620ae405791a2a46305c47b68039234548b613483bb0f5a0e4a1c6c32106360e347a780731eed48a63fb828ea44f254c4864985842e3d5c7b183b903de06c24bac28f00c60bb416b842a8a4f09a40b88f6d07320ea491d8392833b1bd48ec418182e23db4373825b04ee09cc92987a682df05c47b6817b1eae00f41478385030205bc0158015080a018c12d8dc51b9225d47cb8f870a4e3ea491389851f5a1bf43fb844111d6262c44f887104ee067437985d124e526160b88f6d007a096c3788277113e22844c5897d11d621cc4c25227842e468e1778f3e8a4f05ec0b889751f0e3e5c7ab801500460a3c20280631eda096c37691ef113e262c4b888eb0882085c7b18f3f02be0b540768f810a56149a4bac28f070a499403147a7854a3dda207c1711eda096c13b889b132e22c490f82ed1f510e36182831b052e3dda147c06304d205c47b6825b071a0a3c1c8838f0d921b6c3d287ad002a05ec7d68f570de200f41d68277113e22844c5897d12e2261c2078f9705a60bb47c08fa90f7e1d2493b440f80c6370c03181711eda0e34134828f07221eb47d6838f02f63d5c1d6825b0de200f413b88a112fa21cc0b7840f07fa085c0ec8f3f0f4e066a147c06302e23db412d83e71f3e3ddc14782eb05a60bb479f8f811f520c6c3a480af09ee47b415e428f87ce3ddc7cf83eb07d20f541c6806304d205c47b68dc51b923e5c8d18fad0f5a47d4011817b1eae3e1c01e828f12ea3e9c6e1874092eb05c47b6825b0dce1c44152827712ea265c44d474188061f2c3458740a3473e7c1c6806323463e5c0b88f6d07521ed42428cd308123e048e7c2d71021468e0318dc389223d8a4bac1711eda096c45388b1051620fc18283291f021e847d547418c72498c2f3428f82e23db412d86c70dbe1bdc13b8fa711361c441528997114e0a3c145831b1f01103e1c6826902e23db412d8391071e1eb40b7817b1f5a3d5c378803d075a09dc450897d10e606640ec83fc871b05c47b683bb1f5a1bc41dc8f57007a0ed47cb839900c609a412d82771136265c45388b1081e0e343a0839707aa0f9c7cf8f77107e0b547c0490580be0a4241fc31b08120aec15c86b9000e0a423a0c1711eda096c3788399007a09dc44f898b12e2008c00a8f6302be0b540768f8105de1d023d3c2d51f0217547d281711eda))) (q (q (ReplayFast.packedGroup 6 0x13cc479c9371336245a476c991127123a62ed81df119b24dc4cd887891931a7441248c78bb624e44c88887043922ce38c88229163257c44b488593362212456c6870d5522ae1009199114f087444fc88f133e220a43fc1cb232920fe34c91e69073132c27747318c5a1a8a139c04104e5157634484b10bcd10fe31981e0883b1c9c392861c87471d743cd437f8ffa0b063ee882484db1b8c3f1873081bb0994393925680c709941fd83ef0c3a1c9c06e400d86fe0b047c48f9f060a018c7c781711eda096c1d1855d1eee10fc7d382af0dce20fc44d889d132e266445888c712c62304136837d001a002c5f28f8106823eac38586c306ba1d1c241841d1f5109b61d182c11f1205c47b6843f1f4e0abc41f889f131625c444e89991182226c4cb8977118e22c42ae8f7706fe3e7c18280631f1e096c35f86bb05763e041a08fab0f060d74231920904da3d5a21fc3a302e23db412d843f10721b7c37c827700823e92136c3a30aba3ddc136812706fe0b047c4830502e23db412d82bb1f020cfc7a7812b1e7e012c05e80ed05c614ac7d486ed0ed120e61d1855d0a4e3dda21fc3a31f3e0b047c4843f1f2e120c1bf925c8ed7264c2a3c95f10fd10fe1d1837f00c63e3c0b88f6d04b61dac7d686f10f5210fc1e28f57007a05d42a3443f87460dfc1608f891f3e121c21f844d19a51dae1d1855d1eee1d0638f925a8747018c7c781711eda0e6c7cb8f63091e0e8a2f0c48706b909b61608f891f3e121c136455d85823e240b88f6d0542018c7c78f9f07ae0dfc182825b107e226c4cb88a7118e0a2400483768a8f09dc1be847f82e6226a1d1c0631f1e05c47b683990742100c0f78f5684db0dfc1608f891f3e0c140318f8f02e23db412d83a31e9e09b47bb8345067e3eac7c0874d057622cc4cc88c106c109b61eb82a106b6230c4c5826d11d90e8e1608f891f3e0c140318f8f02e23db412d83a31eee0f5c150805f06b6486414443a38aba0dfc7cf830500c63e3c0b88f6d0bc20e641d08f57074622fc4cb88b111e6151c7c083411f56207c23f83d5243917861bf82c11f123e7c18280631f1e05c47b685e11f560d047c080b317ca22cc4cc88c10745178612d881f06c2230c45f898b132e227c46589770bc209dc002837d0d7e1aec3c1455d86fe157421f8f97074623044cc88e90879178635886b30f0515760318f8f02e23db41cd843f1f2d0e8e1608f89060a0d821bfcf9f00c63e3c2088f8106fe0d047d5833f05820e8c7c481711eda3cfc7a7812b0aba3ea43a386ed060a178435bc361118226644b787668bc33e7c16084871f1115767cf80631f1e10447c08407083b0b847cb440d913e262c4b8876687473e7c0318f8f08223e0420382df1f2d0dfe7cf80631f1e10447c084071f2e0b047c4830502e23db412d8f7707ae0a841bf8f4f06863eac38a828b114e265c44d83a305be3cfa1d1c1711eda0a840318f8f04b600e441f827307461bb49128fac86ff0b047c481711eda3ddc15080631f1e3e7c1eb84071f2e10447c0830504b6017c14488a71152265c4cc889b107220fc1b982df1e7e00e405682730d6e003a160cf9f060a018c7c781711eda096c1bf8fad07461bc43d482c108223e0419a8333066e3d3c7bb8fab00be0f5c38a8291114e22a44cb8999113623242f0837a8583018c7c7837f1f5a1ea40b88f6d0de20e8c182825b083a3e042ae8f77067210347a780b3058222d44c5889f11960df42f0c00504ed157620e8f8100c63e3c1bf8fad0f5205c47b683a31f3e0c1412d83d706f223344be88ad116e15747a7833d1f561d3438a890c8abb02cc02f8741058110760318f8f06fe3eb43d481711eda0e8c7cf830504b60cd419983371e9e3ddc7d583d700be1c541bc855d05210dfe0b88f6d0bc20dfc3768fa905ae17841bf8f9f060a018c7c781711eda3e04208876b1e9e0ce47bb841d07ae22d44c5826c883b3e7c0318f8f082205c47b685e106fe1bb47d48305083909b635a86b104b622ac465828b04da0de23b5c76b02e23db42f0837f0dce3e9c3768fa901de17741a7476b8bc20dfc3588f9f060a018c7c781711eda096c19b833b067a3e047bb8f4f08220f5c02f80b30522483416045e19f3e0c140318f8f02e23db412d86b9081a3ddc1eb85e11f560cdc19e89791f023d3c7d4841100be0a4445489991166107620e897a8bc3018c7c78f9f0e8e3ea42f0840712f5178618281711eda096c2068f770d72018c7c78f9f07ae1d347c083351e9e017c14888a9133223243a38fa90d7e0de41cd897a881b0ccc19d92491f010dfe7cf80631f1e1034384837f07ae3ddc19d8fab0e1617821bfc70906fe3eac19d8f770e22178692d8fa686ff1aec7cf830500c63e3c0b88f6d04b61c547bb833306723e047a7841101660b0445a88b31316266446588f506fe0de43b58175073248d47ab440d881a3ea44bc85e11f5525e67cf830500c63e3c0b88f6d04b60cdc19d833d1f023ddc7a7898507ae017c45a9223052117862068fa91f3e0c140318f8f02e23db412d8979133222cc4c28f81066a0ccc7a78f7700be0f5c2f08290930b096c208921e92f33e7c1828979120925ee4058f96920b207c3c145e19156207c4c5897b0f051036206880b1f2e018c7c781711eda0e6c7cf8407060a096c13b889b132e229c45882bb0bc2) (ReplayFast.packedGroup 6 0x25464c8898e91a3264446849139336244a48fc99b123d233e4cd88ce9287267c4a148df933e237a47bc8f712fd253e47b896a921f23dc48744cd92a61332499c953126521464a9885090e725f443946c3932e1b0a41ac997106925364cb897690c3265c43046c392c61b0a4a5c9670d8525264b286c28caf254432b4947929e195a4a2c94d0cad250e4a486569227252c32b45ff928a17fa488c9470bfd21364a185fe899b244c266484792221332033c84d00cd003e423800e907b20f400752158e92097c90a5301838a089e34b8226a5ff18b4351c6910d4505fe1dd87ad02fe0fa41c952078c6e1a2490351918d2e464225bc68b096d22ce34e88b2a4931a6492452d78c7e4b5a456c69d115914d601f85348847097c2114c2f84ca30ba7a6c2671e993e363828f8ca3eb09a48fa51af8d3a46ba3d0c2670f4109fe131827e897f126425f44c5893213123d9c5cd0f65060e2e78182853b099414e429f84ca0a7a356c6990d591aae34c86aa8d531a6435446a78d321a9a14dc26505350a661328298852f099414b45ed8b9217b22f3c5c90bcd17ae2e485ea8a53127429444c189321302261c499098515fe34d857e8d5f1a6435744db8936136a167c267059d160634d85808afb1a6c2be45838d36160a2c2c69b0b09208e34e8822904f1a744134f6d82e23db21cac26907290e5e1348396872709a41c9438f84d20e3a1c8c26907214636134918c846f1a7c11b42318d3e08c2119c69f046508d634f823490531a74414521d8fae487220fc265083d46b631d91aca3431a7c8d052fd839207f2279c59709e508e634f8238a5f7134430e52f9844a194c2b552f7899e16ac28a523583821cc6316869103c248d439852f58a3e1562979c043013d4bc60e083e2896f17243e284b691671f6c45952ef8fe20b02964c19125914bb634d84cf0c394bae141908a93271a7c4c949098ed220de41b89089237246c4c0887d03b524de49b899b10f2076a492c95f1249263647984ec820f26343f241038206041c01652618a22143c37b9260a5d3072c8ca52e7a346076a43fc699047e21fa972c697037a089a971c67f031e472a970c18503b54b7e3fa87f30db9261e3308671102d24664c889188bb317140c791cb238e176244bc897130e122a961d2c309152236481888ca5bb022496dc67f031e076c7d591caa5b310c440952d7839608ec04e81fc9197262c46552d5910e48c40ed52d38fd611bc92652118d3e133c2d59210a5a31d9440a44f38e5e021c25084f2835318e40d442c18d3e0b02967c5c50bb14b3606b821ea59706f40c6867f25931ee447452c78cfe4b160c788e8a587221447d52c18ea249aa830d0611fc2085c8a452bf899613c295ec92710c94a1e3409286a57709248eb48c78cfe231a95cc197118d4ade0cb821ca56b224c46d83e29087003c4a9884283531f240d452b38dea1b72958c1bd03bd17a62e4868b0bd14abe04181e0817f1a5c23d80be86ff1a741bf52ad83fa07341fd52ab8d2e11dc05f52a98c3207f2433c88510cd24f64af893c90db240c43652a7a46221a2493c99f124d078e3fb844b1b85076e0f185f303b54a9623c9294a5471a1c938c699047e49c2950d23111f94a7e2e28625032e1ee433f85daa40f1724903529d81ae163409f455d8b92157294dc72f0c5e021c265859109e11796346880e896f12dc2f243ab8b921a2c3e483aaa5331b4c01652638c4e498a94bd1130a663f420d4c5c90d1606a287ec35521f94a5614183e2917b260445e52939f56077a8e2c1dd10f71a0406b887b238a086a948c7b510254a3e0d581a300594a3634f81d5041e08e2945c207086e063410e52898d16205a943c0d704354a1628f8672a5070684016528187ce0f4a93fc1970cfe1ee4463527d8cfe49ee0c781bd11d149e632f8661085125be34f896ea4ef1a64938499d8cc219644ce498d8e6e263204ac099012a00b293ac69d0fe20b0246cc8d911c3266c47052738b8a12842eb48d7933e235a938c63d0d5549b63c6926a9283267c4a085fea4d71f5c3ed86dc8bd318e42f44901920624024d0c9a1125b26044965269810a0782932c451098f1f242635263831e077a92cc6991159495e3e889f0a4a7111c249524d86e246920d4c1a90bd148962239224a32b1a7c8ca46298c52166c351416f8b9205ba44cc9031131492634285b30d5148f63388812a477224c1ef88db9322236a91ac9592463264443d52298d0e48963fb8812904b1a7411986711049334e0e0846d2449223e669888ea44b18b434882091f3e089a910c7fb0ff21b7290ec5cd0ff21eca90cc325229920ae34e87fd10554846086857ea41b17242f45207896217928ffc5c90bc9479e0de862703bd472e10384350439468e10e8fab910a21e27d4c201037a229c1134f9fa34e077a269c1bd127102a6269861c814f029c00880a89f1f1fc47c4c68710251cf637a873c9eef1e343c986dc9ec70214277490d8cee17140de862d0d2e24327a7c18f118f17144634dc58d3a1fc44124dc3870210a2669c99f12a92f9634f899d83aa08ca4c9c20d020608c2474c6270b8a23a24aec95d130f257c47f4985933e26724bdc129043525e6107869f232a10a40e781d5072525be0ea919492731a5c22d8209044d24362ed89371336224443c8957044a077409886a291eb)) (q (ReplayFast.packedGroup 6 0x204c9da8814a83b042c11a54118d0a50427cfc18f0c4e08047cf541b8b5a1ab2a0cd1950c1249625a4c1c1037a2d22a0bc10b046d20969a686ab0c0e1824412534d8cc2197c9a688c8a82b2464a09c7e309d91abe31d85b50d5d17fe34984cb0bfd041e31281070bb54b1633f81c1258950462d986aca81f18cc0429322a71f0714a0748b191622372819c67d09424e3a817d033073640baa07c46d24ad503628d8d149f3f07147cf9300a7ff132c9ff48d391a60ec2a05c6090d5544be89787e322555026a04940b08fa11cc5f3540b979611d464c5409a81211bc23d8bcca81311dc235847917fd2cd63158b34a80f06f47cf92e4a80b014c8f55403810a1cc2a00c3711a7d4ffe0429350a7fb07140e08afc966b18943198b3489f3141427c861c9b1f1c7438d861c964b363c59c862b0c6618bc5924d8f8c42189c3118b2496732ce43168d8ea62f19f429f93170bb54fee9fb8cf6a7ab1bdc9ea53f984e2177e2ef8442a7ef33c44168cf8a7eb07040ef53f389424b3a9f8c1bd17e14566059830b057124f6161842a91a724f44695067a0ce17548ac53ef838223661b8846f0faa4b4c46c83dea417482c46053ed831a077a9f5c885043d4f8e0de93e326a9239610e888b11c94fa644793c2836f020c0ed41b1836e00540d853e7840e4b9a9f2d1e1017d4f8e7d48892a43f469c9b3497b837a0804313818f0cfe487c2ed8935127e4784446897b04494f864a18882a7bf1ed498153dda34e02fa9edc0d7019e4f6625593d7921e003a9eac6f510214f4e2ba85bea7a3101c21e53cf8cba1a9a9e6c8d710ed4f2e03692f2a793127433953c781fa08929e2c08702814ee623e93b8a78719dc35153c18f6a48929dfc67726e64d9a9dec61b04714eee23b93b981ee08aa9dbc4710451078e10781e2a76b1bf43e553b38dfa4ec63a886dca75f020c39853ad93464d529d5c7fd08514ea61a2879ca6cb03e49b2856ca74f194c29f53a581f204f29d1c0f904494d561049354a743020c91a539f921e22923c5c7910f161b729ced20d23fe203c0d3939b8dfe130a9ccc7d10fc94e5e30d88c8a72b12840cb8996817f080405f53938402089a9c8c4db0c394e3e2eb93170a814e3644191e1124e4dae9b58224a717478411453898e0612fa8cdc71d23354e1e267857ca70b080410e53838a36250a9c0c04f09814dfe38184c4a6fb03e4114537b899648229bcc2390223044408a802c920701cc4815377a68e205a9bac7f70896205a9b9c88f0d454dc63f390b18eca203a3d9c38b0f651c1e38391eaa11f16643515083a162423c1529082a6db4db42ed536fa59e4db639b89570d454dae2fd856aa6d3162c90452d1a5a214fa9b3c46d04124c029b2c65304494d8e26785bca6c3221410d535f810a076a9aec7f710294d6e2f68085093e13bc2fd8730a6b3185c2c2533381ae4cca9abc66d102d23d6250867d11ea4b3a9aac47525c94d4e02784c2a6a306f407c81dd269f48c47b7534d8c3608ca90fd21f0bb54d2e31d86aaa693127c0c285e6a64f18c43da85ed093e4c9c27753478cda156a9a2c7dd10454d0e3ee8828a68314fc99fc92311114cf603480a0a67700740d653398ffa232299bc92d112902a603880a8a66b154c02784c4a6671a04442891f04364cc6329853aa65f24dc94f43838fb20e0c3d945ff8bfe476c278532d841e08e2995c04501413dbe449892b1edd4ca641a889aa64f17ec0f0457995f215e42945325899e15fa291c5230aa94c8e0e081e0a643132c2b5531f9efe02820e8c1d703a14c760de82010449201e4038672a637478411253198bfa07724d0c9a10ad14c5e491893a931b19f4250898d259d4c5631a9258a62719bc2c25311819600b2987c70309854c3628f857ca6171a1c35653098ca615aa983c1cf030523ce47984eea60b2be43ce53038eca204297cc7f1104d210e421894aa5731f7446452a58d0e493e31d86a6a47f1be4261521f919a0772907c6830c6a1a9a904c51b0ad1481633d92fea3df47fc90681ab0985473602984c29f0f3e1c06d51c98d0a1a9a8e1c1c124c5467633f92ff12b23ea691892629f0f20f442c4f7f808a01242f3406f83ae01bc30e41d183a200b229cc5390ad2249c48e4f6f8d264be27a7c67f257127be34b8fa8933f19fc7a7490b8dde242a4cdc25f2409266634f91cc932f17148e449918d22470a4c7c7c113dd13ce31184f293171f5495249058e1624124c0c309249d25fe0b88f868c531a4431442738de609ca42ec26710b925f6370926e89ef1bac27b4977854e3dba4b5c2612411259e1558f7e92cb097c907496384be487a4afc25b23dd08a634b822885130974144490384ca46721bdc26106f50de6130837886fb09841be437784c20dda146c25d05190a4612e82908517097414542bd84be0af215cc25f05710afe12f82be8577097c15d44ab892a12aa256c495095912be24a84ae84e3096c138427784b609da2b5c6930ad5176e2e285da8baf17142eb422d8d2e08b2112c697044908ae34b822a90431a5441045718d2615c22b7c6930add15a634985688adb1a4c2b6426f84b609ba46ac90311a9222e4af888a907b262c41e4871931621c2427c98b109d25264cc894892a7266491f49079332241a44ec9991139019e4c0806692472604491486b930221aa426c9911099) (q (ReplayFast.packedGroup 6 0x1a2c33a8dc50f9a181c3f8882724ea47ac5b6849305f60c0c1fc875d017a49ac16780ed048205640b0926109c6293451985951471138e592800d09c627744db80891461138e34886a312aa255c8f08737139617142eb89cf141607149b3894109c628424e5ca0114264d9c4e54b6d8416114c40887c706de009493c87f1104e37141b2836b16da0c043ae87a1004e49aa5b6d2751b8a1f6c14c8453290e082c40887c70d1a1a2c8f5836f24f21a1c33087d70c2e186c30387f1104e03b401380b90f1608e42de850d131f3e0c4c749e38c424db24c7c49107f2420c5b38c59189230dc6428bc3160a11ac7cf40258d1a1a2c012801704c6099c4c7880905f60c041b580ec931f098c0148017065f0f4c1fc81ae84170dbc2299275131e1a2c343868d24f2082c012801704c6099c197836b13c627e2197d48101da0be2105c20b08a637143ed9275290e2db464a832f06e23d3c21b8b809e9f415c5b68453041637143ed9487192a0cbc1b8836f131e49e434686870d1649d4a0087e328fa0e841ff8f4f20d5415e5b68453041637143ed9487192a0cbc1b8836f131e49e493a8411080e5004229836f131e49e434686870d1649d43f1947d07fe09ac82b8f4f83de278c775c36b0925325664a8411080e44ca64ad169081644f2197c45306de263c93c9275065e50025e4c86d12c10cbe93a8cd116da37143ed8453290e082c4c7868d0d0e1a2c33087d70c2e186c30387f1104e27ec61f91970e5e204467287cb0e061c14289850d05f605a4a188239065d2db6229836f131e49e434686870d162a9e229927529160daca404337847a08ca105c45306de263c93c868d0d0e1a2c93a820b092652041ff823d13c60cda54ac3410531278ea45837113c5266631093e8865f33dc5598cf119d233bc1978be0866f500466c8ab319e233a46778be119a20cbe2cc862b277d082e15a845306de263c93c868d0d0e1a2c32e87f1104e1dec6e287db0fae185c30d860724ea0d4419b836b05ae0b443d08eeb290e204400d80130046009c06187cb0e0606d44cc857f0b0e1704289807b0922082c19749f58d1a1a1c34589e39a262e0455d8d192912345a45ec4371e9d0cbe6688cd917c24d9c5e4889510d622f41978aa716da3254198c0d702850cbe198832f01ee0a0c54a498f88a6371430387f1104e4ed440a8751131e099ca3b84990bce0b5c4e9c4531b8a124c0f7944e931f0dbc22984251b8a1fc441388150ea2181c9da91df28ea204c3ed860d0c3649d434e949328ee513c0108027093a19cc10a823d092608dc14e833d131e52341b88a0a931f1f6c4c789f513c642344e9549393f2114c93a836f084a281c1b8948ca0af43141d09056a9231694353548f84964962a46ca19143651daa45ccd9170e34ec69b8abf1a5e52260cb943691ab1ee446a5487a7aa1ceaa42c4910465520e0c79436a903124c12383fea8ef114c6e286070fe2209c9da881523be4b029f5d3eb11212f26236846b1791513e30387f10d16513c8efc68b0f8a477c8ff544fa89e009ca3b547fa382087aa3ecb811a2e235694f8197127e23541d9544f8d161fc493587c5289e203aa3dc2ab2169423623582832119500668f940119ed51e60e094338c5a50caa3bc607120651d4935802128e5513e303944f23fe1bfca3a527f8c4a49faa3ac029005649aa083c7b9020d240e00b801924d5088639189028433086432482208fc31c6c3f05473835a00b424c85e6a8e315b4a37c6450d4551ae3458dc50fe2181c413946b0ea249aca36c7c50dfe47faa35c7f10d16114c40a5221904e20a43ed9220a8d3013ca33c0b901d9519605e80ec899b125c38784cd12d21cca9ebd3d70959518e02880550bcd0a7e14f87db0e46208a1f0c25d04c20f824f9c26904ce10944f95461912a24b4449869701f2132c426945f8c9615aaa2ec797235d4d8644880d70d024d82a2dc63303bd513e8ff944f2419516624786aaa8af37143f887d70fb61ec68cb88148f5f0e443d887af119151562149453841e0942a28d20d23fe05eca27c0530359513632f86610855512e345920ca893035c2cb813ca88f19bc11c455d8c6e1572a22c7f70ce5510e7ed821722615106025804f0bcd26863c084cb0a3626844104103839e040c28bc1cf046e08d40e98516821349ac4144105820a04240165403a44249b6464926d104d4d362cd9402a05f1ccc4a788a4920f09042494863841e08d22b1c9592409137e3f8902f102101860e087d10cee17143168691031e470c1008f9f10ee21e4918847723c22504442873712b2089410d92cf2786158c03080ad007604b426f8531020212ac4838862a05f203c247934c8daf1b5c3e5420ba05e0e841ce9080839f082c0e78232a87f4e7c255530784164c1aa1ec6210cf622448f088850e6e255410d92cf0a621a8a9e0c68d278150ee34694398ef22052a1bc6210cfe166406b86a31322255c329891f0e6e14fc9ef85daa7b703549ed48d38f724a7c0cb843706e2234aa1ac85112d150ce0c6867b25274a4c94554318aea16f2a17c04301d950b628d856ca8570bec1818341017a0a7c167801d072610a2a14c82d1681509e31981bd031a077c43c8737253e345a9c7d38f11624d9aa12c2c30849508e3fb8428a84319b4413541f84220e4a9f8c1c127e14ed66e287f10fae) (ReplayFast.packedGroup 6 0x197400588271b8a185c93a87af0f42004c01180c3036a15fc2e084dd140228443888a1321aa3f2481e821716cd284e271902f2315284685b9103208e0e9c61f4a01892226fa4ffc3a7208d27f634687751029276e7b29091054642124ebc9d705620a947b949d7a20e0a8c7c849d5808a02924dfd07f21120a9484f49b38fe23714303878d23be114c9ea86df0d8e1b8c00587db0c2e209c93a8777102a2044343868d0f8e1c0c382836506d60b543ce944d0f5e26cc4ea85750b82144c02189bf004602ac0da89d713b644a480d915f220a41a4152831d074e309a4edd27508a61fc440a944d0f5e002c4ed900f21e2415419383a7192d276e22987f1102a1a343438409154d275e86190db2006435c190921493ab114c3f888150d1a198432e8dc50c2e186c2bf80b9137e0044a42811a91e315fc3ce478d8dc6002c2298dc50fb61f5c3f8882724d61d143a8875d0f1a2054408944d0d161f2c39d83bb11e126fe076830091e31f2c1e588f11367455c893915b21aa440c18d82a5186d23c63e583cb090223c48af912b220e102418d8ca691e30e6447889b30dc249444b891f11396257c4df83cd208d272e86b8409218526fe152827093674584204912c91e310f447388f123da21249289161221244b44c7c31b05751b8e6e287f1104e49d44c786c70dc5263e2298dc50fb61f5c3f8882724ea49ac8cb8815102219843e3870528560d9414c49038f6a4b1a371c7db05320a743c6802487b30a9415490ca818308bc060811a865f15342de420b83da027a012c01f004249aa005c20b0732114c6e287db0fae1fc441392750902009440a88130ea21ddc3bc87b50f92240c8f583cb24ce002c13382d705c6465c1fc83cd065e282c1eb83d90dc6263c4ed89b3258e26fa4c7c2a505524332371d15320ea43b48b491811fe60a84379821727f10cbe93a8dc50fae1f6c22987f1004a20541058a1124ce204c1e587770ef21f244138751120647ac1cc8481065e446488e91112182010437986e327a10cbe3f88453004a204c105881500160b5c1e68dc50fb61f5c133919705c649d450883cb0732120419790b920723f1c10b89c4865f0cbc450838d131e110c9e88fd3042e412a4c7d0fb055e2782271c03d008200e47de432f8dce09dc138803d00720abc7dc400ba4ea37143eb87db08a61fc4012881504162844933881307961ddc3bc87c9104e1d4448191eb0732183434e848100160cbc87c90f521e642cc4c790f6865f0dbc21288150eee1de440987c923d60e64130832f09c6431c898913b0dce0a9413993f9113a23041e69059288602ec17780ed224a049c1b144e387ae27f420390c5054a27544eb9196865f0dbc212913d192a27fa005c36f08a6109493a8dc50fae1f6c3f88025102a082c508926710260f2c3bb87790f92209c3a8890323d60e6430b86070902002c286832f09c6284c4e58b6d21d9272e5098a310816272c50090e894631c445098a31164a1b9c15288a5129e4594272873289c7138c7a7840b0822442a7a7cf4f1396280485e49cb8dce272a7a7d10d1403139469644e3a23a444450090c080170dbc2128a110ea2138c0058c9513fa2db41eb911d140244425b6d1692302280637989ca80171b9c4e58b25113622748f681731182002c208910b054a0a3c80f85750f3a0c1419e835d2285002e50086bf06f20df400582b9060a1e742ba8b6d07ae0a94147901e96db442c190900a964b1b9c13b827100820a948864a01857e0aec05983050f3a15d480f831b2015272e205843d140223ac47391f123da09dc00182be89c728443a88a31081610f44e588eb11ce232c8f682bf0576002c059830506ee1e742ba84e3200d28c686e90b9142710444ffc3d713fb27f44ff91969423099414e8021232d272e35f86b9081610f447588e71196488c8f6837d06f2002c15c83050f3a0a642ba84e32176401c14191e489c70f5c1908ffe865f0dbc21283cb073212044e584e30d7e0cbc870840b087a23ac465837d02ea0f34821432f8d7e1acc2408a0122e2459c020841104ee0cbc44d836502e60a641bc83d7221d280635f86b3081610f447591f1119609dc002837c939746148bb90ef00821bcc13b8c9524b9263e203843d0dce0104371c8eb23e209da271c3cb0732138c1b282ef05320e6424083cd092242ac20886e3116a22dc8f8838d087a41bc8b890e1007e1b9413b44e38902138c875915122ce0abc2058c5889c71044197843d11ce47b415d830506120c6c14c90fe865f451c87082af18b10096105836f08a637143ed87d7004a0cbc271919707962042371c2bf057602bc18d8fd489c7082c19783cb04160cbc93a8dc50fb6008414e827b0d1a1a2c13c91eb08a60dbc93c839910220ba416e82f524ce0f2450d8c9509c61b8c2088407224643cc1eb82a913ad1b8e371898f2216450c8359165055217544ed498f8f52102c7ed913b20b2085c01b81750baa2622271c4e3227e102c8b744e38822101c89c432f8d16082c1b784530fe2209c6e284e30ea220243bb890328ea0cba271c45306de082c01292790d1a1a1c34586611b8a1f6c3eb861b0c0e1fc4413927510221f1c271801100260064481878b0eba1e3417d8301053e0dac021804f290e467c2de92610472263a271c20b08a620443e387b506de009493c868d0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c21882fb06ca10ac73f8fc10812313a7e0c4311ce61994331869f085639fc204846917753ef61fa82529f6f05146d747a38d361a743d14f91828e39323d1c75d0e461e8a7b9c69b0d3a1d7438c87a299071a6c34e86990d3e2f1c6468c83187603f46ff812101d2052c63d8f718b163a1216fc2d91bba0b8c16f8d6698af030c3d042d998ae0b7416c8d669ed311ec6224de7840219ec10d4c7d8d361a6463e858d18e931de34c869f03ea094a62bc3c318ee3da417f83cb18ee37dc6f58de304f609e433286630cb2180c1db83c9085a379c6ed920d0816315c2ea877923d637c27b4c2e905ca359a7b3c62127853d3e1df881698631a6c34f8bb501f230c26b9c69b0d3e2eec07c8c549acf198c32c88149ac301a408e4c958c22184c30a86031bd927f64fe835a98ef0bd41788c76990f1c8c6174c778cc61964613c3cb102d2de601c826e87bb1a6c34f80c300e604921edc3dd0bfa0f6a5b6c03323152c9603c80730afd27fe38586e7205e27fa508c7510e4615d49d449ff8072462a4fed20b05791ac635886b90ed1214e487885293eb18f4124924893e7132c2c7856a93cb0904a0e49e18f5a0e4a4efc043028a519a4ecc9d91ac2163c6b949d98b1616546b349d78a061be402484c493a716349d249bf8bb6471c94349b38c4640ca447c073053d20262f785fb0d46223c113478d83aa090411b46e38fa21cbc3f240998c7202640d381fc89bf0b3c05e8302803f012437c85030985002e6e287d708a6002c408801f09be1b2c3f888150d161f2c3da92750f19002e4d9868d003e137c3658dc50c36198440483370d0e1a2c33a8499003200ac01380210016114c3ed87d70fe2209c93a829d24ce26fc3cb8365236e124c1cb82470dc60fe408e85bd1f0609fc8b1901d14223e8a4dfc01f09be12646e286070c2e1fc441387db24ce26cc34686d908a60084013849d0d0e202430d8661066e1e744e9836b023615fc2e08513005649d43eb82d7289a0e5c174829d001607d44df89e093a7124c12381f513ad20264d9868b003e137c01588090cc2008400584531b8a1f6c3eb9275053a499c1ff8a5b13a60e5c8db802b003206bc505854f148626ec4e289e113d2063c14187e3209d274e0158019035e49e41e98a1b05ba44bc4e2802b003206bc24c854f148626ec833818f081241a24e8c39707a526ce4d9869d003e137c24e8dc50c1a1fc433984990db200ac01380210016114c3ed87d70c0e49d44ec93b50726179c4e9836505ae0ba414e9267084a085411e909d211226fc849831b13a127661fc89b293af046c28989cb8b8215fa4d9c01f09be006401580270042114c6e286070fe226cc263947293671fc422988130f6a007c26f92750a9d1e361fc854f9486282c4dd92c51389007e00f878d04ce114c13180170d9a1fc493a836b09260bec17c82470a9e131c1ff478d84ce098c13286cd0016114c6e287db0c2e181c00f836b05f2124c0ac81610a1e1ce43c68aa713bd007e2298dc50fb6521c229800b0f1a007c4ef826304ca09a415782a9216d007e229800b04ce09a4212826304ca277c00f90c92186435486b90b70636272c1b289e4803f1e34133801704ca09a400f82a513ae43c48829103013e10241fc81f113fe27ca3c6c26704d21094131826521b2441c8ad915f2256102418d89d913ca0a841b2914089bf002c2298dc50fb61f5c3f8882724ea26cc24994870f1a27f44fa879728ae19843438a3109be1b8c2db8b250f8e52047c19163236e0e42592c4531b8a1f5c3ed8a128dc7185c30386e294631bfc38188108dc7144c28681670b79137e22989b30f1a37143ed87d724ea2db426f8b252901137e3f884530f1a27f44d9849328ae1a1c33a8dc50fae1f6ca358a310dc649d450883ff04a21f1c8cb84de94230fe40fa8aa7187e32143dc8a1096db114c4d9849328ae1a1c3f8878d13fa3714a358a310dc649d45b6948107fe07d45538c4115462da463c8c8b2912321a5b6c4530f1a37143ed87d7164b1f1c5094aa7954e0abc15482b31ecd2a9e55382b1054a3dc24fac4531b8a51ac51889f4954f51ec7b44a318fb61f5c5098a018e0a0f2c3e549f59366114c6e287db0fae1fc4413927513ea465c17d881510221d7405e86610d1a49ac16787c7085252041c9801501d927d622989b31b8a1f6c3eb89f51402284e8cb881094031fc441387c724d61d4418149f588a626cc6e287db0fae51dc8cb881110120c0a4d9c6e30016114c6e287db0fae181c3f8882724ea1e3436386df27aa477c4d989fd232e0d941b5881510221e7433a86870f6a1f1c38187050602280451889f5142528c688391111fae4304890911d231a14dc8278217074e2de24fac68714620a0c4fa8cd09463325c5578b73198232e4a448cc29403114c40887b50fe2205434386750cc237143eb9275140210a41c9918d003a00545098a3108a61fc440a86611b8a185c30d8607104e49d44fa8aa715062dcc5d782830e5e2e64289850d013e15d419b8b5308ee03dc8064aa7954e2c941418b6d1aee065c248903096db035c56b819720a214dc8264b25955e035c65c4aa7954e0a941418fb5032e3302553cfc71f6e0e9c7e84a3199a22acc6748b7b192e035c14184911f81284e61f8a1195422d9c6448c8518ee16640cb89e29403114c3f888150d0e) (ReplayFast.packedGroup 6 0x2dc05a868f06be31f429f891d124e250c3f587870f061c4c2b54c7d8d361a642cc858d1b0915466db8ed30a123b3c1af859918f900160018399009e154437f84c309ba35cc0024003873209bc0018270800b318437f804f0aa2130c002874d113647b415e80ab01da213e093835e800b3b4c42780049ae71b9c385902f04e13256385873298c31a6c34f8305061a0c4c18c8e971c0e01cc05c8124909f13f4767813b06bd1b7e7658f051b8e3c5a002cdb70a063b4a001c6f10dce1bcc35a86b30dbe0e640178003000a00cc01e884f061a0af445a88cb18c23c1471f8f2907823bec205837c98c315442618c6124aa3ccc00f8dd698c3369c2818e42931f096c46188bf23e247b4139826f04e2000c019803d0dbe1acc37386f10dda1084171884f061a0af2427cecb1c623b7c2a885e3280910864c78f2c881b052416f8deb07321084427826f113a2304244835d060a1032427c6f11bee1b9c6f986f31be200cc01e8d9f109e376a206c69b0d3e0d742068362884337ac1cc869b0d3e09c444e88c109120d741b18305081b0c6409381211bb1052630886130c2a180c0a48421081a0b546f6444f80be0cac62f440d87320b7c2108c61113647b40a4844f081a3b1c64a828f1c260cf47904c95860a35cc05982bd0e9232541778f1e881b0c14630889b23da48cc206874d08460af40038c5f1ae7384c19c8ea2889f0e6416f842118c2226c8f681490d361a7c6f78ec712c63c84211844f1c2530a63cf8e6a88430524773428b880a10f20a4c6650cc60524215842905860e04144c69d05120a2c210847d18991086145869f17710a2e34e869f08f211dc5e342898d3a1a7c6148bb508f630ea0a4c2df0732052414582d518c2226c919842118d60c1419983351bbe376402f828898d71a746b98c5d1ba211f46354dd19ae61a7c5dd4d739ae611cc6354d738d3a35cc34f8bc69ae711d42388c3a98db11b4655442187aa320c4fe428b82920b7c1cc86630cb237941718eef0dda09c444d9233084231b474c828b07ae3b841dd881699071a7434f846f08da2f1a145c30505160a2438a805f1de20d0c7044c6d87320b8c77786ed04e2226c9198421114a21241a0926f1de127f634e869f17763da462e4421817a1e8477884211d320f74704832d18d5108634d869f0e2a0ca4146805900be0494704414985be0b641cc869b0d3a05246f28ee505f63af42048421113648cc8f68dc71de21e7c18282bb05721ae400380b3051a38241a28e988843096c30886130c2a180c139826f04ea3ba401e8ef30aa24954719414985be0e640a4842118c2226c45291ed109227f4636832318d531b6636897d1da531b66358329065a3a5c20f8e0698d71a7434f8c2b985630ec23a8bb493fb27f46e38de305de3b5a630c25b04e609bc1388033007a1b9c37886ed18c2263c1778df11b3e376c4278df688431a7434f8365081a108444d82710dda27f42048c4f989e2eec2348c5c931f37447238f371e4e213e2f189d688431d34182923323da108c6e382bd1c1e001c19c8c5f1d3d10366f182ef1dae0cbe3768747081a09c20a4c2df05b20e64210884f0292378c1778d6682930524077828f0642258c19d832f05de377a197c32f0e923ac20a4c69b0d3e263c63583011c36052419e812098d71a6c34e82ef1bb20cf43cf4c619e5a0bbc6f949fd9e1e0bbc6f5498f8eca1d244b1830506760cf4197484f8d361a7c6fa8edb1e5e3c4c17786e708123cd41388749113647b415d83050642387c227c1490241108616f8399084237d476d8f1305de102479a87490dda09c444d91ed0576263c1908eb5083e387a210c69b0d3a1c643cc86c70e750cbe1978e1b1c1e380c3768409131e1084138432f81660a3c15e8eb1116a1bb48f8827085bf0b6433286631bba0b7c739884f065e27f4748844f1cea0bac1b3833d1cf610ac73f8dff081235cc54b444f98620d442274c318e321a6c34e87510f3127f61978e730cca198c73f89fd1cea0bac73d842b081231624fec77b0d361a7c1a8834b069202e40398f910239113e22a82fa865f0cbc6418e8d1f8d0cbe739869b0d3a1a7c240844f065e0dac090879f1bfe3a441928c3115250cbe739869b0d321a7c73a82fb12c63a443a6830d18c204846ff80b313fa04cc1978e8498c30c343a6869b0d3e049c07089fd06b6001c05988c31bfe488c09280731cde317e38a828c92c71a6c34e879e909f213c16c8c6b1bb9213e16c86990d3e213c1fc8c60909f0b646ee82df12c6320c18281d91ce60d9c73a884f18da317a427c1270e920d7c46188bf109e47b415e8003000e02cc0458fb71bfd258e16c82df1bba258c6358e8d87ea19943318e7f18de11242154c6f8d3a1a7ca04496385b20b7c7398ddd12c63a3462f82f70cc6199449e8f711cf531b61238e4c98d73a2434d86110d321a7c3018e4d04a203a40b081591d0a14546d784eb18de31b42c58c6a9ee33a2430886990d3e180c1fc8e4d04a239fc0b0815908123a1428a8daf09d6314262fc2d91bba3a341778e7505ee39ec2448c5e98c309547264c5f8d361a6434f8c6318c2393412a80e902c23dc462f49639ce61d947e08e7b089e112417589631ce93f1e34c869f04a639324b1c69f1cfe258c234845d1775258e182869f06ba22fc8f6896308ea2ef27e0ce730cca)) (q (ReplayFast.packedGroup 6 0x15441ad88bf23da0aec1db8ec71df2102c4b2455188aa09c43318665127a049c34c869f07f20aec1288e5c8843115413886630cca24f415d8f00881f103c162827106ca0c14240845500060e6433186591dce108416e8c2688431a6c34f8e7f16f22274460924506b6384c0938135023a01a46e0440f84e211543318665127a0aee34e869f07e627f46418bb908ea313213acc31069909c613884550cca198c13a893d0aa109d6138827506ce313a13acc7f107509c641d8bff08aa0e6415d82750d3e09c42108bb508c2103a15dc2bb0cca198c22a842b0aa2313c63e8e5c85770b5c22a8d66851f0a3c18b82ba851f0a3c7734c4f98be39725ffcc4f17fe1a646ab4c4f97fe1a746af8bff105a35725ffc4550cca198c6278c5f18c210a463e827517e71a7c5f9846908c611745f34bf38d3a1a7c5ff8d0708b62fca5ffc69d0d3e115c2308bfe994b2f5c2308ca298ff115413ac2751dcd31f634d869d02d6054c1b385510f3e3c8478c8e130aca31fa630cc4f0d321a7c7de4c5f8d321a7c12a4c4f88aa396c2428e5c977b396c72c84831cb9263e14d896780421b724a6d1fd01b1213e16e881690771a64631869d18d220b463346df8cc6196440945518d3a1a7c627869d0d3e10845de847518d1108634e869f08b611745e343dd88f611bc5fa432f8d3a1a7c6528bcf08ea32d216fc05d18bd0b662368d2a85770c1419683291c120f7474c428f860a0c641898e1307ba3a8a145c47108e630220a4c723053502de34d869f029e048205ac32101660af2001c455000502ae243835a800b1a7434f846708ca11645ff400385be0b641cc869b0d3a05241a88003000a00cc137889b113a48cc8f688c1015602d41818df5186237cc19783050f3d02d616c82df0292000c0028399006609bc44d923323da227446080ab11420e3434d869f017a02d418280b7024e0d5c09781211c3e383c14587a0816f0524001800507320b7c019826f113648cc44e88c105b247b405580b5060a1a6c34e879f016d09d62448f0084e31a7434f846708ca2f1a05bc149000600141cc82df006609bc44e88c11e2609c41b140b586be1a6c34f8127025e02d409083431e263c84241835c816b484c70740ab86a2096c17d82f9015602d405b827518620a3c1af812f1c32259c701428f86be049c09d869f0d3602e408e80590ea21a7434c87990e120a34754854d286109d67898eb500ba0a3435c8551057502de34d869f016e02e4039811d024a049c1a2835b1e2609c62418f20816f108478986df1c3d02d634d869d1d863b6c6188ed312ce3a5c8ee83451d8e381c241812f06b502ae34d869f060a02d405c8125024201cc0a38e51060e395a002c00302920d4416f82d907321a6c34f80ab05f60be40028305016a02e405b81251b6e01cc1838db2816b0c1434d869d016a47741388e07060e380a138c30b06223a5a05acedb0616387a002c0b51db63c4c6ea8005016e387c1478eb5008609d479786e704e2226c8f686df907615462048f2084eb01b405185091e5604cc55040b78d361a7c05b40b58d361a7c61880b51da6373c13a80b71c3109d6618828f08423ab205ac6e704e2227446080b50d361a7c2a88275016f02e405b42758dce09c444e88c104ea0d722a8c69b0d3215340ae85bc84eb1b9c138889d118209d41af44218ea21a6c34e87230f3109d609385508157000c0a482df073202ac1718df51b3e30c46f986e704e2226c9198275065f0cbc6ef83410f450cbe34d869f0e220a3402c805f1bb2030c1a1812484eb1a6c34e869f060a47746ef83111bb2030c13a40ab800605241a882df05b20e6418180bd01562274460832f060a10846ea840d1c3e0c54790468f81ee03ec60a4421860a258a206c69b0d3e09d60348124815709c413a86ed1e1d00160ac8e6a80070e6416f8149081a263c00182e3000a02ac197c84f06ba120434c869f0d1e1084241832f1cb510861ae848108411a3e2408dbd0906108634c869f1cba0cbc6e0427584b609cc137827104ea00f437386ed0841154624086990d3e1544099832f1bf5154634c869f1cc20cbe0fa8256816b36f41ae84831b8102ae1cc830506260c64055832f1c3502ae34d869f02420f740a28db2800b0014182831306320c5c709869b0d3e04840a383dd1ca100161cc898f000a0d741af813b1e0e120c78c4005873200cc13788a3244e0b8c4c7800509ba02ac427869b0d3216f2055c52b01d2152c01986990d3e02ac12a848106b902ae7338e5f0dda12aa002c69b0d32154407485be80070e6416f8149081a263c1a882d905f6000c44d88a3246647b44a6922710a2001436f86f3008202ac05a868f09ce31842a6855098c33b3c7838dc71e311a3e630869b0d3e12ac295855106be049c097813b1c2a02e408e805900e6317c75445b98e9a0af22a8c69b0d3216da05ac07b0d36184434c860309ba143c2a685bd024e05840a5808d00b637ea055c6df00821bcc3b2898f015613746b980b4815715442558c610d361a641af81270b7202ac2c8859b1b0916e634d86990a9a16e2055c69b0d3e02aa2a8cc610d361a6434f852b06be049c2dc855101573b3c6e4874d08460af470a80ab1ac1154634d86990b3216342cb8d64816f05146b040b58dbe137425684ab0b8a19f42958c610aa21d3421182bb057a) (ReplayFast.packedGroup 6 0x143a5c8caa71f1643441519100964719dca3f8f669633073430e4b15886e081c10e4af5a40a47049454abd837a50ca4ccc999044d28be21c81970cfe22aa4e4d05b207a0a8482344158d06179a209c4150caa104a4cfc627133d259e31e88ac91cf20b46ab47a5958611b455e47a3905a30823b5ccc9198620b466347418ec61b7223fc47f06f91cae0ad93ca8dbf01b404f46158e3e0a62210c7a906f910364188c8a865f08249724275811a214445142538aca2b52002c6650cc624f2001c4550cc6196440a827504a60014001836508aa1994331865905ae10ac40984c70f6a0f3421084851cb509d672e8253800a000c1b2836718bd000e0018275081a0f2c1298c4d0e820cba129c40d079a185433283bb03060f2c13a825307e6120422a800500060e646dc8e750f463b8471982a30dee3a6438f829d00e6004413281751cea3b9477384070e560a543d2837d02e6226c473895f08763bbc10b86de8e570bec618834a852b0b1c162829512ce0a72197c32f1b9e0ab4744432f855e0cba36fc2e31bc9174e3318812877b01b416cc72305390a2e01b85d284eb115436f825307e6115400183cb04ea3b945ff8e7b06b60b6213ac3cd0796094c1fc83f308aa001400186990d3e0ef4395876b04a20a2c0ac814d042e0c0c6ee8275055e37ca13ac35b04e91dae72682a1055e39441ad8e648e5738a415082af1c5a0d6c72143bd879a185433283bb03060f2c3da825307f20fcc3318455000a24f4240800307323b847198ee700f61a7434f8407077a1cac1ad8e9907ae341458a8d0717ce1f3c31981bd03c2184e3b587e4877b39d401e83bd1dda0994373861304ee37944508217071a10ea13dc5090145094e13d82531cb925965c88b95105a2e5a13dc2531dce094c0018965187207d46308dc10e3e0ab473f827b0e75259612980031d460a9c63b8dc0852b1b4c14a802c8f4739d46dc82b11dd9184e021806d013e0a74070929888831c7c14e440d88aa1b7a16cc2af1e15094e22a80050cca198c49e84550d321a7c16c840d07ea094c5de440d85b2103422a80050c26185436f83cb07761f1c3e183f104ca0a4c36e9197058e0bea210c2d90d3a1a641fa842108822e5c6ad8d55164619ec93d44218d3e2d2c601842115e9110623a8b851a4a2c64210c18f1c49103634e869f141e28bc23a89c885b31a7434f8bf3081a0f7416c8c08881b2fcc34e869f17d2343423a8cfc86b71c7c036829c851f1d2415e400588aa0d6c002428b8d3a1a64144cbb1175220b45d7400585160d440018421000a2ffc14783f3081a0a8414484890d3a1a64220440d80060a2c1a8828f07e600146268bff08421a7434c8eb5081a1224220ccaf196a20b4659428f80060a2c1a8800517fe108414782a11d6a3a8c2418440881b0c641868e03081a3a5a220c3990cca198c751831718761014214843d07760ee44758eb91c5a47c4378803d04ed0a3e001828b000a0d4421086650cc619641448e7f187610a41dd8812800b001414c82970e3e01b41478e89065f0acc6d7428f855e0ab44b2400587e630d40028e7f055e0ab478e87a31b810a2e61480030cca198c34e869f05163b942208ee717ea001421483b708423bc41478bcf194a0cba220c3f518520a2c61c8e5885171a6c34e879f05160e6433286630c22184c30a86590c06205440982d705de0eec1e6842b000a3c046f68e3b1d8e3be405782170e9a102c15f920308810a2e33286630cb23c84002842908560eec16b8816800b1a7434f800517ae0a2c1974c298d361a746258c7d092230a263ecc4b0d361a743cf8ef098d71c8c14c4c4b8006312c63e8c6b1d321a74773881f0652332263ecc4b0d3a3b9c637c32d103e3322625c69b0d3e0dac24881211bf6312c1968e5c91df47f4477440d81861032636c073052d31ae6368c6b1c1131b66358c6d1c321c7c1f9829898db0acc6d183f3107531ae03983f3052d31866e082b31e392fd677386650cc63af4215840917af2fd4002c00517ad2fd634e869f065e2fd423e8d2a989f313474c8db9054639d2626cc4d05420a9c6d74c4d9b660ab4737432f8d3a1a7c65a832f186a2f3a625c69b0d3e2abc5e980f919792f3e6258bcf08c62f2a625c46908f6326a5ebc69d0d3e2f5c655846917992f5e34e869f08b611745eb4c3b8d3a1a7c6378bd718da328a61cc6990d3e094a61ac6650cc6370a5ffce7b1dca0a8474f494d806e085c4a64bb98e3e263a4fec06d0535259614c82970e3e01b46e7483b80da0a5a3d1c06d0aa31c7c14d442188420bec7b987a30779108634d869d186247741dec3bd084239bc1578eac88430aa41508e88877b39d477682a51d310d6e331865905770f2c40942899cde0c4c748427182560d8a001c2bb04e2120422a800307321994331835b080a10a41c082891e02108410b8e3b077a39fc92e8b788843115415d86630cca0d6c214838105123c04215840504e2120400183990cb210ec47591f116f239fc16e8f4e881f04a402d808a86b70aec138869f18d60fcc1ad8551081e10845e245518d3a3242210c69b081e316c6258c810fd61f549b3878113462082207c699105a32221adc69d0d3230d461d882d18710aee13884550cca198c1b2893d06b60aec773435b8006033422a827106ca198c332893d081e0be421083050902))) (q (q (ReplayFast.packedGroup 6 0x413a82bc00d09ae4c7a82ac2ff1c060be280cc2c306ce0bfa7d9cfb3026a4062828c5cf0b9a0e4a361c6c30f7937b628f8deca09f249c8f080f9209b08ac11485fb2611412e1ab8aba991716ac6454e9181ee3a42823c0f7202d410e1aa8140a07b172c9e44ddd9bba10a281ccd470b362b120c1c389030540ce3bc88168bc7155c2ac85e326ad19de33b85d6a063164c68a502f8d364a1280ec92723c21954328936a897712ec2f3500f814e1d0c4bb500d81f24d942fd856e9f9308247e450038a3e168c9c34fff912a4784496895528de15aa7f9c679211d192632486a29fb7146c7eac0f926d53f4e44a91e1125a2554a3844b38966154a7e4c0f7276d3f1e7d390ef0546447a7e0c4d50c393ef623b82012601268e4d1822c81231fac0484fb7831e176a014c017005206b27c8c7c926e93e2e90685ed0c6e4802634c6ff23d5318e631882d18d1014602881b49ef31134a124c9988c232627b9c5e7261e4832777c68d01d21de47774f718f6a42c27b4c36705860d1a7b1c1c508c208aa7a7c63f034e015a6d9c4691b653cde3e4816e9e6b0e046ad4f33915a181c6e24f2f84020634a034f2d8f821eca795c2a705bd3ca68f089389917133c6454f2784d2099c2124ee18f823b82790c7c925113c7e0e2847725293c760e2847725560a0c95a4f19809606ba78bc92f11320892789cfab25613c1e3978c649e0b06f48d482249e0301a40164efb8a964e0277cc045035d20fe2d9883e8d871b0c4c14e6b9cd608a2779c2cd08493bc61ab81409d7b112475e4c9988ca3262777c51f0b4e1562776c6e704ed0b26164842c8d6b0df435a82769dd301cc08d4d5b8892509225cc4a11ab63b9a02bc4b91efe5104a3180569dcf16249bd4ee19eee4d1276fd1d514dd3b6e28d933f0a753b5e1ab8ab29da74e2c47c4dff8b6637fa767c8d107613b2e07c851b271a087a763c72f19093ae631287b91d713b0e06b934119013af6161944c9d7308040cb8439118d333622d846119993aa62308d029ab7356c7544eb589423aa2758c51b1d113ab62d48d469d53189433e85d69d471f7c97d4e9f8d36133c2e687d90c3912fe37f84be9d331f1c3e186dc9ceb18ec73244c3a40239d426147618ec214a274bc58d23793a461ab813e9d1b45c429b8fe89d1316342b54e858c1a208a0b7c63502dd39fe31d84cf0b52143a2a2c49b0a8939d637f82fa9ce7165c7b14e6f8b523532735d1e3027d399e34b851b01f216346d382250bea244c4484e658b521a9a730c51b0121397e428808c9cbb330c1a98c889cb71f1c3e18f769cb31f149064e5788ca118464e4e518f8a1ddc40b4d5b925a24ea4a3c92d128d34f628d8927128617d49044d279ab6349c2348d3c9ab7116c23a8d5a9c9b02240f04e47809a37c2721c41d05391ce636586d30e712fa6369849b0db212745f44e3f8d9a1b5439d4e3b817238c2719cd1d08ee3312718c06902351c1e02a87069c5b28c425f48b39166521a714d2a7028138961e48e1f80a209fa70dc5090e85386605c811a82f705ec1ca4e158fbe1f648cb4e13852e0a6403b841c9c1f18d40b7930f0829150627f8f7f098514f629e86450a813406680847508da3472680cd3d08f63402704c4fd247d381e0bd84289c071c0413f4dff8b5a14a255bc0f90ad51e963d2847508f62ada6fdc069013d37de3128633166d2116422843a9beb06f49d146038c0619ca6f9c2c9085537c6382827e9bdf224c9188c7c9bdb135c2c24deb8fe220526f2c69b099e30c26f1c471065d377e2fa856a9bbb0e2c3e54ddb84f20c0a6ecc58b1a99375e5038a0b0059375628993630a21374637f94049b9f01b40514dc9833a25da6e3c42507ce0d226e1c5810b0a133c2e04dc1810a4c9a6decaa1010a31c236bc6c70dad13ce48c84f29b7303dc1144db79efe07f26d9c46108b6341a6d7c0110026046a6d3c51b01f208946d1d3370ad5367e33e92c89ae71f7c26a91d29acf126c2e5861c81cb2e643978b6681c30384072802c9acb18e40d092fc83930cec41141838392060a6b0d145229e175482e4d55a0d645942ea916e9a4b45ac8b2852f22cd343630292a899fb3e4c1599168997b145428786f923d5024e0348043014502462e2867d122500060488001012532d622d8461156d32ce11a82370cc2502a657c5ab264932963f888c924da181c8ef4c9b83aa08da645c10f0f2e160a354c5ad0d521814304857f0cde08c2641c67d27e5263e132898e977309945dc4c818d024b3263fc1c127d931f631992ae91eb188c47a498d8c4626321eec46307b9082e022820a93c719dc4f14b39966a2ce263bc1c5277524f6222893c98c318cc99148478cf64e1224bc497108d2a563918a9498bf1a14a48433783960cda139c241282d096e12d827289ef00ec27b4c4d8c4219dc9b74c35839630d220ac6350829312e31e948e904b091441244b78c6e12da61dc7f70896131a61cc387243930d611e91949863172492f45798ce603142bc45398a3614e24adc5990a82256c7b34c29841e1a7c3fb868d0ce527ce28d89f2981320b45314bf58da61b2c39d4bf38c6a1a0c8ff4be98f3616125ebc67110292e461f987ca92ef2a9c5c8897721820ab47bc4bcf831e3eea58cc7dd16312ef623a937c936b12640c2818d0bce18e44da495b9246256a5cac09d0c7e) (ReplayFast.packedGroup 6 0x2e041008e9101ae4a9a033c12717024a4c68591e31a0610d45f78ea9250a34641008067060a03dc7e483571d22224444a80d501ae2214470892d10d6344c77885af0b4a343c68a8121099601fc80f9017156e0bb417282d30ca2191481490072026105c1bd91ca80cf2e049498d0b23c6340c21a8bef1d524a1468c820110362824502856b01aa035c0678d130b5e16946878d15099603e482790891106224444a88e1125a15bc55b874b0ca2191420c841723960af40ba88b5117620f447b807f03860604033456b993e2e049498d0b23c6340c21a8bef1d524a1468c863d04023ad468a80f9209e42244418895043e086449686450cfe1a040c2856b1a2e344c2ae84cb1a1d3ad634387f1170208045038a0b0f2e16942d488291a26343c68f86170fb61f5c3409197043e203c44188870f6a47844768eb50452345c07791df22094ad6961821ea3c74a1495a8d189d2336e48f18e90a56b281c505844d22b53b2e10080d70b1a3b2a954c7bf11054a9e35386851a254a668d68d12a52b09244b35293a50a4a266258d18a50b347c419927b8016342a6dcc4651b7149be0c89406a4d320bc68f5261905a34827d4cfa9110d12d633886612871039e33786610b6212d4073525f9066347a073c0e70aa9497610d80cd24ab1de42ac5251801634844168d1e8123221424f820704360334927800b1a2634842968090a49f1a343bc9376a493152ca344471a49211c42398bc6a4932eec23e8c5c87a31c141e8523f841e1ff42155229a45242fc1558fc6a45309ac1588fc6a43b080407c8f0489631a2425885528c330464411866d0ce2161430c8238a42b4c540f7816ea427035c9d38990a417073c088520980e60cfc14b52038b7a481c2df51e5889648a28eec46108b634128ebc26904ce10ba116c7d1038a11b431780f90412420c116504b998e0d5c56e4c99a096327a5f3cbe117f60dc45f74bcd818a047a5e5cc99179a2f9c22c8bca979b115c22f8bcc9d53116c7544b198d3a2c6264cc45b1931471e0e08c7f031a10e443b8879128222143278643043924462e292e3111a24423c6c10d0f190e5e00a839691671fc44594df3805a084c6f951c18d3a1f7430e866911913ca62f98f291105467e33f92b6a30b08ec97451818d1a1de49ba5171887219ec455516f83f207a430e40639c260fb40315167899618cc488884b1b4506d602281b4a2c71f4478e516191b6464a8afc20f236d456e7c786870fee205437e89a19b8a4b048d7464d8d2e132c07e864d1341455e92b93cd18fd454e03c829aa2a31fdc2268814a29f06349495141912e4c0240ccf7f1ee51ace0c8881888ff1acc35f847f04ed44fe19f871f185d1d062e585cd0cce19a43a0513d8df2131289dc52f09ce12aa4afc7430dee05fc1dd87ad0e76363c31b87ca87431204200437b874205d4130895f113605cc1bb837b056e1b0441a459d8aca1672897c60907da44ba84ad0972142101c20890948d6b22d48f888cb0d6943de47390f6a273073431f8ea2a12f101c2059096a25f037414e80770c3944b61d6895e955704cc2b28aaaa257006c00980a2a2534264150908aa24f006c009809ea24b451486f82a1221944860fd850b014d14162828742a23b1ea41bd511b8ce208e288cc46913dd442612186ae9fb716d49274edb849249da6d1c63124d1320e33c859925fd092e1259276903324dc64147bf924e47841008fda8cab1a040b78bf3030a127c76d82188a8b16b432a452381fa119411488091b45038e04e863f0d1212c42ae85b11e9e143c0d0854501c6148a0cdc1750baa1ea40cd88190f7d06660ba8198a20f1c0c9a943c187824632882d26b0a4a1612880caaf06b232c287cc01d0046047a87bcd5d1b2a20c46cd48e7a1ea239c6af50f5905e20cc6cb50eb802643aa878cd8f290d43b622984929dd7091c2298eeaa1d7030c82a50d7a1ae323a46cc1c511b143a606182cea1b7323c86ccc8921af20b464850d58486475a429c6e509d2000442984aaa1a3011c866c6fb04fd203602690c0900f20344034e1f987e1cbc6724db78c72069c6db43918f5a0e421e8c3d11c3d4326370871109d61cca863c1f5013d223e94f8197127e223410c429f8af24ef20e9c29f111e074c11c40578c6e015a862c04704fd430e01b821701b143061e58df0a083017c188828c9f9b01b405244e389c641047da803f1f99410601b803b208142f63ea83e2a17706344f75019889a406285bc92723c23f52859c51b0b1a03ec2b692bd253942c634587f1101d05e60bc81aca0b316649b98c768d531f4478f45678bea159c4894655821a1aa4121865d0cc215fc30c82308c9b19543268123045919262c990590bde255432450ab88f20a0c88d509f80621b8429b84e9095540e609390391aad22f610388bca123063ca03508f831e27ba844c20908b608a2324c22b045217cc324500d924e47848064fd386b24f122f7c8951fa624b42f7856e8d53090c35446e38c5e1b8a0c1c211030519de31086768f671f643d94c838c46320a049c14501250a561328294937f19fc4df50858d164e72841c59128c126862c489a0a0ff188c9ca49799e4e25e27ffd35910512ef623a820901f2164c5de88091ffd41ae2908762a0d3164c6c35067958a20c456f505b81f203dc65f4f1781f23c5c2b650598b26)) (q (ReplayFast.packedGroup 6 0x14ec28c91b286f70bb45c0809117de08040338b17037a1ed455d837b1a2e1144689868101ae135c5f9816f093e061499992871122245c43c888924c208940ee89231a2a03bc318853b1ce6343c28c91b089af2e042288d130d020bb40488bef00ce2c5c0de87311a31114655d809117de0bb41bd8d1700ce2c5c0de87b51702481c687863108a207740c2816f1932346448c856288a32aec0488bef05da0dec68b87b5240e2e041008067162e06f443b923123c225649d18225240a345407780f71a3247442d28c9f02de135c995800c86f72e041008067162e06f433f818f0c4e077443b887924624784442873712b24e8c0899287259e481468a80cd1a26127c68c851f0d0a16942aa42ed970202445f7820100ce2c5c0de87b515760bb41bd8d17031e189c0ee887710f247844428225025a044a1bdcabb0f6a161c6e0920f1a310bb65c0820100ce2c5c0de8085026e04c46878225112222140898d171b82481c68c8d1306f605ba089c67f031e086a048cabb00ce2c5c0488113010a343c2c3827d254a346213ecd1f022f20cc4168d0b00163482089c0910b0e019c58b827d1a2e189c5c0818f0cfe0bb43da8abb0226342c08b8d190d0e09143564117801634842c3859b0b3240c46878d130232147c9c3868d193e1dec08b8d030fee111c819411780ce2c5c5c0820724ba1fac2398883110e261491893191041044e0338b1704fa345c5c0811325b6340a089c48101222e040338b1704fa345c0c782ed1576114468c82590b3240c46898113022e147c61485cf1c4636ac0228dd688a31ed468f87b923ca3342048cb8100ce2c5c13e8d170f6a024468c820508a2342c96d86871a061fdc4c8c44d102511463da82450d0e4a543048d1f0f72334422888130ce208ca102cabb00ce2c5c0418c488123019c58b827d1a2e189c5c0818f05da03bc55d8a09140a1a847b38c4d012225644b086ef1a0648c443690291a260814066899104b2480c042807d27b606ec931520380ce2c5c0ee9181837246524c8cb8100ce2c5c681818f189a127c3da8445249d081609e89910102021403e8203040a4f62814cb8100ce2c5c55d827d1a2e3d9c4ab8885031e132606b8219086250da13ec2ed01de1ed455d827d1a32132408c8c9f205237062cd85991b8140a60338b17170248144ac8961123248c44368c991a26035c09f835518913bc648784ae8993019c58b8d190f6a2e0455d8d152062480c902895924623bc40c284c91a2627ce90392848993019c58b8b81240a25844368957123e255449380d70a36497c74489f3027a127c2648d0f00f618dc2874ef180ce2c5c5c09031240a2564918891912ae247c4aa89271a2a1ed464c8d1324be27cc24f8d0f0c6e17aa64cc7b500ce2c5c9038689205109f617687b50c6a1a0c0b7827d19324a546854c998862172434f8b81140e282c21a84391a06334410791ab0fee46043b88673018a14a408b928e84fb1ed45f9816f030a127c341863505da03bc5c08abb04fa0864444926110d6345408c92891a16326409f85870d4d09f63da816f030a2e040338b171576035c68992071a1e021496a87b515762e0406b8d13240e343c0b781850c6a0bb413e8d03040e087432292951de2342a94ac24524b109f655d87b517e605bc341869f041e09f2778cabb00ce2c5c04280ef03b621dc43e892710d63bc408c8d15200f16449904ef19576327c93d8ef085db1ed455d82ed200e347c94a8d03254e083c0b7818517e61a0c34f8b8115761fdc13e92d904314a9e0338b17252a340c0b78185110e48c4a2d81b9265909f62e487f70ce62e0406680d71a2611342a1827d0bc54a565f9816f00a61a0c31a8b812512342c21a882f1a4242c435385492736161c68985a901ae4a4e32a8d14a513091498a5285a6be343a93dc587241d39ce0338b170992133c68786311ce549864448923110e24640338b171702497c68992071a1e18c404285911071497e34080d71d2d401e1768687200e347a8f1c6950cfe171410392e30fd64f82803c2ed1a2e401c6858067162e189c5c0818f0cfe1ed455d87b919a24794681820725c610d496d882f110e01ec0428d2111da343c3f892cf0c7646b4407849f0d4e344c3b28e7f0b0e50347615105810a4b6a803c7b5048a1a1c68f87b919a249642288609102619c411842ed9576346417690071a2e02446818b8100ce2c5c33d862d0d462564918932d0372498a048cb8100ce2c5c0c7867b0c5a1a8c4ab88850d22081c971821d1a1610c404842ed9a320bb49288d0aa053343c04292e1264d370668992071a1d218e345867285db346455d90071702019c58b867b0c5a1a8c4ac92311232255c442848104b20bb44318d0285db1ed45c08067162e081c21a91cb1902061468992070d123704687406785da019c9348d20a00f401c2cd8d0e85db342c1769288a02f03dc75a5013893e061499950078b3240c48dc8d129d6b11f411440918e6e2e042ed92cf0f6a02422b5c425085608444f0437b830a4a1a176cd1f24c2019e93d806724be3462033c06705a708fc4b34067a50a346403392951575019e9428d190c7a019c2c381818d0e1a9a033cb812526342c8f18d03086a2fbc75492851a3218f410080670302327c8e48d130d02035c10f8ecb110634548f08797045203bc9e785808303) (q (ReplayFast.packedGroup 6 0x1a343bc915080fb063c967406780fa06145c08067162e063c68b8d1f031a334479b80a080fb01f413e8d190d0e045c685824d1fb64c5435694111a3e343c68b85870b5a344c68a84cb131a1cbc624411784fa346403e92691a42045c5f782431e65045e13e8d1924d234840338b171702281c505811708ca3aa48ad8c9f0896347c652942719a1045e5c0820100ce2c5c13e8d190d0e01f47ed8d0f01eb18c4a034091a39e513203ecabb00fa161c048920f1a32166c2cc90311a1e344c28f87790961024668b8d1f0122028608b8d188123019c58b862701222e0433f818f0bb624fc446807d0b0e1a1c0508d1f0d4e342c417860725c6348499c8d0281e319fc7db40a18d0e01f42c380f480fb347c55d8b8100ce2c5c11280851a1e01f466880a1030a063c1d58d16814301f46688067162e18cc55d8b81040a344c06b80f11a1602840488563086a340c3438c3b22a2345c3b289bf0ca64c5a2b1c07d19a22aec0338b17044a021468786331702081468980d70d0202840488219110e23b47db8d17241e16a43e4929280fb2aec0338b17044a0214687807d010203c46858b81040a344c06b80a1012228245028439031a223c10c8d171106221c444920f124e234491889230b520ecca2d8d150bf606ec28d925f1d121bcc07993d6844b03c46858067162e2aec5c082051a26035c1128cd1087214ee0c684a3a5aa0862112c0f11a16019c58b86331702081468986810142024411281db10f2221439b91cb1f6e340c61d8d16844b019c58b8b81030a063c79b8d16840b03c468580a101222e040338b17157614ac8d68d0f010a081468b863518be345468f822519a2128c26bc1db030a3cda251c067162e343c2658abb010a18c4050887d23b613bc24f84518f922fca112c4cb010a18c421c818d03b621e443e8885119e476c10c83b309de13c494d80d50dce096c9cf84ae840b2aec0338b17014246b468780850c6202445c0867f031e04f649b8fb681e302845c08067162e2aec07884a3027a34548d68d0f010a0814122921d17dd08165c0809100ce2c5c55d93151a2e347c33f8fb71276476c94d8c48827b1a142d280f581222aec0338b171702483c3568d17048a25ec5f740f1970203c46818207014202440338b171576344c06b81871a2e0814112888311124784435813d251203bc5f780f51bc64d5468a8c9f1a421e5c176d4211ffd08965c08681040e019c58b9287251606141764187831e189c4df40f1830e02840338b1701e22fbc0de84a308a246a411244519576019c58b808508a1128e0338b170c6211468d68d0e844b02845c08abb00ce2c5c048897b1a2e1a0c31a8201037a4e8c1128d1501de03dc2d291b923a2415c64f418797022aec0338b17012203c45f7897b1a2e08040de80a11a26061c6878631010a47140338b17170206140c682ed9e6e33420c3c0f117de2aec6898b8100ce2c5c048897b1a2e02843418635040a03d47328d1481eb035c3df886513a503c605080911702019c58b8245232a06e407892c71a2d03c694480a181222e040338b171576346433d862d240a255c39b8fb71a2e028468980f101ea061c668818d15ea340c10782ed1a1e481c2ae84450f821fdc8c6842885db48144ac923126bd061e0488067162e2e0468c867b0c5a48144ab87371f6e345c0508d130d12256448c8abb05da481c0c38d0f030a4d6a176c09100ce2c5c5c08d190cf618b490289570e6e3edc3e48d16830f02440338b171702346433d862d240a255c39b8fb71a2e02846898959246227cc55d40f581e20284689809100ce2c5c5c08d190cf618b490289570e6e3edc68b8259030e334422a80f4830f019c58b8b81240a2564918862d0cf6063457a8d032302077a07acd0b0d122e0407a84351a061de47c840f580ce096404887c9215103c60508d1300ce2c5c5c08d19240a2564918895523c22aec5f781bd04024e8c1128d1501de46e46d18d0e8143019c58b8b811a3248144ab888515760284681820724a2320421a8d0a8143019c58b8b811a3219ec316920512ae2aec06b891f110a028490982190eca10c49ae8b8100ce2c5c68c920512ae18b433d80910e6e3edc3458d16814302840488067162e2e0468c867b0c5a48144ab87371f6e345c0c2818d07563342050c2ed0a56019c58b8b811a3248144b0886d157628245028d0f0b820214a2480a1005e1144883804300963e947b6800d1eae128c64f818d030e03c407a932904ed11460338b811a322aec29585c101ae1142050cabb1702035c29585c100ce2c5c68c920512c221b4687808528920cc405080ed08a33f14928825881432aec0338b171a1e021400d80130142003479f8c9f017a0c2c7c042ed95762e0406b852b1a3202440338b1705da343c2e080851fea3eb402180a106f7006c07642ed8122019c58b8b810cf618b490289570e6e3edc68b8abb0c6e1a2c906901323fd02465c08067162e2aec3da809117de06f410082ed06f6021468784511a3219ec902895512ae478444282250252044c10d8d17030a18dca2544519576019c58b837b010a343c03d82ed01222fbc3da9299170208040338b1701ae114468b818f0c4e265c089849f110639fc3df8d1488a32e0406b86810402019c58b81bd17e605bc24f818526664a1c448888924c208944918d1501de) (ReplayFast.packedGroup 6 0x21ac343837f0fee10c424484391f1e20544fd87b50ef23de461d854f147227a476d80fd253a26ba33ad1c7027b04f4515424b906628aa09eca5b0e7240dc22387f7005629343438c4b049a204c90189bb138a26bc3da897b148500ae09e8a1b1362092c50a89b7139e296c00c86db00561b2c4e089bd147e06bc0c786751446269c4b7928d03c609640a989f70f961ee483b848720c9269e4e089b7137a28fc0c7863314061f440e093f510ee235c856845f07c60a0c4ee467594b626c41258a15136e273c00c802b137a06bc4e08a3f031e287c50181c1041e1fdc223842906de002c52987cf207a19d424e85cb185228d43198a3d27ea4b1443b88790f6a235c48f83df08f2279c4f289a70b1a271a50fc9bd147e12742e58c29146a270400c86db004e1b2c4b781e3048227dc3e589a701da1ee406b8fbe942b41644e74a0f8c364ce2125c9cf049626c443f8a4c8497273c4d8813d142a18f411f88ad027a287c52d824b105e283a125c3370cc2092a4d8c9b1139d28ee3e881c11281271e51e851b01ae4c0c29f49bd8d1640f24d8ca5b106628ac52d882d027a26c40058a1e9363296c416849d0b9630d400589c7137a30a40bf903d088e28ec4d8868b290629128c0c699093a172c3439444a2b7080411450ada2be279a82cc687207940de09e8a1aa06b1e04856501981d21de480c502b837a08049e34a33848a506231bc78108f240aa09eca5b0c6e1ce409e44998c7e126424d8bf50a191ce6416800b14c504f631b8a3d149a312c4dd89c5080a126400c802b24061a1c82c81af1486298c9f189cf048a1ab49a585870e7228cc0c79035206e13a409e50598d0e1a6482c4f3f8d16126400c802b0bce47cc8ff4c09981229326b3c23b0396505a31bca5b234628ac31b91cf138a172c24d863b1e7e359c4dd8b192389359e13e882f139e298c3ee8d669e7f019c4178a63230226ec0e08f3e8c6f290c8d18a2b14b6006431b84990d16179c01591ff0f9206b44178a63080a456c8e751a3a346484651591cf94b646a64198a4ca34728ac8e78739080a28cc52d915b138a081c21a862f003200ac4dd9203148606bc33f818f2352176496d91a31472139c27489af0b6641ea901c499003200ac20a8bf323e71f240d651cf9456471e52d91c5905e298a8d8c243282146a634084a10bb1468e04292e69d871a047614dcb8c7a092492c483f848620fa2ffcdcb0bfd4606202915b8d3a1a1c3f892a31c51441e16081d52235410e07d9042a13b0d1408f5097a142425c84e410b8482042a858d3732725399e0de8e669e7f3cfc4e24c498b163122854c2012123468c958503d8fee40f2847d2d5250d40f634f820f2079420e22387f70932006436d802b0d96204c0d684150f95416641287f11c5105fe120817ea0af0804a1e80be9acf1a7c0ea8d66a09b08049b0939296db19a4331861c8ecf1d1c376876723e62db2814cadf184603e46c447898cc22f5a3c3c7f720511ae63c386b90f112bd633d8af4a063116c6a04f139e260862814d27910293c5e37e86dc985b0ce46174905920a23dc45d4997840e18c425080d7031e265a583cb0715fe02146164b078106021c5834da79ed60a9c85c417f841e1fdc8ca8447085210ac0bf8906846308c4337921093e32be4935406f80de3dfc04f41178f86045a361c0f100fa1bbc361491b838227c2479c91d0a7d04f60c7867f0c5e246c95f87e30279207633f863111e601f2327d083109a193c9d145f58d02080434a851b0b1a369c9d18f170bea224440e8912a027080495492869b4703e42c884cb037a4d3c6d14ff58d0a092a7b1c7d11fea3d8a7ffc68101ae08049f591909feb07148414cd181f633427e2c0170052383a472c437040e23949694fb78402211c44f8226884f109c21743c18f5a0f027d6c65f0ec53eae0e0898a9f4b11d485d4f918cf241627c0c67b04024dcc9554f57a82a24aa79fcfa925c53c7e3e490b09da743ec80a831d224515ee390857b0f393b2e97084149d5307046d14e898402189c8484e7f8c5a39ce0e092ae82ff05fc8e74c778416011499d48b19e3e22c463b4e65853231ac3ed88288a2f0a6463682970da6004428b4e29804e00ac10a903c872f1f2434583ab0bda3e2c9cd839707a523d6044818f11e9041e0cb81069bc716649d04dd781064b9a083c67f020d3706769848a9b570934a0d4d2184123c1268fc67f211d345e3408eca922f189c48b46b3810a1aca68ad1c31f564b8a689c815078e203a687c201280d342e3da92c49a071a4c8b34cd1810a38a46d14c9f8c5e420a4aec48b12ba3d9a64dd19f1106221446b88df11f60f6c2098c99860e122a626c631229d312633c86a297df0d5c3c090b29703132c8e34b2b8d0242ea58bc3c51e6d2aee6588cc3141320cc6634a078a9638220a4c33b0291281630e83ef1c8527ce31c91fe83e700fc0f9406b80d607ac04f442182ea10824e9c69d21ed26fe29b85d5165526262ea803f02ea1ea41d289889217175401f87a9074a242a4c6c243021524ee121896e926f4a84245491788b60824937473186723ba2329c63b0b524f3c9c3456f92522244826440d881a324a2b1c6f3095a12c69cf825a87072f9433882c08217042c64d427d8cfe063c22d843513dd089622d889726cd081626585910add045e3f983828143)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c37c804f1e5a12042628cbd03b203a412c8e54800f36d401982ad215a2274460835104d60bac0038ed101b21c6403f8e05025e0bdc74a826501563f3417e42f786220d7a03fc2eb01b21374000857500fe16fa175cdb500660ab485688a310a20d441358fbf1c0a0bac6f082fd026a023402e8e9514220362175cdb5055a00cc85688a310a23efc702800102961c34a1880d99b6a1c3c76c404b8e221cca000cdb505d6167c0258ed1000e0002045cc951db1001e1358741097e0bf2000cdb505d6012c76886e71d76167c01982ad215a22944a788a310a23efc7028001000e378409a8a9b00ff055472a40078e661c443858e95146a3b62000c2eb1d7636d41568033215a228c4288fbf1c0a012c2cf860b0c0216d42d7851313d200cc75d82ad215a228c42891fd04d617246f082fd026a3744046800115ae38bc003818f01b1012e75d859f00660ab485688a310a2226c919826b0cd619a432d860100fe3efc70284431db2168474a871f00e60a741f393451d8a10bc17b85b50096378417c813528b22a64552845d152d012e01982ad215a226c91984431db2168474a871f114621447df8e0500e609942cf85cb0b9e02e4016804b011638ba17bcebb00660ab4856889b2466168474a871f114621447df8e05244e09ac39e82fb05ee0bf2221c2ad006642b445188511f7e38142cf922711420e342ba83451d2a0174046808f024e04d40ec8de11bc638bc2218e3b0e1b14ac2a5825b1d91110e27e8ec90de607cc2568edd031e064437b83c71d821224221408b80660ab485688a3244e022c27e8ec903e6496c76e408b855a31c203fcebb0116016c02e807f1c0a3a54386854d868a3b62045c4dd1d76167c01982ad215a229442488a310a2226c919808b024e04d409780851bc238147968ec90de6153476a870f1db21c642ba8a351d2a38ec29586b10ed20a343a283050f391c3e01982ad215a2274460870e8a9b00cc15690ad113a23042a685bb0aea3b64387c76d1d89022e75d8033055a42b4451885101161c3476c87190e7a167c13582fd03b2172432d86010d5605846f18ad71506063c71740ab946a3814762831501551c3601982ad215a2274460889b2466168474a871f06be0c1418c8c2f1c0916861898f2a8b3f196c30086a68ae304ec15680330dce13ac7df87330e6a167c04680010b421c2c387870d0c66146c0df884d125615c2175d05905d512fe2e484dd09d23b242a484be84db19a42e685c90cb61ccc13684dd09d23b74764870327121f2c2a48d12a0b3196c30084910d550bae6da905905d542b68c5826f0de21b9c1cc8edd0dee3b4216fc305067a0ce476c82df1d290bae1b686690cb6421455090ad1bc20bac1778814a15b19a430681291d8a2324702833d1db2207c648509d8e323f32842c66b0cd2199c305860d0c1e0ac41518ed11d2a107c0e4833b1c0a3b642c290839d8a08e440f9028a0b3196c30090588e8317243a041b58b92173c1e281b493ef27dc72a507782a6395282cc6ab02d61a9a81bc4911ca91bde2e685c90dee1f2a800c1f51ca93f362e685cb0dea4ec277dc16b1ca90296021860b0c02029404f815d0a191d0626e84e909d63b2477d8ecc85ef172c2e7826500e602e4016804b1c5e1c7c17b8ed50dda27a451a8ec90e8212b437b85d51db93efe02d812f01193cb62e4804f227a281c26e8ecd0276000278cc1591ca907b60f68e549e03010c2e585cf01723c0271dc5bb1f063b320f6c5c90b9e07b40d74de38b92173c78c46038c02180a2cec1310a5e1672363c6c50d8e1e6a69ec021004e046a62bd19722a13026311927297d3080473545778d36182c2bb86729627092c12a4aab803a008c08d4a538f360e8c8c749318b4a09522ceca0b09ce47e4498859c948b2b6451fc357198528f610793aa8bbf177c13b4a358172052c2ba80732139288e30d912e943f1ff493645f786322aaa2b3c5f70acd214e01a8852881f02e4875425b8082096a018c031081d286e31993f493131bbc4c4454f8c62153a50ac6791bc5158e020856280fb189c03e4a0b8dd644ea4fbc165218d192607c8648895f1bcc2574421874a10824f4c14b2491279e0a28e3a81e3189c07841f38dde07ca3ffc0471f991f663ff87d893cb2fa40154761808e4302064c0c90ec1277624a93da8bc71a2c2f149c78d2634f24adc67912b5270631c9084936f18b495847d98fb23cb2257c041095d26c644f8c80934f19ec85848379626063c5bf47b38ffe1eca3b6c48724851ce641b876c84b71bcca1f825a829301b40a44345868a321a344c0390a6604b406d44bb8d1212ea36dc6db0e72433c15490ee8e730a9415091548db7447c87f82af217d1b2e85a90d30656400230cc34318ad185e3cb81cb0232186411c8617262519d607e846504510da61b484928a9f16449ff424b8d0e1ab40c0863d049d00ae52d802b0a9e002c1258a4c8a9f00ac09ecc0914b500ae0159037027a471c3438a2b1896489498a90830f6a0fcc2a7413d80563cca092c607105100ae81b867506fe282c4e29037089a04f452d802b206e19d48d4918103fe46448f088f908c228f4365848b0fa2071444988db07be0dbc1f18f790056088c51e86d9004e1b4c010812513d21e7407e8313204d1b2e23087d1038a46040ff91911126236c1ef836f112a) (ReplayFast.packedGroup 6 0x5d401b80071d760e646da813501be2164465803080973b046f0803d0732000473881d9009638bc01b8217076e0f2c75f8edd02ea06643d4886f02e600c6018837c8097000473883c9007b19a4335842b1d8217342e783951d7e3b142038051007a36d40008e71009a001c75d90cd1da2012c159874118a101462e780011ce217240288de11d8217342e783951d7e3b142038e2f042e0e745bb404b8b92182c30085130a2a152c383403d800239c417a80011ce219a432d8761102d001e0008e7105ca19ac33485cd0b9e001c1db842b0729001e0008e7105d20b94334865b184e000473882e51d823afc00386690cd610b41748ed505ce3784333865b245e3b242ad853719aa00c62038ec4800f0004738839d073e38bc1e88edc800300040458e2e800339540258e05007a00c47688001000e0594248805d1d2a0a94388805f215a226c919828d060a0db202ec00102ca1244333860b02923b642c28e050cd619a4306860f06da07248414007800207d40258e05000e3b7401e80311da209ac75d805d055e010c0ac90ad113648cc04786df1d29023e38890408097001c76e803d00623b44000826b011e02ac72a81f5014a3aec15790ad114a253c02e80431e024cf413284dd00963a52052c00103ea09ac047806900623b4424880a7014a13746f0836d067a0ce476c8e95054a27fa055c001000e3b74034803d0b9201249bf84dd13ee00c476886e71d760abc85688a50156253c74a8c950a99023e0a7814500bb0be440582fc800f000402e8007029a395203fc04918d1001e02e803d00623b4437383ad04ee228c9138001000e01fc76481f309ca3b340b38e5480ff000433586670b96173c02480ab1d2a099403680e12621001e02e80070001017601e80311da21b9c1d68277113648cc02e8ec9011e01fc74a40ab80623b4438882a500020124452894f113648cc13585c91d76410470280ab098a137402540ab8d9a1bfc78082fc80ff00c47688711054a01fc702805f051a0c9c762407f8002012403f408f800201240369001013d012e37382a50095017601e80311da21b9c1d682771146489c45088730002175429a81f309ba14ac2e4808f15ad00c600085c913ae3b2402086f30062022c717805d011a3b742ea8ad7075a09dc451922710ea14d40f9852b09ba023e053912b03b2067c06b942f1bc102361e386f68117000402281ec80bb00c4000805d1d9a142480080a680bb00c413586670c16161c02e8ebb05f20bec0458e050afe04cc0ce82531db1022e0008043006201fe8008dfa80bb161c00085c913ae3b2402086f31d820e9c13b88a3244e47f401886670cb6017403f8de10aaa085c2988ba080ff199c32d804305de02e42a980ec80bb161c76486670c16196c702857f00ba37841778ed50aa614bc25584dd1c75017609680ad218500c600080310b92275c7648e5504d6000402e8e2f1bc2049c020816702ca053476682fd05f23814298880b015a3b7406d91fb0a6901762e485cf03e23be2018cf190001001e0b28e548003199c305865b0c0236d4018805d1d9a01fc7028131000e000437a86f91daa154c764850f0a5e139c5644001806236d400082a30a4e3a52000c00700ba3b346da807f1c0a04c402d860b0cce15fc0008033215a2a7454f88a30b1e397a003c05d1d9a36d403f8e050262016c019808b09ba001c13a90ac800f00c4300860b00ba022c28786f9000e3aec1b3866700fe15fc6da86690b9a172430682a31d2a1c7c5dc829b119200443cf91eb0ee61d8a045c743006101fe0038ebb20ee36d401880071d76107c74a82a300fe00cc856889b24660b7c1b6407f800e40dc75d405d800e3aec0188db5006601740ab841f1d2a0a8c856889b24660b7c81b836c80bb001c75d90371b6a381402d8001006619ac307807f00ba395485688a310a2022c26e85c10b7e08e4498408b806619ac307808f03b208e412b407f800e3bec75d405d9b6a001c75d908506d900c60038ebb1b6a00cc76886e7056242b445188a510a2253c02e807f09d61d040428ecd1bc200c4702826d0e121c446168e9480ff3b446da8033056242b4452894f0dce01fc766808d011501fe02e8db500660ac485688a5129e1b9c0038ebb026e04c46f08e0505de3b54864807e811b3b4402e81271b6a00cc15890ad114621440038ebb00020234702805b011e39540ec849104b102360038ebb1da201740938db500660ac4856889b24660004135860b0c020b7c2ba94310b7e1c342898549060212341b6405d9b6a00cc15890ad114a253c451885123fa1b9c0038ebb000202ac76680d91db20bac046805b00ba381474a872318590bae6da84dd0e823784175852b01b602b4702815727a50bae26e8efb0b8103666da8033000e3aec37382b1215a228c42888a5129e02ac766870b04d902ae275808d00b60174702807f9d2a30b43848732800f36d401982ad215a227446080071d9a04ec03f8ed906be0c5c762407f9b6a001c766813b00660ab4856889d118222944a788a3126621446ce85c300fe3b4427585710e6a20cc1b1407f9b6a001c766813b00660ab485688a310a2172438c807f1f9a099400b8e9500ba023426e84e7227a3b2203fcdb5000e3b3409d8033055a42b444e88c1114621449138351000209ac2e4860b0c023b5417e8a0b1d92)) (q (ReplayFast.packedGroup 6 0xe64082804b1c4e00e41a28e2b054209bc450838d0012000430c84491c6e1014244843c8097041401c80090002099c1a880cd0732012c30c8449060642741a2805b1d3a39e4028826f113a230402f40a5890e3bfa02fc26706a2033430c84490606427474e80511dfe0c3c2f0405b8096085c08280090002099c1a880cd0c321124181909d007210141a2805b16ce0146150805080b70e6402d8e6d04de22841c684890875016e1a2817480970414004800100b610c410b805f0222012c6fe8e01055a1c8c1a089fd1b41012e0828039001200041a880cd247221648f8830304ce427402580a50e4605d673682af1d55012e1cc83d3009639b41f38a948223017c0828039001200041cc81112472216442d91f1071a2de4736819f080a10ec2418e7c82230e646fe8e0104de067c4508405071a10ec2418e1080bf10c408280090002099c1a880cd00be041401c80090002099c08882a1073209bc44e88c101fe385c37383990912177a088c351019a37f491c885924460444743808f8552023a088c43100bf4274181405b820a00e400480010b92016c12e81111bfa39e41da8e77015a04ac02f82e102ea3a2c0d782a7055236b474389d71d02125429b8f86835f0c4409580ad242e017c12e9233106a1af4820411187320a84137889b113a05cc46080ff1c1a0ed41e38e0b1c4205d488e83d71c2103fe09582f680b7041401c800900020d44066811105c211243ae83b5078e067c7368eb71d36380475780ad025644b444d88a3113a21840b991fd10a2230421080db0d1214ac29b8ea71d4a06bc0098049059e36c418282ad00b64914750845b01fd06be2e48e0909823aac26e84ff055e3efc6d8419f8e460d043d0801b053504461338e9d06061c8c1a080a507a60f9c14c4105801200041e183cb0cd2196c42740d99dfe38e41458e108197085c21d40b99c8a14dc71e404b9dda09dc3788f30807300e401b8e26801300241da804b001300241cc8e3508aa3bd44c08ef681571bc413b404b856a0d4406683b705f10026025840b0cd610c433482b506de10b405580cb1bf204ac05780091c5602e415c91ed117e12241b040cb8096102c33584310cd20ad41b7842d015602bc0048e2b01720ae471191ed117e01cc06584831c71032e15a8351019a0d8409381351b4a022c17c40b9860a0c341858e49190e37e2055c0af0732085c5ae80ab06aa0d4c86188ef087502ae05782b9133622e41ac894c801319a433582b506de012c218842d081602bc1cc8307057222e48fe8009042e266c861835916b900261cc804b081602bc18382b9116a232c911800907ae38e2004c37706f2002435d82908097012c13582b506a2033422a82f8814b17342e593b2800f1d34003870b1176023647b878280bb19a4742404b8096115473c405185523a1a025c04b08220172025c0af00a2012c04683c3079638dc74e8f15060e108491b82b8811b39b473c8e27060e0f1c15c8e93116a232c210404b815e0e641358039011a05d4025405180a202bc1cc804b006e05d404680a51cf222d41e388cb08423a4a052c2b922b20c146fe8c87000e3a3a046c47f0d6a0afa025c0af073238dc71383c70072392c3788277113647b402580071c91014602883c31c6d01460578051108222dc15c830900bb0f0c77f405182ea00dc1b780af056a097c066839908420df44b586c10d7e0afc45a883d00b2014415a83d500b20b64132866b0cd2172c2e7860d08820a5c411842f04f20414088808d00ba37ec05283f918ba2b0c1ac8d2a811b04d40468a96814b37ec1fc83dd0ec23c8a046c13505662a343d28f1a80bb0f0c6dd405184ca19ac33385cb0b9e032c13c802c809747b40b982bf0572456435f830706f20df41ea81751bf2088471540319d3a3adc1e78e6c805f07640284007861a16e2000c0011ce200c4017800707864342003c0011ce200bc0238031000e3aec33385cd0b92173c32d8ed100ba3b240258de10ec23b740da83c31c5e380c2ea8ed50ab614dc6398ce705520e9474a8ebf07ce0e4a045c047218d01760008e7100620bc42e480011ce247dc01784ff0e0e00c4333865b05e61562017c031000e3aec0008e710cce17342e4865b1b6a0f0c01781d900ba3b44159804b05e6378476a813501163b2438391f70ab216c45008add15662b5c3dc8edc811714dc429405d800239c401883c31b6a001c75d86670b92196c37d808d219a3b74178922f1c4a00446f082f31d92156c7178ed50a6e17546398ce7054e0e9474a8ebf07ce1102017c0011ce200c41e18db5000e3aec33385c90cb6017437d808d219a3b74178922f1c4a00bc6f082f31d92156c71781351daa14dc2ea89bf0a6a339c487818d10be037a02ec0011ce200c41e18db5000e3aec76882b30096378409a82f31daa1b8402e8ec909d2427c29b922712e625a4358873280bb000473886670b92173c32d870723ee01542ac81b30b6238bc5378ab303222b5a025c0011ce20bc4018403d908a25aa018c031007a000473886690cb60f2c17a8816806300f40008e7104f217242e7804b035e00c2028c14d1bf500c67608de11c5e085c32d803d000239c433385c9076e0f2c75f8edd13123b2438391f7006213fc92a40318b9200047388ec11c5e378410b803d076e3afc1e58edd13123b24383852b0f52) (ReplayFast.packedGroup 6 0x14d6163906a8a4f237c926451580ce4d9c60c44f79aee13dc28984b18962364a289c68d08a61de46f5450f81d6376a27bc4f71aa50c3e226830e89ef20cc6c844eb8b0a00aa272c4b10993002c6c944c586fe43da260c4470ef20c3c7bc8365058612fe7c682fa896320b46c844afa4ea364a251c54b0605120e507919488ff1ff413c447181ee3c12221d3dd18c109e6107869f267209e48d740f58402063407a443ba8da09b20fec63d047e072c0fe443380ea182c33985771799108625884ae881b1084206442d98c6319a210c833105e3232208d13706324042205c49b093a15f40154385870a4902204c67d1811101e3198f2e87bb1a2c3f987c110250f5e0c684751a1d0f3e349851b040e1fac4a143c78d2639821e1c3c305520a9c7a043c39e720acc7eb43bf9e763f3c1558fe0876b0c4487943ad8b92218a1d3ccf1262a33ba1d2c68b0bd90e7e23a8d1e873b363c39f438d831a18cc789417d803a05f49c843798f261f6c415437793b63d6c1528f5c824b049492c436380f60cc21afc08315d50d760de862d134d08360428bbe823f01a4090811f041a0cdc89343518da2491a187c7f705ef1a34819427f8d9209fa0d7d097212a06bc204909284a70d4424682f706120dac1b2830f18964c541ff927524b21a1c3038609102620543da82d70eee1f2c36887ad07e210946178cb308e2094a1a8c2f706120d941878c4b07fe49d43388be50fee11c4615430f86120c3c1fb836b0d0e4d2c0538f611b7a2c12187c30f06130c24647430f85ee312c1ff42f7991e0bdc184c00b21b10bde1b58365186e0bdc0058c9085ef0fe458283f300ce11e492c863b05e236f47b042f38d8a1b3c08442f187f2029a175cffd042e3fda172c9b1017d0b8631f92f685bf15f42bf877b01de268c41042bf8d0222aa15dc18f10f6498a15cc5991ece065c4ab888509910a7e06b888b124a4cc46404295852a10e42198b88852b2df421a8cda852347745f8845717f90a361ac8adc8517080493f42798c1a0a7a13ac579047109c63458e5884df07549bc426d97e647340b7426b8dd600ec255425f8186047a12ec68d0ab1095e0cb943c84a72a4c57f8bb516b225ec61942218df61cea0f9ca09196107b640a868d01d90726015879d28061e620dacb39166a18843138b3c83671fe43fd8f77021106be84a909a833f06346eb4199840e229c7e4403180623dd2088c2b1210104160c680ff810a128a06fc2070d02271c441928a81b3005405140cb8cf618a205cc0f71b8102965ec8ccd17b5025666c8459192d016e76b8c96806300c48884051812a07f2025cfdb049d00f618e8325222900e62328b2a806f3e14155914880630ac485c402fa216450c15082a9054e43748b490d11f2500262d2851f266a4bd2000c03106a2033422a830308aa000424480a480030e640178031007200dc137889d1182012c0008e490eda38e2000c399005e00c401c803704de227446088a1071a012c000840501963c443b68efe80030e640048001005e00c401c803704de2274460803d1e9a09c40188039073200bc01b826f114647f444e88c1009638743b680d8807b0c141ae403788aa00c40258e27005e39e410b8e8f0cd218344118b6b103e39f2018c3c30cd2196c15d402f8012000401882dd006200bc1508009000200dc1708e78806f00bc02882a1054e36b42e489d71c4e0334333865b006e386c2aa4037842e17244eb8e811742386c2988e82806300bc15382a100960d4406685c90062389c0288e8f1b5a3a2c4eb8e810dd614dc02d897123f214d474983c7060500c605c802f0552097402580cd078638dc7868f111e120edc1e587470e2a017c77a8f151e061ea437485d5092a252c91384f6805f03fc01e80cd0cce172432d8105005e1c1c8fb805f0ab23aac27f82b31b6100be01e81051d5e03fc1358e2b006e012c75983991d4a1bac29b805b12e225cc8fc887123fa14d40188eb7042e0efc91c80df1d36380409a8279033236c40178e4e820b03fc00482dd000103fe01e85c91cda0abc1568eab1b62275c75280ff0a62386c75340ff873239b471580370de609dc4519227095613743a1405b8e8e48aa01ec455020a016c0048001073203fc362871f02ea085c0888037007a482441d8305033e37f473e812b2472120c42b419fa41220ec2e685cf055e385c91c8859052a47c402482770de63c920bace79055e3c2201ec3d502ea0f9c73b803d1cf905d61ea82af07ce3bf478d803d880e120c01e411182220abc1568dcc822336b41598e8681ff041402d804b01fe27f414c8111042e067c24181af02ea3a3a0d7c2ad1ba605d61f9831716dd03fe08280cd001200041a8817501fd04460888e7881ff17342e782c301fe27420cfce7d055a36fa0bac0090002041494080cd06a203fa088c2ad1b7503fe13385cd0b960b1c78b830281730f2c32d86690862205a02fc6670b92196c38391f709fa156202dc00900020e64334865b00b60f2c1e1884e80b7099c2e685cb0b9200e471382af055a39046d2913f0e3e275c6fc8e3d015a04ac3798277114647f406d80b90eae4aca025c009000204140258e2700b60a841568e2b1b4a1c8c1a089fc80b7002400081050072012c713805b1bf203341cc86690c1a09bc44e88c101fe38ac3918341033e11244648a5280b7))) (q (q (ReplayFast.packedGroup 6 0x12048af93390c1a083c3f882c108722b74033904b03e60ae422f8d7d12ba1a3481790688d7736543f882c10a460e846b391850d7612040338d3f03e60dc410384391935148e67b809d87420fd404e44498a36162c29143878892331a04ec067013a0e844b3823f04920e1c39e87f10e821cd46108fff1af91d061d089670e7f092456e473d8fe21a743438e29086210d47c78815143a2ff4560943b0f8e1f0c3b286b51a6215e43c58d348e6b1154a1d4387813a0e8431e81810b0e259c124823f01422b7452d8a57184235f4259820101ae3a4466342e1a332118444b409d87420e1c6ca86210e6a019c22a87f1287612040f98c211afa3e047c885950b162b746b68d87013a22cc170473580ce0e1c6ca8735052211543f8943b0e2211543f8943b184235f410081c5133216542c58d6d1916361a39ac6b106f23af48e78a5718ad1cce35883791d7a315a387c58f1ad91ac63e18c38870f0e843878d95070e1fc422a943b0d621c4656e8d3f1afa081c21a859901ae2c8a358c23b08aa120403381f31a7e10d473292eb191d11261a98c8e870f112479391cf08aa1ac451e933905960e1c3ed8e9914251c3e1d0861700561fc422a8dc5104e295c386c7d70fb6396c50946bb8d76341422f8ca88e173f7c7f183291f9d0a361468c8e8def1f1c72d86b510291bce34286f18b4a4bd2374c95718911b867448c20874349d41d046c984b20e0a1d0c3a10d791b0633f9263119a01f21d0c37f07411afe3f882c110a91af669f80671a2a2cfa35dc45908ae328235ac8290ee249aa358c449247d1abe80a92192245186e41488270c36446a344d3390c364cb2217c20f085d15e62c685788cfb07b4180466785f6391c17f464d8f2e00ac7bb463186ae2f4a30cc45708be329a309c2010cfe087479488c68c1722f42f6c7b50bcb1de42f245e18b6647222efc1bd0402063c33f8fa90439173e9618b148b97345403345c38d2618cca078591099621dc493945f1475139621a940f08ae24da16fc20905a70b7c6a98d910b8613942e782d30b95173e6608d911aa630642e58d5308ca080431e81810d0e1fc42c38edb15ae0d5c6dc8e9123c2035c47c8d77237e1de46898cee8b8736441048d530b960b7c27285c305a630622e1c4e51b2208246a982df0b86172e4178d928b87354c6c8868724ea1fc476d806715ae1f448cc8461038a224c46d83df06de170c7bc8d368b8746644488885040210d49c78c8119de35dc22a94388b7303ec10244b3a35e396c8f244af840e10d410f443f8a3e400c3c787951d3e1b743b784b285bf082426484e51482290c6c8843f105e364c3f882c1095e36443f882c100ce1f4459b81c11bee34dc103843508ae16e466085c315ae0d5c24588fb11fa22149188c81281e0b7c6bb45c399821fc416080671a6e115c34390d5048615146b488ad024a50446c184cb0c121dec6bb869313263b9c3d0892b125e236c426890107c6326472945b98fe20b045218a4124da16e41fe44af84f2170c936443f89922cdc6c884e50d0e082460c8201037a12bc0339191112648c421f804b1ad20224642404b80964d2a257cd91105e12ba2e1c5c30f8e0ff213cc20f0fee1a1c34c8dc504f246bc303860d0fb6317c98245c3841e1fdc8eb8687207a09e450f8775101d16e63e385b588aa3e3a2cfc119288e46ca272c4c91b2220cc6c6437ba32e0dea264c2091aa512fe08c91b889630a84870437b897e46aa104c4c91036082462584b0841308245d2427380220dea104c27309ca28cc1048b368af3035c340851b0f7e23ca104c2091aee1394139857915ae1fdc343844710261ed40058c191b2632140de85f51b0639d46b48d910c621f3c63e8ec70c2515e63438447001609343578dab06d215e46b48d831dce33044978899205630622bccd930b6a360a28ac47d0c9909ce69b84e50a2a0914343934b1ad22cdc1398ad7010a1d0c0538f651d8e3642139c2091aee209412285451b06146c34992950c1209cc3cf82070d02364c3f585b51dce39a44a345159a6e2cdc2bc84e50412167c56b85b90d0e360c73a8c19037a2b5c6bb8d930a2a11d4826818d07e633ba2dcc68724ea360c73a85159ad214546c8459f8d0e36ac6c145799a6e2cdc2bc82091aee1a042dc8ad70016167c6c945b9841235dc28d86930af21394340824d0d5e4964985800b1b261fac60c93551122244c6b48d910a0a32143978e628b6b1e0466045b1886e3e922cfc7eb1cce30622bcc201040e2fe2258c4b11b1915de6e185bc895b003c375890f095915c6336866f08511566a3c806689ef1974336881289cb13946c643a79ce64f347d542098a5613dc1048ff51b19082659b8ba50ab21a1410486ad0b4a504456b91ad0a5613dc0058d911ad2360c6c980850f9e15c40d883a7031a029c7a945718d2602141f980670382459c1788da8841308242ac82dfa35a35a2104c2090ab2091460c42098ae2147c10485590d0a093462f8ad70c0a187c8e880ef166e02143fb860303fe3c12104c559235a35a42ac8245049a15c42d2851f18be181430f91d101de144c59b8c1915ae02140de85770af234dc10487eb08ea0b7a2bcc7cf1b2115de6908d388ae315641268ad7048a2cdc6c18da31831156629584f71b1914560338515234e503a2aac21910ce050a2a6c5750471) (ReplayFast.packedGroup 6 0x2fa2275c0e30c6a07bc92c44c58f0216e2028d30700a1116634d87df1f8101460e5823b13260142224c4810f79038e24080e321ed0fee04e82df087206a467b43838936127427540e3813a0b7c1c18481098a473c69f8a5703521fc41038d9519ee19ec3ba8abb08b20fec61087cd268a15fc3bd8d87089219d407e86491afa17bc56e80e30e1d1f363f88d3f00ce1efe0e291991192224c3e6916087f7120404e82df070606a43f882c107f515fe3f893450fba073431c91df0b924bb43c587c10afd1eee3f8868b04e23b8490641b3836649b2262c09d05be0e0c31c84810ffa1eec3df8c21239e13148ef82010d16019c52b8a1f1576365467b867b22e2061490687c10142454435a8d7d0f1611246c347bf8ffa1a7404e82df070618e42e4820f23ae473c99c91af23be1ea634589f08707120487b83830f7e12043e987a9052a308455d8d3f08b2365433d87e88fa71efc1c187a9052a1f4c33d8c211a7e116c3f4cb3f217633da3e9c09d05be29445278ca48f7f120404e82df098a1ef661d83fc8d131f148d54383890243dc240868904b2027416f83830f320ff2344c48121ee1eec6ca87f10d1234fc1608b3f0ab233da344c775013a0b7c34587f10d3e17241078689104e23240868af90fb61e723ddc48121ee1ea604e82df0f331fc43cac455098d1dd604e82df239e295c65243b18f6a0ec23b9c46513dd1d5e3409090884f200421386dc8ea711848a0474f912e4b9225dc1a709751cf6212941f08551c4e2188a128dc34fbc033406f8b9201ba361d0f923411b0611f931481ff35bc06b80fe8c8f1154850452788ae122c2e788f90c8e149a35ecd4128f233e2359c243262915fe2f289c08aa7019c66182831911080e65b8d11050631d20bbc57f005505ce36090a0813b1cf40b98dcb0c7a0274101867f0902092c2c381770e821dcc3a58cc718422b7469f80f71d2210d40cc80d7032e35f467b8c5f08aa048480f41778e7a120404e81731b96092c2c3820320961dcc3a58cc718422b7407b82011cd6035c0508d7c82e72cfc04e821d184102762a9873d013a4a8c0bb8d9b0d7a0f540b941778e7a4a8c3438553040602843b98cc71afa2cfc56e8bef02ee361c3598e751ad9154e39e8545048650442a9873d013a4a8c6cd8d3f1b0e35f459f851b23c5154e39e8417841e090c34c86870fee496435686010c12180c4c98dff0ea64542172c4351a2d089e24f85528407089c39e867f0dc2080c31e92a303021d042c387730e8a34fc6108add086a0b9467b8197233e220c44391e1209e23b43ab893885cb089c3b98d3f086a1b8456e873d04064a8c6108741082e35f417283f500cd105e3b982270dc22b7439e8203254630843a2863d0302161c8d685a51ada361c7d1827da09e21947e98c8e8407089c13e82270d7a0f54370877502e734fc52a8a59167e2b7422e818f02e60a341014173a3c611743f58207086a4b8c44188df08321d3c4cf84170f52221c47689850cfe189c2ec86ef0d2a1ef436189830fa605cc410911d0e2606ec4884775844e1af40ea86e1013a1cf433f85c51a862d0c5708207086a4b8c4cf88830f6a1dd48828d708eeb1a1c31d859f235a06046c58d7f0b0e146c3ae93711d851b8639e86871db6089c39e86bd131a09f613e87450dc22cfa13ec09d1a862d0c13e8c24844f1dcc39e867f0d0e1dd40cb84390f2a18f443f8edb0302308456e8587040211a48cf8883110e478482788ed044e1d5e6c385f318be16a496787571af91e5659f821d22be30823bac7730fee1cf43438cf70896479440a87b50eca05dc59f863d10fe3b6c0c08c2115ba161c39a8d7d0af2035c6c389b30b5235b20bbccf7043a05dc61081e300cd1dce04e8d9a8edb24ec1fe475d8d264e0a2a9c5190aa51986330923c8eaf12846b6474b88ce11a45ea474588ba11a45fe47418402081c5fe41779a2a05da39ec09d0e23120487b421d831e0872360c6c11a0e116465146c188be115c65544958a6e44321b1c59906c5118e68e8c8d050633121f0c597010e0cc21efd17721c20a9488741778d2a189c2e292c50382470c3ea84630d8221dc43c92311282125437788d7130a1cdc85e83e102ee0f7a2e7c4350b9d0b265f08ab304023a4406b80a119d1080e21c867f091623ec47e88850e6e48c4971919f043203c403e926303b6285c10187bb037e0b22309c7f70d0e4b143da89908c1b3a8c8cb41778e2e05da305c197031e2c422cacb41184609f46a044858cfe2fec5f08197239508767448485040219fc10e88872462479a291c4350872335a004c68500110e862d2930c86fb187420e915282ef1ea431386950cfe171436187bd0fd2260c41081730e960df40bb8944859302144ee4213832e20da0f9c1d703a2084c16441238faa1a5405f81c50245027693a85230c160e8404e92a3184102760f9860d0a4610e46ca8197013a1fc46108d3f0e2217b4309409d813a07cc29184390c1a065c31087f1074219fc6108d3f145e211c22d88bd00ce220c44388851f6e1ed49a2892711da255c2fd85e50ef64b3c3518d7d26d2127c2c385951b0e35b42678b948c1b148c0f9860c8d7714843ce460d89023084262860b945e019a04ec1f3013a1fc46798c1d145e4ae468d41f383e61aec6ca86210a461fc4388860b1a7d07ce2918d950d76)) (q (ReplayFast.packedGroup 6 0x3d4224802909022bec5a087f109b62c7427ad38f09d74ae403344db86fe0ff2224c6350892117e1219258889306ac7e292030c6a1a0c22487f10d4e477c2dd826d0f821e2c41341aba35a18d42f084810c6a06ac22f442181ea2b7a0d5c83f08422acc26d8421107e29bc31a8c5f25de20fc90184811356019c65281ab0829136e014883f084220bc56f4421a35a18d4240812708be2154977842108cf03d467c442190aa00a4233863325de14ac31a86830ba2063421c86a718be161c41784bb1b12021426581db10f221f446791db253613bc95f84210fc60eca25dc0f51add119e42a92ef0891117e1279258882b070401487d10c6631fc43b88d7232634cc20a8d2c889300a4217c82f168110563498b8088071634809419ba096357201fc03f03350fee01a859c852319fc14843e18c1e288a1e2c7fd085d09ae29b826a80fb19fc03e43879d7200a21c0c6390975013e0278a06857f20cc014419b8dde066a14fc63314750a5613285168523189c2ec428d80f648a2137c267241507ce22f818281eb20bc014409da35a39d46bf8d171b1100a604e802905bd038e0e2923b233100a60f980e3262a09bc014823f035234fc07a8c21233222444708d9b25a633da07ac0e303e609bc98a8029047e06a469f87f118421efc67b4029805209bc0f980e3241e161c34180f507021f2479b8bf3030a127c13e8d7d266621e414a8e751b0e0a7c146427d8f9216d207ac0e3241e09f41c0402981c64c5439f80e3262a0e1c014824315b900a60f9829f04de038c0148f37030a35f415f8c208053038c240826f27fa1a0c02581f300520a441e280f50d020f8426d88aa87c32bf46068c4d17c503d66088b2f1ac603d467543c5963e34c466d8b2b17f90e1e071920f0b662b7214acb3f1d5235b20f9c0e3262a0a540f9823f0052019c61080a11afa0fec7ff43818052215214ac0e3262a1cfc0f941838d02035c0c1848a84df00a403340fba0b62f5407d8c1683e700a422441ab84f207ca01cd20f0f923c7c2a48bf28053027416f803901c61a0c31a8029035626343539271235a317c97785871b0e2b741c0826f04fb1f2479b8bf30a920f14408426f852a34fc59f84db04fa35b4103808504dd0e06014915f035509f66cd845d1a7d06ae01c80e30d0618d424086a7262a17848d68c5f0b0e308412785ef24ea361c05080f91b3635b43a2827c807300a401c915f01c600a401c92ef1afa1a0c938898d090206ac14f8add051a361a14fc4351a7d0a3606b80e30c6a1a0c35385870caa1f246cd851b01ae1a0469f8b3f19ee136c103845d0fd612bc44185cf25ce249c3ae812f1bbd06ae34192710c6a3cfc0ea859f0356100a137d2e703b6191443b88792462249c44288fd26420864095848a83571a0c31a87c91e6e47bc0d581a30d9a477c338826e8073120401c80e3262a093c1fd80e30072120498a824f0d06038c2f78c21040235f468b8c811b0e222473a886b1ada0a341f08c8e830723ec47f8885053e4d2410c416f8342060a01cc0e30d063b6c014816f086a10e401c8d3e82df49d41c38d9a80733cd467b4029813a0b7c0b780e30c6a105401c802883e722b42f0824e8073038c2f084668053105401480e30c6a05bc79f85c90d0e1a642408039086210d433a87c91e6e045c0d584c517e629946a1838103e64dd201cc415005205bc071848100723cdc0c284c5184a36043408b430ee6332a262c7c917e63cdc0d586871e3e012c9cd403982de1054014803924ea332a01ccb3f007233da233c0e30d0e120412786aa807335f401c8c20882b00a49778d9a805305bc014841508ce10c421c877904e233da233c0e30c6a1d2c0718c21167e08043a785e1209510566638029082a10c43bc827101420a5220ac0e30c6a00a441f904b08ce038c56e848b11f246b462f8927098907ce0f9939a8053038c0b780290c6a3cfc1c38431086a10e420a41f38fee07cc30644158c6a172434c8a571a7e33dc3fb87d90f923cdc0d583811e422fcc0f9860d27350e1e0718d7d18422cfc3409119030a3cdc26d4029882a038c0148f3702de18d4093904b198e038c3438387087233da1c3c38709b72cfc0c68cf6805300a420ac0e30c6a1a1c56e82430d5500a60b781272096331c0c281d501c618d42e486870d320e1c26d8ea301c610d421886351e7e1a1c1ee84eb0052105226dc0e30d0e18d40c28387024e038c21a843103aa18d479f86870d4e0f742dd8d7309b613ae3e481e3143a1c4a26dc43107ba18d479f86871f8a105662b8294870f038c6be8b3f01ae2fbc6c386a71cea161c6b680850aa909c63e4881082df038c31a816f09d615742dc92a3082a1a1c3538c5f0a86366c0bec6350b921a1c34c837f0fe21f7458c93450ce61c840be84db003608520b7c0e30bde038c24084eb254616e40d486750d0e1c3c1c3863504e205bc20a85c90d321a9c324854106da48bc03184f504021dd623280b889eb30945e28b1912ee13d48cd45b981c613ac95186350b7215742f780e313ea038c62f8cc7184235b47d18d8704023ad43c09337040916e607192a30b711c3e31a92bb04922064956467588720a541bf8cfa8c9327b45ea8ccb13d632ec2bf8d17197d13166b684c51b0d16e61c3874b01c616e42f7cdcb15b916e6071927b198e35f461080f701ae) (q (ReplayFast.packedGroup 6 0xe1c16f405b81ea1a1c0c1805b254606aa0c1c183005200e416f929f127e22343dc8625073222f424283991a824bbc1ff418381420e6402d818318460dfc1ff41838d0e0e64240847f0eda2b7a02dc029105e016c21c8029030609f411686250f72223c45e80d725462fda13ec05b087200a4116888f01ae02046bf422d80720b7a0c1c05b005210e401c82df0c4a1ee494f888f117a24fc06b884b1afe020458d8bf718fe4bbc67f40818d0e11fc607405b805220bc34280290072016c16f86250f7222f4050927117f5016e01483990072120416f86250f724a7c45e893f111a02841fe8d4125de121201cc029105e00e434181831db6016c04081a9045a39d48d68cd9156633a41728cec845b1a0c01c81a900b63b6c55986350d0600e40d4805b0d4e00a40c18edb0102336410c822d13f627e467c857f0b7508b60148635007206a402d81830102336410c843519d23ffc033421998be339467c8ced0fe2081611684ea8307016c01c81a9013b4a8c5f0405b805220bc02d4095a4ea32d202dc02900721a0c02d8edb0102025404e87f1235a060c27a8abe830702042aa8439040a00a204ec09500721a0c02d8edb0872027456f4095805200e4341805b1db6020404a8183157e4e3c2aa41838c6a1a0c35387f100723b6c2e4818304322c649a285730b7508660c18439010200a40338205a71e3ffc6974183810218d462f855500521f449c79199038a34cc64f8d2c812b00e43418edb084202546bf805b0872020431a86831a8235bc22d8597030607ce1ac8c90812b00e4341805b1db6020431a80951a8235bc62f80290c5e116c1008223087236248148591099642242b78dc1209e225444288e106ae24544968ab7040a1944322851d0832087c0038135257d03fe9c7806680b703fc01c868300b606ae76d8a8e82fb49c454740ff8d0605f473a803902fa46b404086350d061b0460a8c0f17f6308c34080d7115a12bc444892301fe497a0bec029010200e431a817d18be016c4e78c0f18162fec61189cd0d02035c3f884af0afe270444380670f6a25443718bc282fb049c01c848102fa1b042dd824a82fb00ac01c86350b9206ac02d8c2303e61fc458c817d268a1c8435d41ab8056020401c81a90d0606ac93881f38c6a308c4e687f123be17943e0864d10461f6c935876f0a6906ae03381270c3249c46118be717a604843d7868f2035020602d87f7007206a431a86830b9200a4050882f0d4e1aac76d91df0b0e0204033837f0fb207345318cf914be2b7c6118d7f0872080406b809d19023a442dd88891992116449186dd059a14943c787630eca14f407fc49f03de179a040c0a1005220bc31a86830d4e161c3fb91df00723b6c02d81a90fa202045678a8f156626ac4d78adf0d0208048cc8461038a10e43a98ca51156224c44a8aaf030a236c496920d07c645443e0831106261ad4a16878b15a902060508029105e18d434186a70b0e00e476d805b0352020407f81ab13f627e41648ca5192d06ae01c81a9014200a4417808101fe080421c87531ffe0d5c51c8a37194a32e207fccf91afe10e47ff40818052028441786350d061a9c2c3805b007206a45f089cf181e020421c8bd30c6207ca04ac03913ea1082040cc23139a329202dc6c1007303d401480810c66016c79b8185090200e407f809518461504687843508ca11846a08cc91e6a019a07fc05b0c6a09f407f845f15bd03fe040805b1e6e061401c827d1afe1a0461d8d41239622244918207086a4b9c34186350f9247fc24f808524be12ec73a8d88807318d42f0805b007203fc6a084350f92481c6b78081005218cc341863523fe127c79b818515be02140ed887910fa22148ed821908aa1de406685e30de2161c41c8d8881ff30ec02d409580721312040c05b005209f4217405b8d06120407f804b0d0603fc86a80810356480c67489f915661a0406b83b119b2119c21a8207194a025402d92b4876306ac20a808181fe1a0c240804b0d0603fc86a8029035611241d886bf105e0202079d2ef07f902060c680290c6610e426e86350d0617445308a5d1afe2b7c6a0868101ae081c945914f25ce220c44485fb037606fc040892712461a9c73a85871b12146c7588e970a7e03cc25643b1889200a434180ff21aa06ac90186350d3211fc417820f031a00a43198439096e172452f8d7f15be035c10c888711a248c463f945b00ce06e475187d9084e0dbc1d8945088931a0c07f90d5005210e40d5920314de2cb44dc868101ae11242178b1d25de329410380671dbe186495a444980521a0c23f842e81ff03fc22481ab0c6a1a0c2408ce919ca13945f080f519f21fc445686a7049e16b467684db19b2134c44a892d1dce1dec9a283fe89cb03fc6728449005206ac7e292030c6a145c2338cd9115a4bbc652824300ce016c2728ab28a2f03fc0d584158d0600a423f882f19f103fe28b84390892063401481ab01fe20bc2a040ff81fe112431a86830d4e16b42a184150aab49d403345438902136a2a0c0290c66308c6bf82010ead03fe28b8449035618d40148481049e22b407f45178c6a117c224802903563f1428b80ff905e03fa28bc439031a00a431992030d0611fc9778ca500ce1f4463f861910ee21e446b88851236086455f80d71a5d03fe21c818d1afe03fc56f44499622) (ReplayFast.packedGroup 6 0x26848a8409588960eec7798e9880b702e402d84350129016e0c5806507ea06240c5805b03261fc401c8359188e3ffc39a8c7483270b84033405b8312062c05c805b0072120409382551a4e191a0c5c1250172062403380290072060e69d938f19e102e60c180b90072112c07a8f27239e1cca0c4c03900b6306a0c1c0b900b600e460d808f0072473c5248cf1194a060a05cc06501720fd402d803909022aec01c8a3f0902049c12a8029183608046dc889311b60624732855306da421a0c4cc8d0d52347205cc0b9087200e467840b980b600e405c818906ae062a0c4c039031208043ba818b86fe331205cc1270072291402d8039031600e402d819317da080472b80b88327016c01c82e11835062e5e882e1193906261bf8c1e80b700a4417805a82e700ac08689e482873e14094901481eb00e46cb405b857e016c032915f01ea049693a808e81eb00e40478617005603d43f88dc508aa2924386882681eb00e4014806719e234ec5248ca511a60b7a069d39b06050206015810d046d016e15f805b25de023a02dc0650102016c4ba823b08aa00e469d843502e639942a9908a814b12e47ab8ee6812b00e469d405b8102023c0338029007212043e88abb148a2b6469d8a4b148e186421a82070fe2122c47c88fb11fa235c46f8885119e254402d8c811af21cd42f28cf10f6a0dc42939257249a0ebc1ed84130312064c2f987ef0fda0a1c15b93990dce210a047c0390e2102060329185007200a487a91cf15b2292499c844d01421f6c3eb923f08fe35e48cb82cb0d16035c40882df1d3233c40148439111d016e142805a80cb00e401488331675016e0e383e2807300a4417803901020b7c10e808f007200a4343805b1db60b7c3438fdb08aa2d044dc89bb164e1fc47c78735102a1ed43e387c3165a019435a408f80720204343805b1db603d2032c77b0f1612e4598405b805220bc02d40098d8e002202dc1250102016c01c80a515ae050c04a8e8900ca2acc1fa8a6e80cb020411184810496161c34386990fe238a404a803915ae19fc01486250b8a080434b805b157e019c55989ad135226ac21a87d12332038c0e2822511562244449889506ea21340ca88850e6e254446d892d043e0f8c38b806503162b3c069895308aa22a47c788150f6a1f1c35a84090bae1f943bd84970a5a023c2b6418ba35a169456584cb15a9050e56f80a5814a49d40408125014a0ec4111803905be0fd42ca40a58102088c24081430496161c09286870d321fc471482010d2e00e401480a508aa0b7c0338f8f102a1714312867f0fa2466423080e3038a1ed43e387c31122224c13088850e6e254446d884d0bb6175c3f283e300ca062c37284e113ba3a442578ca71432193435a40a58102088c092805b014a019c092808100b64664448888503e61a0406b84af19b107ce0408029024a016c01c82df19b233a474491ad162218f410c4143810204946d9814300ce02048cc91e111f207cc2454143886a3502092c05b024a050c13c837f07ea2ad213cc143005202041008279135e26ac56f806709661f445578f1d154109e60a1805b1565050e092814306fe0fd41d84143824a18f40c085870102080434b8039005209e48f287b505be019c2e286250cfe1f448cc846101c607144488893112a0984442873712a2236c426886b0bb6175c3f283e300ca062c37284e113ba087c2448e6b028603e415584cc84f3049431e81810b0e0204111805b00520b240338c97045b1f4423080e306de3de2092c4810102088c127803905be1fdc10e92590c0e23245a040f585be016c10e8b10810303d4040409d86ae30da040c68701023b6c092868701023f6c04e803905be302c57d92dd1785049604e812500720b7c02d8bfb17c22bec1bf91e502fb342c033412598460276343808121aa151404e817d0fe20b041219411024a1dec356858700720b7c33f86870052019c68a8b2716622cb426584a109723dc429c417d8d0e435401c82df236235fc5a08d6f09420a4204ec08104863ccc6a0841701031a1c040822d04f205f4116808104f20b941fa809c85cb020411687f10d0e1a6413c92a31c520b9404e89cd08aa0c42172c039010208b41728435040e0b7c33f827925461fc45e58631013a4ad406b8735181d0276116808104f2016c04e42e5845a020417243118dee3e3a172c27925462fea13cc27905ca4bbc54742e585ca09e401c82df0b9629ba172cabf04f300e416f827905ca49d42e587f100b6209c58889bb1372396c2da42e584f249d401c82df0b96081c21a803905be19fc3f8805b23aa2c440338619256a035c39a8b2c84f309e49778bfa84f300e416f805b19b209e43da85b484f32c749628066845b0b9456f803905be02046a08b4125b6020c648408180b61fdc0408279045a209c3cb802b013a112c79384b2859b11348a88f27232d09e60408481045a3ccc8af824e845b02048af8c22810308b404082cd062102063fb868700b609e495182e502fa2f845e9844b23ca1f0c40a87c7139a273c05091970d6a02043c8877b21663052172d2a3184509e602d82e5045a09e430980668763016c67c43118fee1a1c02d844d10261ed413c92c500ce0b961bf8c2303c633e213ccafb04f22d02166c68710fe18c40be427d83ca1f820d5d16300cd016e01c805b0307))))) (q (q (q (ReplayFast.packedGroup 6 0x368c5a9435b87420d5e3028c5e84bf20b45d8868d1bd5058608e81612435017e01980a900be09bc12f8ba9050f0934249425f86ae2eba02fc05f050e0bfc5b38a8306aa04bc5b9833f04bd0d5e41682ed80162ec215bc0c3056d017e02f803301531d84408405f80660a1c37d82ed174227145b382ff04c61d0c39d84dd0e3e1c6c1ab8707245e13f4280805f000605b406180a906b34a3c1d5435784d60a9c7e88495222500060008de8862741cc7dd853720d909be1378b92861b20a487b42ed80661bec3a18e2505da1c1c1d5922e85db1d0c26e828705fe09ac04680330df60a1c39d8aa10e3e0bb2046c12f026a44fc7f78fed1fa21d1c18985a10e2a22bc0468fe485db0a9c7e89113221a14dc53f42e1916643da135cf3d1f363e747ca826b0e8e14dc375890885933cf47cd85371f2905c679e813902e104be0978f3d02563d2a097c12f026a3ec2143c033009b01341304275905a2ec2137cbaf106620bc5d4821d17610986860881084bf07c47cc82a91ee907c615982a722210586038811c82bb2b64098cadd105a2b7a075cf4b0566408a049c411061a0c2c813404fa2660c348be403396ce013c019809302ba04c487d83d922924484075914723922a0c5d4859b0b262e648018ba281d7142407580a682bb00cc02782e1060504c6019806d0606010c027809f01d707d484c40938066013c18182e106060a1c019c0eb0a56013c8a682fb21962d9c7c282a321f60ac48a49143103e44fc019914b0e8e1bb4181876901d225c404991f90a964514255808703e103ae0278f85009e453417d90cb16ce0a8c87d82b12292450c40f913f202a0c0c075909902c2451c5d8856505da2e8a075c04f229a0bec8658b67054643ec15891492286207c772871f07c244fc7718303017a024c076801108820fbc9a184f9150e021c5ce4093a02a45348a381310aca2b7c1768ad4809f0c0c5b3815d01d203ac027825f01262a0c1aa834d16e5097e036809f15060d645c981f50925024e027830302ba03ac07482fb017a01a40498dfb200600ac12f811d03ea09ba0f8d2f9150d05765b382fb060602f402781f121ca057485c83d921c6007c86f82c904c243820aec04f03e2439c73c8e7b0606010c036815d21c2277c8028565026609d41a9c159210107c65b382fb060602f415782a103e24444889801f221a0b2488782618a5e2e820f8c30316ce277c157804300da09848be902302ea3c2c8bd815d22ee15945d08ba30a5e160c2c091b522e6181432e938103e23dca13ac0a3236a2b520aec06d0086057413a426180da0c0c02182fb017a099c00f826106b61c7c20589fd005a0b0c8d0934317422ec45c38b5308ea3492027cb67009e439c1568f9c809f2d9c172814b0e3e0bec89f804f06a643948708f6b200a0fec86f86f90e750d4e89f82ad1e963e5c18c81330aca3e4c40f84870d720afe15f83608297052c7b582b321c5052e15782ad1f31013e5b3830302960d5c8728f6b200a1d1c159812f0632438c02790df21ba1bac1a9435782962d9c17d82ad1e960c647c9881f16e62ec4161861b26862e1c5a9846d00cd0d4e24386b682972d9c17282fb0606052c19f831195060d545b942e59b4e0ab41508f7485c3056484c428780860a1a164c04302ba03b215fc8f71189096e274825a806b13a401a42b7867e3ba2046c81f011907b696f81ec85232a0c5b9835717250a1ea3282fa83e307c44ea426180da0982142c1f504b109ee27e9200806b00d43728fbf286a325213cc3ef0c3908b6284822c84eb01ac05184fb0a0e2812130c04302ba09ea116c1690b81089e53b8ae5010a2d82112c48106a6440210fc0431bf508763438dea84331d7c874420d83aa15349a141ad835a2bdc0438af083e72aa40448a92838f29ac07e8a6c835b020c10641ab832a2a0407e8a78832b03dc07c8b708327064c5c28475172d064e234845b1715060e28d81828317064c0c590311abd064e6028c2308ba2fea0c5c46908ea34a20c4c5c500fa089c32b41838d2e244c44889291fa905e60d681791c0d05f6120896e824b351c2508d4a812b0d9c7b48293012903d66a687811961038e1228492811f0b1c180403f85820ff2014c125005100e634f82748053019c0148833007e023c01c8d1501c60b7c87a879919e1038e22b803f038200a405cc63322ad023e01f8029007220cc04787f10172115426382df02fa115440891cf149234ec3bb89a08173220401fc2bf007d025622682c31ef246dc1c591970cce261a032c44d00b719848db403f805220bc032805b007e0624047809524ea10d42188039017206a469d80390d620de41618ebd1ef23c9c1b780e308c22ae4501836706f5038e03380290fa2038a05cc039005210e4291822d199d0256047803f00ca02541fa803906fe148a04ac189007200a41008cc30356322201fc03f24ea03d201fc189011e060c03280b903520254033806503520e643f8803900521f440e2919908c20b84071889111260dbc442895111b60f8c16f8c891a76189433f82a923961f940c287b5007e115439a83d311661c1c8b9409585be019c33f844b1e4e0de401c80290fa2118407188ab239e0dbc0c287870366025437f8d54830700e40338e5d05c102e6014803900ca019c0c187f10072473c6788a49070e0b7c31c868b23be) (ReplayFast.packedGroup 6 0x105c3cf43af82be0dac15fc2e70082057c1b283af0e5610bc4fe883b0c7e0734393872516da205432c82be875f057c020814306120d9424883fb06a601cc6368e1907da26745eb823286a70cac3b5415f8286010418b814906a6057c22e82e7070f04447af435380820c5c19d836c816b05247be8f6b1e961d24376876912da47b405a8f92860f3df41838f9c85e70e0c17990f6822304448524317a5f243da183c3231f250b6e40a82bf8cb610720a1c0410286058e20f833b18d615440eb8079085a058c13982bf0a0a470215fc6c70f3e46e48f4414385c20b9c020841f0e3e09941c1836b06ca1544008801b27aa4b7c33e412f825e050a154d45509250a9e411906b24d50a163f8943a84f7186c12a426b82be429a094cfc302523ff20f3cb73005232c20b4ca8300522b1209ac1351da5056e14290a281533b947718168808301040ad8033005202361848c648083056c046826b21f602a41359113011a1d0c70d8503060e443402086fb21a21d8471283b7222e412448591028083444c375874309ba42e402081e684d702340ad826b04f602a6054822484f7452405483d884d70234054808d02b60c0c5ff826b05420d4c3a1850b1cf2010c03590f084d7432c8a586ed0e86386c26e8503228e4514020852f03cf1ce4255408d82b600cc01481e721f63dd417281f1009a0bfc88591130df63dd416d873b222a1c243a3808d103e0c5c15f878283cf056c0b281e7006f00dc15482a71f31079e0f382a7009a0b6c3a184dd04d620441bc847e83cf079c37d8e25075e00cc8a5905d009a3f7484c82e1048e0b6c5fa9143229a488440f8b4110220de40c683cb04f633a20f3c6fb075e01340f382a71e7a0b6c5fa922105570de41f141e78df60ebc7728ee31f0a426416d8bf50e76450c910914d0e3a1c6c40f916f070d05a60f3909882cb0b941e990ca82b7056c005816882b705941bc8165102211fc168816906ca1c140ad84910ec2094c233876b0556476418f43e388ce0a2406b815c82cb05940b4815b06020dac1b283e3287602843fa8461059e109c27f912a87c705a41b581650b82124412984210a120f8a0b2c15b102211a40b2847f0592119a23fd22f0f921c1a0b2c15b08d205a41b5849104a60574144816508cd11a618d943a88cf35f46bc882d1afd118632f9346888335fc6a588311af105a6220815b21ee0b843f888150d161a34383844908c205a413780291a960aac632446186da16f43cb92f888930b242068ba088831124018c2e100620e82024c68d287619b412e855b09fe012422080a2881b00a46a5416581ae11841648fd1003e1032018c03102ca0f8a230c3db252e118415190e50a663f2a230cf9b0a663cf218dc66d04b9056e16a831b06d60c6c0ad815f05ce108422ecc6500522d9a19bcd5700522ea218dc461008611741b28789063637ec19b89e686371174005845d06ca0c6c3b5446589220f8a230c45d05ce109e213845f8922094a22ec2e7089311741d082e10891117622e83a1874200a4632445d85c200c222dc2550841115e0188449850a0f8a220c5bf1bda170221cc723152a0a6c00d837f0f4110b621684358e460d14635829b0fba01e4464866d0eb223c2217c15b0086373a216c7190f3e1e6c363875b264a47a2213c49108410f6e1ed8f968843422c7af82a32101105e28f8b2487b74384151910e8657105c8be9023065a45a20f9cb0703e629aa18dc31b06550a961ed840d025a408c1529004881b3f2c1528fea87c7420484582a521490c6e1f1900b063640421f1c327064243ca195d01f22160c7489843299f363e744be8f98864b1034216430b9fde3f641928fb085570ca4155830b22250b26195917907c63fb2155c32905920aac8bd85371fd5105e20882b11f3a3d2c1968f928823439c802832d21b9009642e829705320b2c41586c5004900c6208803085e74d0c179829c8823104415282ab1ed5105619290248823438c7cc82a322210ca68b98f950556443218fc31f0652445418d9136863f44c48b6831f22150fee02e869d268620a43038e1286530ca419190f287c714c48ba43db9fa204b4805432b9d1a14cc2978fe6807b00f488a90f3064a402a01ec32b007a0c7c813432ba26e0cac80841ad81ee06b21e9c2a31f09050e0a18fdc80670f4c34388150fe21fdc3f380330ef62e1c5d8826f175e1f3c6258aed01c62d4c23a93ad10410f4e13783b580160a220f3c1f703ce18721d8c965076220cc4188bb287632eac4178bac875f098c13382fa87432da45af883316c90c2e29b8fd082e349d41ff405f80be05c2112c22505420aa48714225a1720abc888409d813a0894880835515890276550809d18c90c1e887852f22190b6e37d91d884bf45948b585371fc904ee85282a9211504d609a9011060e402a09ac30b0769017e09d81351fd100ce02f914d0066097c34282da870f2d040418ade84bf00cc5d7825f17510dee02386de8067017c8a6803317521a1c16dcdeb1762207c8a1403380be452c5d789c5174200cc131882d17621fc440888291bd61c14935865d0d161d8c38382db228a14dc7ee427b8a6e14cc8a2827b228d0de640883cb06f106565a3819514f10de6917868d10222054723934680bf017c1378baf04be2ea48d68ff517322bb41ad8ba3092609341228a8306eb)) (q (ReplayFast.packedGroup 6 0xdb41d0879711660cf43bc85bd00860a941ef4031804204f401b82e9006100de04987f1027a008400f875100820b841d08049006e1c04023813b098e1de416e8707026607aca1880691bf6028c31f857b0a1904ce0218033026a16f43cb8aba808304f417083a1006e04cc09e82e107420124010870104c6054404987f1003e1d44020926b1191054609e802105c20e84024803702a20b7409a8347157507ae3cb8793068604e417c419d9aba00a45d741778f2e00ac13381b282cb35746028d29271e33820afc9d91ad635e42c48d84827b002c04941398ea2098c38081c8826f04f436e4093803e00840ce90f721b6024c01b81370272053424941398042007c0ce90db0126012416e8138826f008400f819d21b6024c0248701006e011c16e813b21ee04dc09cc135068e1daa049d0db21ee06741748464806700cc09c80928277012486280368267053409d9098825b07ac7ee4041893612740bb403380823ec200fc01f0016007c010803304ce0592049d015025a451a00fc02100660b7400f815f0092436a020cfdd02663fa200fc03300420b740108779004200cc020815f05c6007c70d90db08ce07b40498531224904e609c812b204107b67ee8fd105423f2a020c15f0082436a0afc02105ae00ca01bc03702be43ea0f5d1450a62451a0adc2e9004100ce0ad800b02b600cc01081d384c60596908803c82bf00dc0b2415b82b60d240af416583e23dd20b1cfbb1fce17547f8413787f237ea02fc05f1f0a3f7409b914682b7008417480328223419c56c4043958a2b744198ad88067010c18480328087056c17c80410222056c17c8041008600840358349009201045ff8e3f24ce386c0b1871d01263c047068ee31e22160c2fb4163a4ce1d0c2858d8e82b700cc23288b302b6057e18f876a82b70d940194159a8522cfa088c15922524202019c3a100660b840244093a28e12c48874049844a43ec1ec91488083059417290fa806700cc18f8aba807b1ddc35a4033874200f402492f9074200843bc8033008216f408c8457045a116a020c15b07b500ce01087790b0e102c0198041066d01260a9814f084101062cc8440807b00f41a78aba80671ddc56c89ab0d6a419a012c06d03d60fdc0fd8e428043010401081d3004a1fc40b140218082074c408815f00424304008801305360a5c36783e70f0e0b3a010c04100920084088815f102220341e881d301261c140198265067e0e0c24983790796091c163846708fe0ffc18982930c161b741ee820883a7057c4088049101a0bfa0afc1110016057a0b1c341104d057e02483030222008402090db015e052e0848159092504460a5881121ee0104024880d02220bfa0a5c04100920bec87b811182960c5a012c14b00490086088800b0041052e1a084388043012401981110fe22054345802106061a3438388110e0a1e24014804104ca28ac5628d4b01ae0b247e185bd04aa08340d981d282230124020802105fe0c0c87b815d02961dac86d83551dca3b8c7ee83e308d20284a1d8111043204ba0a5c33f025e124c036808a81271c8c1a083a280ef024c357404d8cc62052010c0490082052c391834502be01346358963053601e403b8021220e1f748e0849304a218048b740218082052c391804d0536008400d801104ca1b1c0f6415f8082052c391804d053609cc14290f6809b01040a580490682013417d41578ed6436c0ae83550d5d052e026814a828701b40a192f2804b4d0c012414b862e0124020849325f202bc094810921b504a60fa93ca8213052c8658f850562452202ac1291ebd012602080550666012439180b588720e8a024c05505a202d4024836b08ba04240a78153070d0426024836b08ba010402a833315760b4419589fd0e4a0c32024c04100aa0ccc1b6804924120adc61780c30d9e0b3c248896e8093010402a833306da0c2416a82d102124d0c1a9815700920f8a0abcfef1f6231bc7f2410980820154199885d052e0074408922d0f0d02d602080af8e3e521a02ac041016a0c04084805502be45ec05a8fed226a02bc8bf815702c60dac55d832322d5058e02a8041016a0c0489a815f1fda02bc8bd917f02ae08840b18f9a844345fc7868f0f107627f4110836b029e105455d4221808e01b41bd91390145055e3a68305057a24148b5411180da0dec02381110145015602080b506020154084c33b0e460a6c008826080ab010405a822106d60d9c180881100aa055c234847f0891015618088110e0a1e24132838321820de4008805504de112414d8297005205ac36783e71a9608d4084924b0316097a110c0b50442096c0b1c041016a0c040b1836d10221e24636849121820fb41198dae82c7010405a830106da058c557830b07f60aaa12dc04106720d940b4812904f643da110c041016a0c0412d806d06f6011c051863f04d627f441d86c50e4e1c940e690c516da0882135c26506720d94179425b82be02d479e8f7d015e3df4194896d23da0c1c147422180060b6a0b1c4910251057e05a830100821c7c11040b5816a09ac05a82e721ca010415f872302920cec14d8f9b04e6058c29583d322f6152c158825b22e9050e1fb883a822327f441d81cd0a0e107205ac15f06d60b9c02083af06761c8c0a1815f053609cc2958041068a02d422f849102210f4e391829b086a) (q (ReplayFast.packedGroup 6 0x3c1279315099246b40c7804900b200a4007824f262a13248d6802902d201ac6a3400f80b200a4590816900b200a46ae805900be4bbc02e80291a9a019c3498591099601ac3e8800e80bb017c3f892ef00b200a401591ad144234240e0806d0992329402e8cad1a4611ac58b80b919b901b62f692c480bf46b402c805f0052357c6a686950f9e1644265806b001f00a45148a25010a18cc2958431014234a4103845519c2063429d81db25ce033c06a887710fa190c4a091db037606fc27884ef001e1cb4778406b810a00a40c7806b265e3382035c18f0cfe0214014843108964f9c694405f8052351a02ccb9315da01648d68a8317320dd45d1405995da2a0c02c819d235a483c5cc85870c6a009497787f123be00ac4e18ba300ce06cc0e0829119a2079a02ed2ef08960ff202ccaed150601640ce8085004a4bbc5d18ba500ce1a4c26585c5053e21dc6304059a35a2e6202ac4cb010a164440e4049958e35246a7854f180d011e0e087d11a050106601802916a100de3e892f0804b00a4010c82f1761007e00f8083010e2ca200fcacd011229c2003c0070e5e0d7c53e4007973602245774001803e00940008339000e053c1b6801f004a0004003814f067227f4393883b0292008401b811f0afa19bc2488be4806f0ce40908731018a15f2010c01f004a0004003814f067200843bc8073107600c44fe87250e4e1b4436280b70b7a17042838c3116da116432d8b91102500c60ea81cd1b5e027a003c031000e007c01280010672107c1a2836d07f6054c1c383248063001c0128001003e0ce420f834507f6012486d400782b6000600f8025068a00c41fd8021000e43dc6178c6d00e6124c0a6820b018200040a183e705f2508c7a640018e4a1c9c17a804706f6380c6e7806b03ee02a400180011d4500c6003801f004a010419f807309260534045812905f1001e00f8025068a0c5c00f80210062002c00382f521b602bc08440318062007c012834518da0fec86d876b02ba0d541fb80551f09001e018801f004a124c1a28021060a0cfc00582f921b602bc0ae805f0ef2119c01b83f7015a020c7cc8f851f3a3cf47be8f93103e03440034055810602b201bc5c10b7a046401b804f87f2094201bd22f07fe07e46ea4031804a124c0a3801f004a00c417c913f02120c22018c01f004a0d14039802105ba00c4636855107f6436c3b583f309263dec3bc922f02aa119c09682b3009d00c6010801f004a043c0058493048e055405682890ef202bc01087011c4a00ac132803107ba1a2c7c583cb07fe0a4c8cb40318e0e0824288818f02be41ba012c01f00aa00dc012814907f6008401882ef05ae1de43b583e3061500de00f805500da0094018802113fa154439183fb21b6055c3b582dd006d01560128031003e008403b805505de00840188025003e02bc03b805500ba0164635927521b50156097805509220db203bc15d24ea399202ec02500420b8c00f8265070601dc01e876a804b017400f802506760c5a02ec365004901262488386804b0094020c01f004243dc02e87010ee201240e9403387da09e2012c481008200c400f8021001602340ae805900da00cc17a92f301d600940ba8ee28067007c01080410902002c046803102ba016403680330202124c10581f5014e027c05687790aee197402b83e305122f3c104410180da0d0416c82f907ee0dea075cf0b1dca0abc73d407f840e3b0a02cc12f05ea0422020c0210bba007a018c02100b20bbc00f80eb00620fec075802100b20bd400f872313fa01fc0848309074100c602c802101d60b8c00f89e500620102075c02100b20bd4075805d8d3a007c00587f1272e040402e934310520e841708607021201b472141018fe2002c00f80210ea2012446493d507421f741de810881d7016401082e30696008402c82f5003e01fc87b814b21b501fe391926680b3016497c807f21ed02d66af8029176101fe1b5805925f243dc02c801f00fe0fec03f8059003e008486d876b00ee0b740578037882200dc80a82af204501fe02c8383003e0994010807f268606cc36287010dea0c2414e806d021101fe010877900fd02b60ac8b3a80ff007c0568493048e008416e830500b20e0c13282c50bba436c23382890212059c05a829307e6465c1ee820900fe06c4305812d20e20abc81f40b5816a042403684810706049c13280dd07fe160c1cc815f013600b4080820900fe04b41b080eb118614c425484a723e209dc7e5410183460eaa075d173055e437a05ad14721c20abc8bb40ad8696016600f872300421d4402c833b0f360cec93a8c6a80b3007c010805901260be43808751015a012487b40ad8e4631ac14d898f022e004482a4059803e024c17c87230042016424981392372091c2d387ff02d9024e39183410169016600f80210ea2124c123872305f21c0409c8e2500161e6c182926721b6024c1ee870700b21ffc3b084f7195d016634d855f02da16ac2b9805881271c8c3a88265026d016600f872307c2120409385cd07ba0824320861d07de1eac16c8d6102c6016407580ad0202218445f836080931c8c13287970391010603b876a806f00dc8a68c6f228500de18c831522d900c613287510e461b1c1a886dc803f04f4010801f05ea0b841d082ef0091007e049813d003e008401b82e90062) (ReplayFast.packedGroup 6 0x19c0e08c7f10ee48c49a6898512b24bfc64185931a5e35046968d3328761f5425f90030fce329c3bd847910410416316888724620412099c559157d01fe080803f011a03fc559806719f218b433d8c3f010648d450a83a70b36164c6748c9700fe12fc67640ff811a00fc350813322be02840ae876b21b60d5404180ff08cd04ce096808d007e1a840ae8133026f000409ac437019d04ce33d86a10862123c5f281ff033e436a096c10102531a849fd4117937a1a2c8cb86890db902360058158807f040404687f1022e00fa08fc0290ab234a208bc00b011b1a8404690f6821700a4670810598fe019a046c159011a04040bf80670d7a0234080815902fe019c4168cf728f2033a073c7791021023612081010d42042c4b7878d17ca05cc3cf81590ed6033c0828cf914be362457a808d0b1e162c6b780e708cd04164168473206a361a080c03702021fc41608400820300dc35090f681a7480406940ff99062f242cc8330806f002c22a867b0d421a440148159006e0c2407f80cf040e0fcc0338e7f2742285443c884b0b0e119c39b868d0ef250ec40887e70f92062426440ff8d420c2401b81590cf600a41f98c3b00ce13240e08a15031e23a49e0846681174a1c69740378d4200dc22a815d04820da2012c127004901a62c4808a806301a401840f3805226d201ac2b30069038e00480e281671f1405940eb828a087a06fc0091f1d03462d1843e818b11541cb40c18c2210ca039c3c3077d00de22a815900e6057401b8c3b0412063ca1b80a98142119a01bc15900e605743b5862d019e0fcc033846b21b639fc1d3828310ee366c46b803680e718b40bf83f30ed6019c0e080cf08d6436c14180731b3600dc46e854724c6077c05480c480e70704316882d131601cc46e8d6d0a8e498c06081de819f35044168d3e818b35bc060c1850756082205cc79f16822c345828b31016f1e0485540b3897a0e92054c6331c9902361208102804309a413383c514190026229808d0042115401480b3254649d4004806d82ca019a004c0090166023401084310d0e3b6c31e818100da02a405b406d81660234951806c816f0024206808c8167008422a927507f902a6100837f02d202a40338c810b76220ca2e91e12556079a054c63d040200a40b48d17190235344418e750ca646ec26791e10cb61e5c0778b1903ce456c23b8066814b470c033409f8402467c44f915a811b2ebc229802108aa1134046927516f62d4c07f8b86811b115495180f30041022e25086230996029203fcce527de34b203bc02919c22c843708d2880e702247d593cd03c10106454844e804b076404182268043114c0ce84530d0e00840148009004a3b6c02082df262a090c6a58681005210c45908c050c6611540398ce0808300940108029001210346af867f0b8a1a1c7ed8edb00520024590812500fa24d422a8ce1259630142a2804101150096012816880e706348544021975e114c01040418486496430489930d0e1ab498a820f0fee180c6ff86d70eaa203a010c02117250096229819d004a357c01280770c7a10c43e792a30302161c02081a9172601cc03f8c051a2e08046708c811106221c8f088df130a246480b844d1a52062c5148a251a8e1fac8d28419272608a4410862f06e602cc21185fb038622d445d883d11ee12943c284ec80e70094039404180ee4a8c0128009086202345c9809f01ae01041008c81110e23b4670929f05bd01065ee888f0081027e6bb8cdf05163002046c0770c7a06042c392a3004a0024218844b1726352c03f8c0504023204441888723c2246447682df0316351c3128125272610242fd941280ff16a46028d171a9901de0ce800f164201dc007844d086211545c980d7011a132403f8ce1020a351a03fd20f0b0e023406b86810d0e137473a807f19c634ac6a8818d2516081c32a88871112067c3da88d112460ecc2b191bc80ff035c3408ce11a5235340c6928b0a761fac28d865501be221c041807f0f6a23443b383b2811b035c4478ce0811734a41e78d4c80ef003c039c0091a95003e012819c801300247fa819d001218f462f86850d4e161c7fa8edb235a003c014807300ee1fc40b48d471a9a022c07c837f00d6019a045c1691a8e35341028d2880ef003c01480090d0a49c47fa8c0480e7003c8d6868500123b6c7fa92710c7a317c03680290d4e161c0b48d5f1a8e353402e891525363192007c0091fea003c5c9406b899618bc34b81c50fa2193c7b7400f8d0a002431e8c5f24e23fd476d91ad00421fc40b48b5317322e8c275862f01f23d8a004c00900e601aca08824d001d01ce576806b801201aca08824d033901ae00485b3241e01cc22a80090bc2181ca0882430b66483c8d680a10ef203a42ab831b04ba47dc2f285210e061f2c368808b00ee13242e2806a80ef20bc03b408b81d23bbc3bc88290f3a0d9c0bb82fc80ef2e2c5d38b57122e2dfa039c2df2822093412184310bbe01b60148c0480d75044121824d169606f434b91ad171a2e142f0861f03262e5c19787cf0fd6224c44c884d134a132c4108b8f0ef60d6a02fc35723a10176806881f209d016640f8bb080932bb4007c029164100262298685235a1a64007835b0b4a147c62f86ad241e2c4c30086050c0e474411781191b8a201c004400f80b200a459080590052)))) (q (q (ReplayFast.packedGroup 6 0x85c1019044816f2b4c5568adb016e2ae204dc113013504361ff800b13ca1fdc222815724f210a43358665027218e406c8e1309260f740f481f5021a0b3209cc7f7088a055c21486650cd60ffc625800b092607e4709813882af0ffc625800b088a414409b849303ea07bc09c80d90bd2313c4af897682731dac0ae8355051200ac60d813908fa411a0a9c3451b9105468d3931c829f1a642e48635241e15d40b0414b837a020c1aa80f70282219443491e124624ee463e8bb28133299c5748ae301322b9a0a4c355161901660d58f5100b208aa0a2c549094502e605c8066828729d453d8a79150e2a040d58636827f29a47448a88827b103c08d413b86aa2b6209cccc515b6118c71990fc826f0a6414b86d1003a0e4a09ac6790b324eba098c2011a3a33148b18d9881b711f4203409b97662e0c5428b5516ea1f544584045808a05e204bc09b012e0744016838907e1009e0af86da8037009c00d40d98c72036c06c401b8036004c011808c822709d45d44103888a0b0c49e8425042248b2079c62d1a1d036e91783d11be2179c00a89e124f1036631c922f13e617ac93c81a704fe4632068cd3d13c902a670f8cf681330a0c23b90fc811b3c9c6f9404f93ca055404c40438e5e34b201dc04f092500ae01d820900421a840468043001604a401f82b90402119c260811f24fe295c6cd86a102520ae42338197004200fc310867b023e033c423839f11ca2ef4442815900ce361c4ab802b0c5235b2015c5a30932073401540438016023401d820900421a84094803f057202a43dc84670142010a054c03b004200fc350876b040208240468129032e19ec0548d3f023e0662054c00b0d421dac01f86211b36405c8f089551fe602a2046c3f900fd00ae31f802a80ff115401d82090d4201fc100808d031e2434a1b87b51022002c065c77908cd01fe010803b08aa082457d818f286e00fc2898c0e80c3007406c40438402065c310867b117a176c49a91e11a82405c653403b8076002c098403b8076111c1b58043048e124a021c03b04120184065804307fe065c03f800b07ee05649658d9a80ff111c3fb943b00161884350882d08ce415c03383f702b24ac40de8879233a221439b807e8087002c02140cb80c2002c094409f88fa3a22030c209013e0fe40058021019619ec6cd8b41031e06f41f9806700c21edc47440cb8016308a04fc4550076082431085c5004219ec40d882d0fee308410083f300ce048c05f847b10122244442873707f201fe0108c210402056403f809f01e102c622a8384813f1a34948403b801600ea03fcb3f1afa044c298807c8077033c1048207007601fc67c843724fe366a03fc043040e171433d86910fd611d44168cf7023e065c58a809f1f6e220c44280ef0bfa26144a18957104214647b3877b0ac2161c2c08d868077081c1048455008601fc0c7803b24fa1ed440887791afe50f49b3809d87e6019a03fc3f902b100ee23a87eb040e18842e2867b0d22063c9aa81bd06ba2244449943d110a1cdc4899231022601f405881dd0076139c06d885923f203c437784aa8087008401fc7a3184500ae34680d0804300ac03f803f0d3e00a409680210102083c3fe80430b9218e497c933923be26f43d440438086020403f802905be357404e8ce1032e1ee44f185990142352a04ec02900fe3574021802b025a008404e4043807e020403f86a1230a010a040c02b00fe020204cc6d30db21e6c2054081805234a2015c029005601fc513402b8102049c09686a100fe04d401587f10582081c0148ce100ce10dc1b880991a96035c2cc8c811106222444288d711be21ac4ab8ff30be617c43158a2d194a2aec0cd846b027e104c18e83e4813300a403f8135025a00ac3f882c119c2019c1b884370cf617943da80990aba061458a8ecf110d026604086a100fe19ec01490390132032c351862b1a910266014807f01021a8481c812d026a1fc416084050bca0e4401587c10ef233840338371086e049c01f863923be1a2c33d895512ae237c4428b1501e6329455d846b08260ad4153878b0b7e4572040c6a100fe00ac01f81cb008608ec0408099020504d601581a9007d00ae015807f005204b43f882c1026a0b7c03388d319c104b6350807f21ed04366c78976805704d4015809d824e18ac22a807f007e1a8401488e705be28ac1428d4b01ae3fcc4ab8961123e1cdc436810d0c7e22cc09688110f6a1f1c04e8676825b00fc31f859901ae01fc0148a2b024e1a843b287770a7a02760d9849f013a0d8c6ea410d9a8e049420493df12b500ae09a86a108aa01fc01f802911ce00ac56282df050a38b411d81250e8604b4857402b8d42010c0e5823b25ae04340d2802b020504d603f819c82671154287412d9e0e351a086c10d046101fe005807e823f04d4094407f807e0fe403f8c35047a072c0e78237071e04b4246811f21ae04cc19a81af019d04ce3508067019e42343b5412d807e08f4876411f86720a52082ceeb007d040609b812881ff10dc000407f87ee00fe08280ff0d4200fc03f8259025a0404241811e825b0414350803f00fe1b22082c6a100fe43da080c07f009103fe080802919c201fe005808d007e03fc03f812d0d420284316815d00ce31fc91889591906119a03fc08d00fe03fc316803f0cf604cc082928b08a6) (ReplayFast.packedGroup 6 0x4d540de8dee801b171433f8567053d000e001836b0016111414390db004a0fcc00d800306d6002c2228011236e00141618f79203219ac3338dc712be0f9c1a38493028e05340aa8153021e0004039922f07a214440af800d0512085c83d82b320bd0046222802507e6000c0be801106d61fdc00582890ed602b40138c1b19e2365c06d8d94804f04a401f862d031a3cbc4db887710f248c48f0888512b24c746f3920501de0c84193832d062a03342c3816d008a418c822809320a50096001836b088a0a1c001801107fe006c3e487b502fe08240058289005602b493e8c1a8023000c12380108037111402d84450fee006c79382f700060dac0058025049a013c91288110cb2196c3459279289a0b8c16e80310f6638541f483e7232e436c1268247048200cc3a1864112ee11640b38026806706d410480971d4625dc14480ad0a0a00ac0c7816d18364ac4077815080630094912868b0006002c12690db0412093412382410ed60a24056802b1836027c0984025800600461b59252800f014c06940038fee111400383f3000602c4048922d084a0b5c3c34003800e0fcc1fc800307321fdc0188687244a1e541e683bb0796356c519800b04121a1c91287b522a202843fb8445080a15c4212842905c607fc3358011160a2d9c01c80348023124c1048481006631ac41d8615052e31b406e8e130b0a0424008863b0d4a3e0c21e8c6911d6138c8f8803b03e6009401b81ad1f6500960a1802515d900ee7b68eed1f4d00ce343900f0c7639d40c08587006600dc05c8039a4fa4b140c38bea806f29bc01ad27d258a2a2a019cbaf150602641888083169231f443e886b028206540d59043169d00c6184800700620eec1fc87f7088a0aa2018c7f7000e499400387f7088a00c41078429076e0ee4215915f07f20e6400584050902082440882e3006600040ae8289015a10f40c788eb1f72419481d91f101aa02aa019c311006e04ec6614031888a00ec003c44500e2001c248809100661a1c98a803122a100ce0038365001601c4248896f01a202440508253088a1fdc00d8f2707ee00cc2e4868b07ba454416682d705d23854212842b07d20f9c332866f12be1dac0ae80ad010600d47188376806b00d43cf87211bca272a01ac7291e8e1344053403381221ed44b7800b04120574144802b167625ec60d40318eee0b5c3e5838b0849001e22287f700e2006c1fb800722be46dc1618f791b8e0fac1f38347006200d4184814f0cc21e243bb8032806b01c400382c31ef20f9c1a383eb088a371c8db915f0fee006c1fb8035029e02dc3304035a2be1114128849280631de4333830e800f11143fb80711e4e0fdc005809b0142001c01886990d0e28cc8a880d10eee385401985c90c6a483c1ee82cd01da18740dc83e9085207fc61b8b0516ce323c5508035031a30fa01ad45b10ee21e48f08885250e2f049dc8c7a80671ed422282090f960e2c21481ff00662c1401a927d1512061c5e04035968a06f45b48ae51b3e2d8a019cb0116b649f45db40318612001e03884450142026c3da87f700363c9c1fb800b00721a643438a3322a203443b287771c2a001c2e48635241e0f740378587059a03b430e80330372075c1f481d1023610a4a3181ff12ee403c55391d91cea015c0c28031006a03ac56e80fb01063d0c7a482a11e8900d655380350c66516c43c884b110a26543f285f90f9e2b7c041928718264d446ba403595f629bc0a4803515e61b2c7a482a3201100d65848403161500c60188aef16aa2dd40a58a8480632bb40188083150500c631981e110ee212c8f0899500b21f943e78b56800f11140388f2700721a1c8a8800b1466034470a87770eca1a6424980a101361ed41fb87f7041206c43e586d10b9a0e2c0f283510ae2109421482dd05c607fc01883ed056e0a6c4fe837d002201e431d86a518d216147c18007006a02a483090ef055a3e9a01ac19712fe41f47fd905f20f200d483d400796f625fc00381f3230640b4196918680631a1c1f8900f12ee18240dc8e7500f600c40c0858701824b1c0758b11032e03644e440eb965e29c4599857915f903660cb8afb24fe0e6c7da8ff9207604ac0e340c196f603045778b5516ea2a14313847081832bb431292c91b3e07843228b4d173e29fc85b8876807301c422284930142026c79383f70fee0944a29869f251a0754215842905961eb41f583e7016e17243458117007203044af8728816f1eb47c687cb27aa1ddc4bb80eb0605026e03883f70fee002c22284930cc24894408842b0d0e1a2c16e82510412436c0d880010ed605741aa8289025a2cec0c7906520760ea467840718fee111403891b702061982038c7f7088a01c424880910ad60b5c3c387ad12f201c404884450fee15ac16b8787245a205434384911556024405082530fee002c22288150f0e1974345944d026e1eb41e082d50f961b1c6e1809b005602dc3b58c1b01ee0bac7d74091888a0244912407180e20362076c4d109aa16ea06cc00b07fe312c86d4071827201c203ac81121820c0a038c445021a103c09e80a11b5e03b46368e3100ea01c4090869b15560ffc62580010016124c06c81ef02260d4436387cb072649e491241138ed60574144802b022503662e4863901b2187413e8976821b043409ccc3507fd044e09d870b01ae)) (q (ReplayFast.packedGroup 6 0x27ca005d46328820c0a001c00d000600241b58286800700446ca800d08a60dac483801100160ed400f8c1b08a6000c69d802f07e6081c6808d19015a3e7c3198209280e1f2400d401f80160ed422983f9000200d400880031a75004600590db076a00ac006800b020a000c008801f004a0fcc067803f0cf633dc6cd85b1167d00961ff80cf00ce4ff401f9367112648c459f862d19a607840c28089075635b200fc00d076a002c008802b020a114c001801f07e600944168cf918462af45a0401f87fe009403387c9105a308c5a0846d01e6006e0c283dd10221de40624011820a000c1fc83f70022033c0338c2119ee23646cd4011819e019c01f882d271e33e2006c027013a007c625801b001200340088033007200c431a9315252a124401b8bc3191e11d43198f2f187d00de1038c93154a2f1c6218633037a063421b81df071a21dc01b931a8063082400d867f003e00e40198011040e002400680310076010c62085b11789010e10393e3176e10dc93f403b808606f45e34039989605c2019c01f189600345824011803e009c00d800d00062a5c0088c3d0062063462d8bbb0c664b2c10092b1041221dc43c920f23c222146fa928718aa169462940278036007c004800d189600cc01c800b007618d49078f3708a24c5494a8185079212440a28b05038201142378bc3040e0cbc68788910c662214551802718f101166498bc70c6611b4687403b8016006c0198207003e312c004800d041200ec0e0804308de00c474481c1027e4b1415d87b501ce2f02021caa5258e0aec3da80e718f500ee6258b048073007c62583d507fd00ce001800d18b100c6122825301c5007e0068308803700345b34011988a0fdc581400d80360fcc033801f002200c400d800d006600e40418687000600ec6108d3f048a11bc021403b88f602fc7448893041248c426b401f80360fcc033801b001a00440198031007218cc04186870006110c0e08e73074e21dc43c88d7110a007c103846f217a0a04013803b048a010e9a582f11ec100ee1fc845317a60d946078779235a04cc40890c1201d009e94382bb004d007e5fd801f194d00e61fc8b3f07e6019c34383f9007211bc01d8afb048a4a54985934b0a0a010a01dc46f07f2071401d874300870bc459380870e5e3e8201dd1ad1cea2cb42fa8b3080730fe40018b1c80632b74001801b07e60034008803300ce0fe41f98a6f0c661f3c0058687038200c45478245252a4c2c98a934b0b0e141410482f115961cbc04488f50bfe2b3c2d28ad48067002c6cd801b07e6019c001801b001a00440058033007235040418687038200ec122929526164c549a5850504120bc496387e31ec900ee0418c6110ee47849b38c228073006c00583f9168100ce0058ade80631e946878f9f004f061479b82088023003400d83f900060bb45418aed170e2ebc041868707e600440338b5308de091494a930b2696141417880e51f41007e1b280e2801b0ed400d83f308a6000c005801f004e00c4103815d010600cc0068d1b007208243e483dd10221de40628d7b030a423a01cc1c1258a0aec3da80e71af5003604187eb040e1a543e786330022346460d8a49149a11bc0e083a718c21dac43b887906ca235c4c290bd10420a043bd834d069203bc0618115023236142e1800d1ad60d64104403387e60fe42298003010201fc3e4882d27e204d406588108063033c69d402787f202b200fc00300360ed400583f307f235040568adf0106365c040862d184606f40f0921f00cd006e00584530006006c2488365004e312c343925926164c549a58505041206c40538031003e2ebc69f803301523d92019c437032e3d52018c0a7006200cc01d80390152325c305847320e900e60cb80388077084c67c8039886e23547aa82b120e100ce6a087cf0086041c66c4031814e03945768b7b1506020c0c88f58804f114c0018031004e0ed2018c00308a6002c01983b4805f00d40004025905a350200dc00b08a6000c00d80250062312c071803919ee312c07186870d32366c610843708ea2cfc1cf8f2f0412187c01740398e82336c5608b1f17fa06340db887710f247844428df5263a4a1c69a80ef00be34c2018c0250036114c00180279a7e03fc67b402580720094071801b08a6000c013803100762acc588801117c100ee10380e30d0e1a6421b849324fe082431a920f0b0e00ec0178475103e2bec041818d033e076c29d86450d0221dc01b8c0f124e317c2b68c14805f0ffc8a1802f07de02bc0378cfc807729bc547863307ad00c60058cf908a6002c00d8039004a000c013820701c61a1c21b927f041218d498a80311682020c0c681db0a7621dc8f08037263a308a01bc0cd01de04ac0978c7720b900c65398a910c660634854838d0d020334568877900ea518c181402799b2038c5fd8b1d157e08040418633037a4b2c0c6921d03c2082469988790c6a317c442808a804b006c0058453000600c401c801b0016114c001803b006e20b40008027004a10dc0088b0e806f040401b403b9a8220b469d40398036002c2298003189600ca01bc001086e33d2018c0210062000201ac43727ed00ce000811f00634fdc21b8d3a804f000421b8bde804b000421b8ab080372ebc00d83b501c6002c0018aed15062e1c5d8801116a5006e62583b48023) (q (ReplayFast.packedGroup 6 0xbc2e280390eca205433487e70fea1fdc0c1818b1a9a16a46a3907f0812005c49a802723c202fc9c980670372116201cc0d70b0e15e44d98ead1a99002e1118b9304021ed401b812704961a1c0068009006a007c40a8765001615e4737401f83521fdc00f800500d9002e1118b9304021ed401b86870a5649dc093824b0c7a035c2c3876503de179c707849f001614f403393e5123900de0938049049e061c01c4019824e088c1258b930012006440887f70eca34a42bc8d4d0b52351c01b8049049e265c01cd315005d00de093819d001220443b2824b0b0e351c5c980d70a56485401781250a7a2484279845c806702d401880091726301401992a3009200dc06680d71a9646b4a1d87791a8e1bcc2308d4d093e015201bc00917261a1c95180490072063c33f821b006e221a01cc5d103fe081c69487f7102620543da86fd01e224fc42580a503c6377201bcb93031e48c40db845c806700bc34192710092483c2e48b93016a00240ce80331a9616bc2d28d471a9a021401b86450a3230a46948039110e2464918803c80734a2c00b877904e100de3419271241e161c02485af1a8e16946a68037010a002401d803d122a249c80380ef007100f62658633241e161c277849f1d9500e60ea8009007100ee0ea8877124e401c0778039896a08e201bc4cb010a18cc5148a2500ce503c2e181c1008e21dc43e864b0b8e235c49391db0ad24a6c95f881f0efe1df439690bd12920102019c0350d0649c4024819d0c6600241ee920f0b0e18d42e48b93001a1a6401b8d4700660eac3e48795030a2fcc00f849f00764ccc0338879143500ce34080d724e2002434c8039007601dc08587f7041e21e4339891f006500ee0ea8ea28073002400840378a5600d400483dd0d0649c490786350b92003409384dd0b7609b43e483fd03aa11640084035801228c43e28bf28067146433692d0805b000c00a802d02d202d40188033180a1acc01740338b8a1a540188b93180a090c2a29109282235346a381251a96132c0ce92a300d2012407a807d131a24d414f8066806320bc0ce402d816a05a4016802f033a1a1c4178edb17262c849f192cb037a34a400b890323c900b6006822300121a0c9078edb009616b402481bd0c6a16cc0ce882f0f9e18cc5c98d4b1a8e353428a8cb1005a1f2421d8810805b483c2d98d4b0d0200241ee931502aa005c2d88d290fee0b0c016873c805f0b4c5d2401580060cda008c015002100b600a80948057005401e4027802a3a62012c0151cb5008e00a878a803f005496f401d802a49aa00dc0150edd00660048f88800f001c0018a26802f000c670802916f5005600189c5005228aa009c68b1ca1003651380078052270a002c3f70b9218e40e68005003e3a8a002c0070c7217240e684590fbe1b4400581a90d16004c1fb801506de003400b800502f60e547b9801d004601846b28779023a0f9c12a91d31b8a0db4390834f056a20543f3845d00322e4c5d8882f175d00660148d29040e062c20d88e3123205a40ce8d4d2536351a002c00d07ee004c003800b039a18e42e4816f0fee1f7c369808d09b21874002836c802f00343ef86d30016073431c85c90d3e187426c80170fee05bc0464017801607342e486390fbe1a7c30e84d90026028c00a83f70352116436a86d30da205ec1ca81fd0d861eec87b400d80120fdc31c85c900190056009800707ee07343ef83f105260db2009c3f70d1618e42e48edb001b43dc3ef8b190e4220a2003c1cd0b9218e43ef800d0c3a1c841fb800700120c32006c3f7000e00244e94007800e1a2c026800b0b9218e40e68ea30fbe187426c8721083a363c003800308b21b5436986cf0d16003418182fb017a00b40b781a109be3dcc3dd80e9014634344bb834d02c208fc192400d83521a2c006400783521a2c00687790016073431c868b0b92001c171801313e600542614013800e1de43ef86d50da6002c0e686390d161724401801301763a8c30e8f7309b2068407091888027000c00f40078ef2000c005868b05f2001c401801f0025001e3bc81cd0c721a2c2e485e913e6001c00ac5d31d45004e31c85c9039a116406487df0daa1b4c751861d0ce63dcc26c80c72505002e0e686390d16172400b801907ee009400980150036009c3ef861d0e4200ac005803d005d00ae31c801b002a005c00c81a707ee00ac1b687bb005f0604192402b839a005434583f71b6e09241d04027802e069c05985e90f82006434580130021006e00981a70bd21f04059868b0032005c00885c90c7207343458db71e9e0e0422c85b7049216ea00ac5c9035218e40e6801700321a2ca209463034e02cc1fb85e90f82009400980271e9e0e747bf8db7070200544bb801b02d6004422c85ba804f018c20e86dd232e023a00dc28d1f8e1e9c7b640158026069c059868b1e9e17240e686390bd21f041c08019002e161c008818108b2057a009c1a70bd2201400480b30d163d3c2e481cd0c7200941ce83f728823dfc6db83810026095416087110762110419281110042035c6ac8d45010e1cbc7a04013802a069c2f481a9089a47d44028009004a1f040e683f701660e0400c8017002618e42e48051042a0eb400d86dd0eb64d1487b402587ee007e34e869921ed006e36784590a51004696f87b0801b18e491794631be2) (ReplayFast.packedGroup 4 0x1000a001c00d80df0dfa0032000c00b0032000c6ae8003000a1fc40008b9300260054513862b0cf600846a58009180a005c10087950f861f1c16f80111576003c01192f8801f000c6ec8d4d0d46003c07e901d12a900463e387c3000a1fc401288230fb600740158011058e007a009c0050006289c0138777001b1dc4006400980061fc41cc80071726352c21b80211a5230141bf8201002647844aa82571aa600b43458009033a00a4008862b00561e446248d4c8027000c0338fbd03ce0b0c017806480130024009401180120042017c0090ad500b600483dc8053002440a400b8012002a000c0090001009e4088009800a115493a844d0006002400c8b93004e0052006c7f10019009e014802100d9007e32e8fac8037002410e401989020054419819c801f18841e386e8801b0074464400b850a0016001800f016a35744168003002a00b401980b50062088c09380090496161c0058d4b0b4a353402e893501ce049c111824b0b4a353407c91ad1a8e161c343800d00120064017931507ba00d4127819d003e01ac40a8067000a006a00cc7b51726132c2e2867f12f6188c0918b210bb6019c0cb83f5002d002e09380330446092c2c38687016a00c45c98201001a002406b868100321ed401b863d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35475 : (runProg 6 (evenMask 217) (s35475,get4 s35475 0) p35475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3151 109),Z7070,(R u1 Z3 1)⟩,⟨(R u45 Z622 45),Z4492,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),Z5269,(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2226 107),Z6114,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z152,Z3439,(R Z7298 u16 16),Z152⟩,⟨Z936,(R Z4761 u78 78),Z936,Z936⟩,⟨Z1625,(R (R Z5400 u84 84) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z6322,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z323,Z3619,Z7507,Z323⟩,⟨(R u86 Z1146 86),(R Z4939 u84 84),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1877,Z5658,Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z6572 u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R Z7798 u95 95),(R u65 Z449 65)⟩,⟨Z1281,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1281,Z1281⟩,⟨Z2046,(R Z5836 u124 124),Z2046,Z2046⟩,⟨Z2807,Z6812,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3237,Z7139,(R u65 Z27 65)⟩,⟨(R Z697 u16 16),Z4554,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1509,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1509,Z1509⟩,⟨(R u43 Z2243 43),Z6162,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z189,Z3493,(R (R Z7362 u16 16) u95 95),Z189⟩,⟨Z990,(R (R (R Z4795 u56 56) u84 84) u120 120),Z990,Z990⟩,⟨Z1742,(R Z5529 u124 124),Z1742,Z1742⟩,⟨Z2435,(R Z6370 u95 95),Z2435,Z2435⟩⟩,⟨⟨Z350,Z3674,Z7557,Z350⟩,⟨Z1162,(R (R Z5017 u56 56) u120 120),Z1162,Z1162⟩,⟨(R u109 Z1924 109),(R (R Z5704 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z6620 u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3884,Z489,Z489⟩,⟨Z1315,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨(R Z2075 u56 56),Z5958,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z2838 u120 120),(R Z6858 u95 95),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,Z7195,(R u1 Z45 1)⟩,⟨Z811,(R (R Z4678 u56 56) u120 120),Z811,Z811⟩,⟨(R (R Z1544 u22 22) u62 62),(R (R Z5349 u84 84) u124 124),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R Z2294 u124 124),Z6214,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3546,Z7406,(R u65 Z231 65)⟩,⟨Z1068,(R Z4856 u124 124),Z1068,Z1068⟩,⟨Z1779,(R (R Z5573 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2502 49),Z6414,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3716,Z7638,(R Z378 u16 16)⟩,⟨Z1187,(R (R Z5053 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1969,(R (R Z5749 u56 56) u120 120),Z1969,Z1969⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6726,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4172 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1343,(R Z5200 u84 84),Z1343,Z1343⟩,⟨(R Z2101 u120 120),(R Z6000 u95 95),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u126 Z2978 126),(R Z6918 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,Z7233,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4719 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R Z5375 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z6272 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u86 Z276 86),Z3591,Z7455,(R u86 Z276 86)⟩,⟨(R u86 Z1130 86),(R Z4902 u124 124),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1840,(R (R Z5613 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z6452,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z394,Z3764,(R Z7708 u95 95),Z394⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5079 u78 78) u84 84),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1999,(R (R Z5792 u56 56) u120 120),Z1999,Z1999⟩,⟨(R u113 Z2726 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4300 u56 56) u84 84) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),(R (R Z5243 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,⟨(R Z3047 u124 124),Z6977,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3201 126),Z7083,(R u1 Z9 1)⟩,⟨(R u45 Z634 45),(R (R Z4499 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,Z5276,Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z6124,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z161,Z3455,(R Z7309 u16 16),Z161⟩,⟨Z957,(R Z4768 u84 84),Z957,Z957⟩,⟨(R u64 Z1640 64),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 Z2360 109),Z6332,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z332,Z3635,Z7518,Z332⟩,⟨Z1150,Z4971,Z1150,Z1150⟩,⟨Z1882,Z5663,Z1882,Z1882⟩,⟨Z2575,Z6582,Z2575,Z2575⟩⟩,⟨⟨Z465,Z3848,Z465,Z465⟩,⟨Z1292,(R (R Z5145 u78 78) u124 124),Z1292,Z1292⟩,⟨Z2050,(R (R Z5849 u56 56) u120 120),Z2050,Z2050⟩,⟨(R Z2812 u56 56),Z6823,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3262 u95 95) u128 128),(R Z7148 u95 95),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R (R Z4575 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1515 u95 95),(R Z5328 u84 84),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u43 Z2247 43),Z6176,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3500,(R Z7368 u16 16),(R Z193 u84 84)⟩,⟨Z996,Z4817,Z996,Z996⟩,⟨Z1749,(R Z5539 u124 124),Z1749,Z1749⟩,⟨Z2483,Z6380,Z2483,Z2483⟩⟩,⟨⟨Z354,Z3682,(R Z7580 u95 95),Z354⟩,⟨Z1166,(R Z5026 u124 124),Z1166,Z1166⟩,⟨Z1939,(R (R Z5713 u56 56) u120 120),Z1939,Z1939⟩,⟨Z2626,Z6648,Z2626,Z2626⟩⟩,⟨⟨Z501,(R (R Z4033 u56 56) u120 120),Z501,Z501⟩,⟨Z1325,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2080,(R Z5965 u16 16),Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z6870,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7206,(R u65 Z65 65)⟩,⟨Z821,(R (R Z4694 u56 56) u120 120),Z821,Z821⟩,⟨(R u86 Z1550 86),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u45 Z2301 45),Z6222,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,Z7423,(R u65 Z239 65)⟩,⟨(R u86 Z1076 86),Z4868,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1784,(R (R Z5583 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z3733,Z7655,Z382⟩,⟨(R Z1196 u95 95),(R Z5061 u78 78),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1981,(R Z5758 u124 124),Z1981,Z1981⟩,⟨(R u49 Z2688 49),Z6736,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4216,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1347 92),Z5222,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2991 126),Z6935,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R Z7240 u95 95),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4735 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z5381 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z6281 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u86 Z289 86),Z3599,(R Z7461 u95 95),(R u86 Z289 86)⟩,⟨(R u86 Z1134 86),(R Z4909 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1853,(R (R Z5628 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6466,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z398,Z3799,(R Z7771 u95 95),Z398⟩,⟨Z1235,(R (R (R Z5085 u78 78) u84 84) u124 124),Z1235,Z1235⟩,⟨Z2017,(R (R Z5803 u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2757 u22 22) u56 56),Z6781,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4408 u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1389 92),Z5248,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,Z6066,Z2204,Z2204⟩,⟨(R u45 Z3119 45),Z7003,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u126 Z3206 126) u128 128),Z7098,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),Z4520,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5289 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R Z6138 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z166,Z3462,(R Z7315 u16 16),Z166⟩,⟨Z962,Z4783,Z962,Z962⟩,⟨(R u92 Z1668 92),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6340,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z340,Z3644,Z7534,Z340⟩,⟨Z1154,(R (R Z4987 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1886,Z5682,Z1886,Z1886⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1302,(R Z5152 u78 78),Z1302,Z1302⟩,⟨Z2056,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2056,Z2056⟩,⟨Z2830,Z6834,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3274 64),(R Z7174 u16 16),(R u1 Z36 1)⟩,⟨Z772,Z4604,Z772,Z772⟩,⟨Z1519,(R Z5333 u84 84),Z1519,Z1519⟩,⟨(R u43 Z2251 43),Z6184,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R Z7383 u16 16),(R u1 Z201 1)⟩,⟨Z1005,Z4833,Z1005,Z1005⟩,⟨Z1768,(R (R Z5547 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6388,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3691,(R Z7597 u95 95),Z360⟩,⟨Z1172,(R (R Z5038 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1956,(R Z5729 u124 124),Z1956,Z1956⟩,⟨(R Z2650 u56 56),Z6682,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4048,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1330 u28 28),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2088,Z5974,Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z6892,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,Z7211,(R u65 Z69 65)⟩,⟨(R Z825 u78 78),(R Z4700 u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u126 Z1558 126),(R Z5364 u84 84),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u45 Z2309 45),(R Z6240 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z251,Z3566,Z7429,Z251⟩,⟨(R u86 Z1122 86),Z4882,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u107 Z1818 107),(R (R Z5594 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3741,(R Z7661 u95 95),Z386⟩,⟨Z1201,(R Z5067 u78 78),Z1201,Z1201⟩,⟨Z1988,Z5773,Z1988,Z1988⟩,⟨(R u113 Z2708 113),Z6745,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4260 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨(R u43 Z3009 43),Z6950,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,Z7260,(R u65 Z125 65)⟩,⟨(R Z905 u22 22),(R Z4748 u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1586,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6298,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z303,Z3604,Z7490,Z303⟩,⟨(R u86 Z1138 86),(R Z4921 u84 84),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1862,(R (R Z5643 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6484,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,Z7776,(R u1 Z408 1)⟩,⟨Z1255,(R Z5108 u78 78),Z1255,Z1255⟩,⟨Z2022,(R Z5815 u124 124),Z2022,Z2022⟩,⟨(R u126 (R u86 Z2769 86) 126),Z6794,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R u92 Z605 92),Z4424,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1412 u95 95),(R Z5255 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2213 43),Z6076,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7007,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u126 Z3210 126) u128 128),Z7112,(R u65 Z23 65)⟩,⟨(R Z692 u16 16),(R (R Z4538 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1490,(R (R Z5299 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2239 107),Z6152,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,Z3467,(R Z7334 u16 16),Z178⟩,⟨(R Z984 u84 84),(R Z4789 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5521,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6356,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z346,Z3654,(R Z7541 u95 95),Z346⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨Z1890,(R (R Z5698 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2602 113),(R Z6608 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,⟨Z1307,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1307,Z1307⟩,⟨Z2064,(R Z5867 u124 124),Z2064,Z2064⟩,⟨(R Z2834 u120 120),Z6851,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,Z7188,(R u1 Z41 1)⟩,⟨(R Z776 u95 95),(R (R Z4636 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1531,(R (R Z5337 u84 84) u124 124),Z1531,Z1531⟩,⟨(R u107 Z2272 107),(R Z6202 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,Z7402,(R u65 Z221 65)⟩,⟨(R Z1063 u22 22),Z4844,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1772,(R (R Z5562 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6396,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z369,Z3710,Z7603,Z369⟩,⟨Z1180,(R Z5044 u124 124),Z1180,Z1180⟩,⟨Z1964,Z5742,Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),Z6717,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4106 u56 56) u120 120),Z512,Z512⟩,⟨(R u92 Z1336 92),(R Z5196 u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2097,Z5984,Z2097,Z2097⟩,⟨Z2962,Z6905,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7219 u95 95),Z88⟩,⟨(R Z829 u78 78),(R (R (R Z4711 u56 56) u120 120) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1574,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1574,Z1574⟩,⟨(R u109 Z2313 109),(R Z6248 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3574,Z7439,(R Z268 u22 22)⟩,⟨(R u86 Z1126 86),(R (R Z4894 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u107 Z1830 107),(R (R Z5604 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z390,Z3760,Z7698,Z390⟩,⟨Z1218,(R (R Z5074 u78 78) u84 84),Z1218,Z1218⟩,⟨Z1993,(R Z5780 u124 124),Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z6759,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,(R Z4270 u84 84),Z565,Z565⟩,⟨Z1374,Z5235,Z1374,Z1374⟩,⟨Z2177,Z6032,Z2177,Z2177⟩,⟨(R u107 Z3041 107),Z6962,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,Z7272,(R u65 Z130 65)⟩,⟨(R u86 Z926 86),(R Z4754 u78 78),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1590,(R (R Z5394 u84 84) u124 124),Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z6314,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3614,Z7496,Z309⟩,⟨(R u86 Z1142 86),Z4930,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1869,(R (R Z5649 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z6504 u95 95),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3820,Z7783,(R u65 Z437 65)⟩,⟨Z1276,(R Z5119 u78 78),Z1276,Z1276⟩,⟨Z2038,(R (R Z5828 u56 56) u120 120),Z2038,Z2038⟩,⟨(R u126 (R u86 Z2780 86) 126),Z6801,(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4454 u56 56) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1451 92),Z5262,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2222 43),Z6102,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),Z7038,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3189 126),Z7071,(R u1 Z4 1)⟩,⟨(R u45 Z625 45),Z4496,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),Z5271,(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2227 107),Z6116,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z158,Z3451,(R Z7301 u16 16),Z158⟩,⟨Z941,(R (R (R Z4764 u56 56) u78 78) u120 120),Z941,Z941⟩,⟨Z1627,(R Z5402 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2356 109),Z6326,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z328,Z3620,Z7513,Z328⟩,⟨(R u86 Z1147 86),(R Z4941 u84 84),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1879,(R (R Z5659 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3842,(R Z7803 u95 95),Z455⟩,⟨Z1284,(R (R Z5135 u78 78) u124 124),Z1284,Z1284⟩,⟨Z2047,(R (R Z5839 u56 56) u120 120),Z2047,Z2047⟩,⟨(R Z2809 u56 56),Z6815,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3258 u128 128),Z7140,(R u65 Z28 65)⟩,⟨Z724,Z4572,Z724,Z724⟩,⟨Z1510,(R (R Z5309 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u43 Z2244 43),(R Z6170 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3495,(R Z7364 u16 16),(R Z190 u84 84)⟩,⟨Z992,(R (R Z4796 u84 84) u124 124),Z992,Z992⟩,⟨Z1743,Z5531,Z1743,Z1743⟩,⟨(R Z2457 u16 16),(R Z6372 u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z351,Z3675,Z7569,Z351⟩,⟨Z1163,Z5020,Z1163,Z1163⟩,⟨(R u109 Z1925 109),Z5708,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),(R Z6622 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,⟨Z1316,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2076,Z5960,Z2076,Z2076⟩,⟨Z2839,(R Z6860 u95 95),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z7196,(R u65 Z62 65)⟩,⟨Z812,(R (R Z4680 u56 56) u120 120),Z812,Z812⟩,⟨(R (R Z1545 u22 22) u62 62),(R Z5351 u84 84),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u45 Z2298 45),Z6216,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,Z7412,(R u65 Z232 65)⟩,⟨(R u86 Z1070 86),Z4858,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1780,(R (R Z5577 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3719,(R Z7652 u95 95),(R Z379 u16 16)⟩,⟨Z1190,(R Z5055 u124 124),Z1190,Z1190⟩,⟨Z1970,(R Z5751 u124 124),Z1970,Z1970⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6733,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1344 92),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2102,Z6005,Z2102,Z2102⟩,⟨(R u126 Z2979 126),(R Z6923 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3384,Z7235,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,(R Z5377 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z6273 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z277,Z3593,Z7456,Z277⟩,⟨(R u86 Z1131 86),(R Z4904 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1841,Z5616,Z1841,Z1841⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z395,Z3765,Z7718,Z395⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5080 u78 78) u84 84),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2003,(R Z5793 u124 124),Z2003,Z2003⟩,⟨Z2731,(R Z6773 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4372,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),(R Z5244 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,Z6052,Z2201,Z2201⟩,⟨(R u64 Z3063 64),Z6979,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3202 126),Z7086,(R u1 Z12 1)⟩,⟨(R u109 Z657 109),(R (R Z4500 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,(R (R Z5281 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2232 107),Z6126,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z162,Z3456,(R Z7311 u16 16),Z162⟩,⟨Z958,Z4772,Z958,Z958⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5409 u84 84) u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6334,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z334,Z3637,(R Z7531 u95 95),Z334⟩,⟨Z1151,Z4972,Z1151,Z1151⟩,⟨Z1883,(R (R Z5668 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2576 49),Z6584,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,⟨Z1293,(R Z5147 u78 78),Z1293,Z1293⟩,⟨Z2051,(R Z5851 u124 124),Z2051,Z2051⟩,⟨Z2827,Z6824,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3263 u95 95),(R Z7149 u95 95),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R (R Z4576 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1516 u95 95),(R Z5329 u84 84),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u43 Z2248 43),Z6178,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z194,Z3501,(R (R Z7371 u16 16) u95 95),Z194⟩,⟨Z999,Z4819,Z999,Z999⟩,⟨Z1754,Z5541,Z1754,Z1754⟩,⟨(R Z2484 u128 128),Z6382,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z356,Z3683,Z7583,Z356⟩,⟨Z1167,Z5030,Z1167,Z1167⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z505,(R (R Z4034 u56 56) u120 120),Z505,Z505⟩,⟨Z1326,(R (R Z5184 u78 78) u124 124),Z1326,Z1326⟩,⟨Z2082,(R Z5966 u16 16),Z2082,Z2082⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7207 u95 95),(R u65 Z66 65)⟩,⟨Z822,(R (R Z4695 u56 56) u120 120),Z822,Z822⟩,⟨(R u126 Z1552 126),(R (R Z5360 u84 84) u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u45 Z2306 45),Z6226,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z244,Z3557,Z7425,Z244⟩,⟨(R u86 Z1077 86),(R (R Z4872 u56 56) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u43 Z1789 43),(R Z5585 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z3735,Z7656,Z383⟩,⟨(R Z1198 u95 95),(R Z5063 u78 78),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1982,(R (R Z5764 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u49 Z2693 49),Z6739,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4232,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1348 92),Z5223,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6009,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u124 124),Z6937,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R Z7257 u95 95),(R u65 Z116 65)⟩,⟨Z883,Z4737,Z883,Z883⟩,⟨Z1583,(R Z5382 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R Z6284 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u86 Z292 86),Z3601,(R Z7462 u95 95),(R u86 Z292 86)⟩,⟨(R u86 Z1135 86),(R Z4912 u78 78),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1856,(R Z5629 u124 124),Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6468,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z399,Z3800,(R Z7772 u95 95),Z399⟩,⟨(R u86 Z1241 86),(R (R Z5087 u78 78) u84 84),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2018,(R (R Z5807 u56 56) u120 120),Z2018,Z2018⟩,⟨(R (R Z2759 u22 22) u62 62),Z6784,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4410 u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1390 92),Z5250,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,Z6068,Z2205,Z2205⟩,⟨(R u45 Z3121 45),Z7004,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u126 Z3207 126) u128 128),(R Z7099 u95 95),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),Z4532,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1487,Z5291,Z1487,Z1487⟩,⟨(R u107 Z2236 107),(R Z6140 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z167,Z3463,(R Z7321 u16 16),Z167⟩,⟨Z980,(R Z4785 u84 84),Z980,Z980⟩,⟨(R (R Z1675 u95 95) u128 128),(R (R Z5416 u84 84) u124 124),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6342,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z341,Z3649,Z7535,Z341⟩,⟨Z1155,Z4990,Z1155,Z1155⟩,⟨Z1887,(R (R Z5683 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z476,Z3863,Z476,Z476⟩,⟨Z1304,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1304,Z1304⟩,⟨Z2058,(R (R Z5859 u56 56) u120 120),Z2058,Z2058⟩,⟨Z2831,(R Z6848 u95 95),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3283 64),(R Z7179 u16 16),(R u1 Z38 1)⟩,⟨(R Z773 u95 95),(R (R Z4608 u56 56) u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1520,(R Z5334 u84 84),Z1520,Z1520⟩,⟨(R u43 Z2252 43),Z6188,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7398,(R u1 Z206 1)⟩,⟨Z1008,(R (R Z4834 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1769,(R Z5548 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6390,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z363,Z3694,Z7600,Z363⟩,⟨Z1175,(R Z5039 u124 124),Z1175,Z1175⟩,⟨Z1959,(R (R Z5734 u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2651 u56 56),Z6684,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z509,(R Z4060 u84 84),Z509,Z509⟩,⟨(R Z1333 u28 28),(R (R Z5191 u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2090,Z5976,Z2090,Z2090⟩,⟨Z2942,Z6895,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z7215,(R u65 Z70 65)⟩,⟨(R Z826 u78 78),Z4708,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z5365 u84 84),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u45 Z2310 45),(R Z6241 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z256,Z3569,Z7431,Z256⟩,⟨(R u86 Z1123 86),Z4884,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u107 Z1819 107),Z5598,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z387,Z3756,(R Z7662 u95 95),Z387⟩,⟨Z1206,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1206,Z1206⟩,⟨Z1990,(R (R Z5775 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R Z6748 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4264 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1358,(R (R Z5231 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2174,Z6018,Z2174,Z2174⟩,⟨(R u43 Z3016 43),(R Z6951 u95 95),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z7261,(R u65 Z126 65)⟩,⟨(R Z906 u22 22),Z4750,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1587,(R Z5391 u84 84),Z1587,Z1587⟩,⟨(R u109 Z2328 109),Z6300,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z304,Z3606,Z7492,Z304⟩,⟨(R u86 Z1139 86),Z4923,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1863,(R Z5644 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6488,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3816,Z7777,(R u1 Z411 1)⟩,⟨Z1260,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1260,Z1260⟩,⟨Z2028,(R (R Z5819 u56 56) u120 120),Z2028,Z2028⟩,⟨(R u86 Z2770 86),Z6795,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u92 Z607 92),Z4426,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1440 92),Z5257,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2214 43),Z6084,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7011 u95 95),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R Z7120 u95 95),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z4540 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1492,(R (R Z5303 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u107 Z2240 107),Z6156,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z180,Z3488,(R Z7344 u16 16),Z180⟩,⟨(R Z985 u84 84),(R Z4790 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5522,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6358,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z347,Z3656,(R Z7543 u95 95),Z347⟩,⟨Z1159,Z5004,Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R Z5699 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),(R Z6610 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨Z1312,(R (R Z5162 u78 78) u124 124),Z1312,Z1312⟩,⟨Z2067,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2067,Z2067⟩,⟨(R Z2835 u120 120),Z6852,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,Z7190,(R u1 Z42 1)⟩,⟨Z808,Z4648,Z808,Z808⟩,⟨(R Z1540 u22 22),(R Z5339 u84 84),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u107 Z2273 107),(R Z6204 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3525,(R Z7403 u95 95),(R u65 Z225 65)⟩,⟨(R Z1064 u22 22),(R (R Z4845 u56 56) u120 120),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1775,(R Z5563 u124 124),Z1775,Z1775⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z372,Z3712,(R Z7605 u95 95),Z372⟩,⟨Z1181,(R (R Z5047 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1965,(R (R Z5743 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6719,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4108 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1337 92),(R Z5197 u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2098 u120 120),Z5994,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2966,Z6908,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,Z7227,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R (R Z5370 u84 84) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z6260 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3575,Z7440,(R Z270 u22 22)⟩,⟨(R u86 Z1127 86),Z4897,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1833,(R Z5605 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3761,Z7700,Z391⟩,⟨(R Z1222 u22 22),(R (R Z5075 u78 78) u84 84),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1994,Z5782,Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z6764 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4292 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z5236,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,Z6036,Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R Z6963 u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z7278,Z141⟩,⟨(R u86 Z927 86),(R Z4756 u78 78),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1591,(R Z5396 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2333 45),Z6316,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z310,Z3615,Z7503,Z310⟩,⟨(R u86 Z1143 86),(R (R Z4933 u56 56) u120 120),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1870,(R Z5651 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6508,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,Z7787,(R u65 Z440 65)⟩,⟨Z1278,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2041,(R Z5829 u124 124),Z2041,Z2041⟩,⟨Z2787,Z6806,Z2787,Z2787⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4456 u56 56) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R Z5264 u56 56) u120 120),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u43 Z2223 43),(R Z6108 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7047,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3191 126),Z7073,(R u1 Z5 1)⟩,⟨(R u45 Z627 45),(R (R Z4497 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1466,(R (R Z5273 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2228 107),Z6118,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z159,Z3452,(R Z7302 u16 16),Z159⟩,⟨Z953,(R (R Z4765 u78 78) u124 124),Z953,Z953⟩,⟨(R u64 Z1629 64),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2357 109),Z6328,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z329,Z3632,(R Z7514 u95 95),Z329⟩,⟨Z1148,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1148,Z1148⟩,⟨Z1880,(R Z5660 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3845,Z7818,Z459⟩,⟨Z1286,(R Z5138 u78 78),Z1286,Z1286⟩,⟨Z2048,(R (R Z5843 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2810 u56 56),Z6820,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u95 95) u128 128),Z7141,(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R (R Z4573 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1513 u95 95),(R Z5311 u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u43 Z2245 43),(R Z6172 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z191 u84 84),Z3496,(R Z7365 u16 16),(R Z191 u84 84)⟩,⟨Z993,(R Z4798 u84 84),Z993,Z993⟩,⟨Z1744,Z5532,Z1744,Z1744⟩,⟨Z2479,Z6374,Z2479,Z2479⟩⟩,⟨⟨Z352,Z3677,(R Z7570 u95 95),Z352⟩,⟨Z1164,Z5024,Z1164,Z1164⟩,⟨(R u109 Z1930 109),Z5711,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z6634,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,Z3886,Z499,Z499⟩,⟨Z1317,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨Z2077,Z5962,Z2077,Z2077⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z7203,(R u65 Z63 65)⟩,⟨Z813,Z4692,Z813,Z813⟩,⟨(R u86 Z1547 86),(R Z5352 u84 84),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 Z2299 45),Z6218,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,Z7414,(R u65 Z233 65)⟩,⟨(R u86 Z1071 86),(R (R Z4864 u56 56) u120 120),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1781,Z5580,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6418 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3721,Z7653,Z380⟩,⟨Z1193,(R (R Z5057 u78 78) u84 84),Z1193,Z1193⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨Z2681,Z6734,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1345 92),(R (R Z5205 u84 84) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2989 126),(R Z6926 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,Z7236,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4726 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2321 109),(R Z6276 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u86 Z285 86),Z3595,Z7457,(R u86 Z285 86)⟩,⟨(R u86 Z1132 86),(R (R Z4905 u78 78) u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1849,(R (R Z5621 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z396,Z3767,(R Z7769 u95 95),Z396⟩,⟨(R u86 Z1229 86),(R (R Z5083 u78 78) u84 84),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2006,Z5797,Z2006,Z2006⟩,⟨Z2734,(R Z6774 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u92 Z594 92),Z4378,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1386,Z5246,Z1386,Z1386⟩,⟨Z2202,Z6056,Z2202,Z2202⟩,⟨(R Z3076 u28 28),(R Z7001 u95 95),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3204 126),(R Z7087 u95 95),(R u1 Z16 1)⟩,⟨(R u109 Z659 109),Z4514,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1474,(R Z5282 u124 124),Z1474,Z1474⟩,⟨(R u107 Z2233 107),Z6134,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z164,Z3458,(R (R Z7312 u16 16) u95 95),Z164⟩,⟨Z959,Z4773,Z959,Z959⟩,⟨(R u92 Z1662 92),(R Z5411 u84 84),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6336,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z335,Z3639,Z7532,Z335⟩,⟨Z1152,(R (R Z4975 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1884,Z5671,Z1884,Z1884⟩,⟨(R u49 Z2577 49),Z6586,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨Z1299,(R Z5148 u78 78),Z1299,Z1299⟩,⟨Z2053,(R (R Z5853 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2828,Z6826,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3270 64),Z7158,(R u65 Z34 65)⟩,⟨Z750,(R Z4580 u124 124),Z750,Z750⟩,⟨Z1517,(R Z5331 u84 84),Z1517,Z1517⟩,⟨(R u43 Z2249 43),Z6180,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R (R Z7374 u16 16) u95 95),(R u1 Z195 1)⟩,⟨Z1001,Z4821,Z1001,Z1001⟩,⟨Z1755,Z5542,Z1755,Z1755⟩,⟨(R Z2485 u128 128),Z6384,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z357,Z3684,Z7584,Z357⟩,⟨Z1168,(R (R Z5032 u56 56) u120 120),Z1168,Z1168⟩,⟨Z1950,(R (R Z5721 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2642,Z6676,Z2642,Z2642⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4035 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R Z5186 u78 78),Z1327,Z1327⟩,⟨Z2084,Z5970,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z6872,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3345,Z7208,(R u65 Z67 65)⟩,⟨Z823,(R (R Z4696 u56 56) u120 120),Z823,Z823⟩,⟨(R u126 (R u86 Z1554 86) 126),(R Z5362 u84 84),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u45 Z2307 45),(R Z6236 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z247,Z3559,(R Z7426 u95 95),Z247⟩,⟨Z1083,(R Z4873 u124 124),Z1083,Z1083⟩,⟨Z1807,Z5587,Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z384,Z3737,Z7657,Z384⟩,⟨(R Z1199 u95 95),(R Z5065 u78 78),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1985,(R (R Z5770 u56 56) u120 120),Z1985,Z1985⟩,⟨(R u49 Z2694 49),(R Z6740 u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4238 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1349 92),Z5224,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6010,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z6939,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,Z7258,(R u65 Z117 65)⟩,⟨Z898,Z4744,Z898,Z898⟩,⟨Z1584,(R Z5383 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6294,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3602,(R Z7463 u95 95),(R Z295 u78 78)⟩,⟨(R u86 Z1136 86),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1858,(R (R Z5634 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z402,Z3810,(R Z7773 u95 95),Z402⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5102 u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2020,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2020,Z2020⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),Z6787,(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z602,(R Z4412 u124 124),Z602,Z602⟩,⟨(R u92 Z1394 92),Z5253,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2206,(R Z6070 u95 95),Z2206,Z2206⟩,⟨(R u45 Z3124 45),Z7005,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u126 Z3208 126) u128 128),Z7109,(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z4536,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1488,(R (R Z5294 u56 56) u120 120),Z1488,Z1488⟩,⟨(R u107 Z2237 107),Z6148,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z172,Z3464,(R Z7323 u16 16),Z172⟩,⟨Z981,(R Z4786 u84 84),Z981,Z981⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5513,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6350,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z343,Z3652,Z7536,Z343⟩,⟨Z1156,Z4991,Z1156,Z1156⟩,⟨Z1888,(R (R Z5689 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z477,Z3864,Z477,Z477⟩,⟨Z1305,(R (R Z5154 u78 78) u124 124),Z1305,Z1305⟩,⟨Z2060,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2060,Z2060⟩,⟨Z2832,Z6849,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R Z7181 u16 16),(R u1 Z39 1)⟩,⟨(R Z774 u95 95),Z4632,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1522,(R Z5335 u84 84),Z1522,Z1522⟩,⟨(R u107 Z2269 107),Z6190,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z211 1),Z3521,Z7399,(R u1 Z211 1)⟩,⟨Z1042,Z4837,Z1042,Z1042⟩,⟨Z1770,Z5550,Z1770,Z1770⟩,⟨(R u49 Z2492 49),Z6392,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z365,Z3707,Z7601,Z365⟩,⟨Z1177,Z5042,Z1177,Z1177⟩,⟨Z1961,(R Z5735 u124 124),Z1961,Z1961⟩,⟨(R Z2653 u56 56),Z6692,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4084,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1334 92),(R Z5194 u84 84),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2093,Z5978,Z2093,Z2093⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,Z7216,(R u65 Z71 65)⟩,⟨(R Z827 u78 78),(R (R (R Z4709 u56 56) u120 120) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u126 (R u86 Z1563 86) 126),(R Z5366 u84 84),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨(R u45 Z2311 45),(R Z6242 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z258,Z3570,Z7435,Z258⟩,⟨(R u86 Z1124 86),(R (R Z4885 u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u107 Z1827 107),Z5600,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z388,Z3758,Z7673,Z388⟩,⟨Z1207,(R (R Z5070 u78 78) u124 124),Z1207,Z1207⟩,⟨Z1991,Z5778,Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z6755,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4266 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R Z5232 u124 124),Z1360,Z1360⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z6953,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R Z7267 u95 95),(R u65 Z127 65)⟩,⟨Z907,(R Z4751 u78 78),Z907,Z907⟩,⟨Z1588,(R Z5392 u84 84),Z1588,Z1588⟩,⟨Z2329,Z6304,Z2329,Z2329⟩⟩,⟨⟨Z306,Z3608,(R Z7493 u95 95),Z306⟩,⟨(R u86 Z1140 86),Z4927,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1864,Z5646,Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7778,(R u1 Z414 1)⟩,⟨Z1266,(R (R Z5112 u78 78) u124 124),Z1266,Z1266⟩,⟨Z2032,Z5822,Z2032,Z2032⟩,⟨(R u126 Z2777 126),Z6797,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u92 Z608 92),Z4428,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1442 92),Z5258,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2216 43),Z6092,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7025,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3213 64),Z7122,(R u65 Z25 65)⟩,⟨(R Z694 u16 16),(R Z4542 u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1497,(R Z5304 u124 124),Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z6158,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z185,Z3489,(R (R Z7345 u16 16) u95 95),Z185⟩,⟨(R Z986 u84 84),(R Z4792 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5527,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6366,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z348,Z3671,Z7547,Z348⟩,⟨Z1160,(R (R Z5008 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u45 Z1905 45),Z5701,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R Z6612 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨Z1313,(R Z5164 u78 78),Z1313,Z1313⟩,⟨(R Z2072 u56 56),Z5903,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2836 u120 120),Z6853,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,Z7191,(R u1 Z43 1)⟩,⟨Z809,(R (R Z4660 u56 56) u120 120),Z809,Z809⟩,⟨(R (R Z1541 u22 22) u62 62),(R Z5341 u84 84),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u107 Z2275 107),Z6206,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7404,(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),Z4848,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1777,(R (R Z5568 u56 56) u120 120),Z1777,Z1777⟩,⟨(R u49 Z2497 49),Z6404,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3713,(R Z7607 u95 95),(R Z375 u16 16)⟩,⟨Z1184,(R Z5048 u124 124),Z1184,Z1184⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R (R Z2677 u84 84) u120 120),Z6722,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4120,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1341,(R Z5198 u84 84),Z1341,Z1341⟩,⟨(R Z2099 u120 120),Z5996,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2968 u62 62),Z6910,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,Z7229,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4717 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,(R Z5372 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R (R Z6264 u16 16) u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3578,(R Z7453 u95 95),(R Z272 u22 22)⟩,⟨(R u86 Z1128 86),(R (R (R Z4898 u56 56) u120 120) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1837,Z5608,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z392,Z3762,(R Z7706 u95 95),Z392⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5077 u78 78) u84 84),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1995,(R (R (R Z5783 u56 56) u120 120) u124 124),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R Z6765 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4296 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1382 u28 28),Z5237,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2196,Z6044,Z2196,Z2196⟩,⟨(R u107 Z3044 107),Z6973,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z146,Z3436,Z7280,Z146⟩,⟨(R u86 Z928 86),(R Z4759 u78 78),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1592,(R Z5398 u84 84),Z1592,Z1592⟩,⟨(R u45 Z2334 45),(R Z6318 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z320,Z3616,(R Z7504 u95 95),Z320⟩,⟨(R u86 Z1144 86),(R Z4934 u124 124),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1875,Z5653,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6514,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3823,Z7788,(R u65 Z443 65)⟩,⟨Z1279,(R (R Z5124 u78 78) u124 124),Z1279,Z1279⟩,⟨Z2043,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2043,Z2043⟩,⟨Z2801,Z6809,Z2801,Z2801⟩⟩,⟨⟨Z613,Z4470,Z613,Z613⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5265 u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2224 43),Z6110,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),(R Z7059 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3193 126),(R Z7074 u95 95),(R u1 Z8 1)⟩,⟨(R u45 Z628 45),(R (R Z4498 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1467,(R Z5274 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z6120,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z160,Z3454,(R Z7308 u16 16),Z160⟩,⟨Z954,(R Z4767 u78 78),Z954,Z954⟩,⟨(R u64 Z1634 64),(R (R Z5405 u84 84) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6330,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z331,Z3633,Z7517,Z331⟩,⟨Z1149,Z4970,Z1149,Z1149⟩,⟨Z1881,Z5662,Z1881,Z1881⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,Z3847,Z7834,Z460⟩,⟨Z1287,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1287,Z1287⟩,⟨Z2049,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2049,Z2049⟩,⟨(R Z2811 u56 56),(R Z6821 u95 95),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3261 u95 95) u128 128),Z7142,(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R (R Z4574 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1514 u95 95),(R Z5327 u84 84),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u43 Z2246 43),Z6174,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3498,(R Z7366 u16 16),(R Z192 u84 84)⟩,⟨Z995,Z4813,Z995,Z995⟩,⟨Z1748,(R (R Z5538 u56 56) u120 120),Z1748,Z1748⟩,⟨(R Z2482 u128 128),Z6378,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z353,Z3680,Z7579,Z353⟩,⟨Z1165,(R (R Z5025 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u109 Z1931 109),Z5712,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z6640,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z4032,Z500,Z500⟩,⟨Z1324,(R Z5182 u78 78),Z1324,Z1324⟩,⟨Z2079,Z5964,Z2079,Z2079⟩,⟨(R u49 Z2898 49),Z6869,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7204,(R u65 Z64 65)⟩,⟨Z820,(R (R Z4693 u56 56) u120 120),Z820,Z820⟩,⟨(R u126 Z1549 126),(R Z5358 u84 84),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2300 45),Z6220,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,(R Z7415 u95 95),(R u65 Z237 65)⟩,⟨(R u86 Z1072 86),(R Z4865 u124 124),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1782,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6420 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z381,Z3724,Z7654,Z381⟩,⟨(R Z1195 u95 95),(R Z5059 u78 78),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1976,(R (R Z5757 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4188 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1346 92),(R Z5207 u84 84),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6007,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2990 126),Z6932,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z113,Z3393,Z7239,Z113⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R (R Z5379 u84 84) u124 124),Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R Z6280 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z286,Z3598,Z7458,Z286⟩,⟨(R u86 Z1133 86),(R Z4907 u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1850,Z5626,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z6464 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z397,Z3773,(R Z7770 u95 95),Z397⟩,⟨(R u86 Z1230 86),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2008,(R (R Z5798 u56 56) u120 120),Z2008,Z2008⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),Z6779,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z596,Z4404,Z596,Z596⟩,⟨(R u92 Z1388 92),Z5247,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,Z6060,Z2203,Z2203⟩,⟨Z3105,Z7002,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 Z3205 126) u128 128),Z7096,(R u1 Z18 1)⟩,⟨(R u109 Z660 109),Z4516,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1475,(R (R Z5288 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u107 Z2234 107),Z6136,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z165,Z3460,(R Z7314 u16 16),Z165⟩,⟨Z960,(R (R Z4780 u56 56) u120 120),Z960,Z960⟩,⟨(R u92 Z1663 92),(R (R (R (R Z5412 u56 56) u84 84) u120 120) u124 124),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨Z2382,Z6338,Z2382,Z2382⟩⟩,⟨⟨Z336,Z3641,Z7533,Z336⟩,⟨Z1153,Z4986,Z1153,Z1153⟩,⟨Z1885,(R (R Z5676 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1301,(R Z5150 u78 78),Z1301,Z1301⟩,⟨Z2054,(R Z5854 u124 124),Z2054,Z2054⟩,⟨Z2829,Z6833,Z2829,Z2829⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3271 64),(R Z7173 u16 16),Z35⟩,⟨Z752,Z4588,Z752,Z752⟩,⟨(R Z1518 u95 95),(R Z5332 u84 84),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u43 Z2250 43),Z6182,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R Z7378 u16 16),(R u1 Z200 1)⟩,⟨Z1002,(R (R Z4822 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1756,Z5546,Z1756,Z1756⟩,⟨(R Z2486 u128 128),Z6386,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z359,Z3688,Z7586,Z359⟩,⟨Z1170,(R Z5033 u124 124),Z1170,Z1170⟩,⟨Z1955,(R (R Z5728 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2648,Z6680,Z2648,Z2648⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4036 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1329 u28 28),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2086,Z5972,Z2086,Z2086⟩,⟨(R u113 Z2934 113),(R Z6885 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7210,(R u65 Z68 65)⟩,⟨(R Z824 u78 78),(R Z4698 u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u86 Z1556 86),(R Z5363 u84 84),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2308 45),(R Z6238 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z249,Z3564,Z7428,Z249⟩,⟨Z1094,(R (R Z4879 u56 56) u120 120),Z1094,Z1094⟩,⟨(R u107 Z1815 107),Z5593,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z385,Z3738,Z7658,Z385⟩,⟨(R Z1200 u95 95),(R Z5066 u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1986,(R Z5771 u124 124),Z1986,Z1986⟩,⟨(R u49 Z2700 49),Z6742,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4240 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,Z5225,Z1351,Z1351⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6012,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),Z6947,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z7259,(R u65 Z118 65)⟩,⟨(R Z904 u22 22),(R (R Z4747 u56 56) u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1585,(R Z5385 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6296,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3603,Z7474,Z300⟩,⟨(R u86 Z1137 86),(R (R Z4918 u78 78) u124 124),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1859,(R (R Z5639 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6480,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3811,(R Z7774 u95 95),Z406⟩,⟨Z1254,(R Z5105 u78 78),Z1254,Z1254⟩,⟨Z2021,(R (R Z5813 u56 56) u120 120),Z2021,Z2021⟩,⟨(R u126 Z2768 126),Z6788,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z603 92),Z4422,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1395 92),(R (R Z5254 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2212 43),(R Z6072 u95 95),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3125 45),Z7006,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3209 126),(R Z7110 u95 95),(R u65 Z22 65)⟩,⟨Z688,(R (R Z4537 u56 56) u120 120),Z688,Z688⟩,⟨Z1489,(R Z5295 u124 124),Z1489,Z1489⟩,⟨(R u107 Z2238 107),Z6150,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z174,Z3465,(R (R Z7324 u16 16) u95 95),Z174⟩,⟨(R Z983 u84 84),(R Z4788 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6352,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z344,Z3653,Z7537,Z344⟩,⟨Z1157,(R (R Z4998 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1889,(R (R Z5694 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u49 Z2591 49),(R Z6604 u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1306,(R Z5156 u78 78),Z1306,Z1306⟩,⟨Z2062,(R (R Z5865 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2833,Z6850,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R Z7183 u16 16),(R u1 Z40 1)⟩,⟨(R Z775 u95 95),(R (R Z4634 u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1525,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1525,Z1525⟩,⟨(R u107 Z2270 107),Z6198,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3522,Z7400,(R u1 Z213 1)⟩,⟨Z1056,Z4838,Z1056,Z1056⟩,⟨Z1771,Z5561,Z1771,Z1771⟩,⟨(R u49 Z2493 49),Z6394,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z366,Z3708,Z7602,Z366⟩,⟨Z1178,(R (R Z5043 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1962,(R (R Z5739 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2654 u56 56),Z6696,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4104,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1335 92),(R Z5195 u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2096 u120 120),Z5980,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2960,Z6903,Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z7218,Z87⟩,⟨Z828,(R (R (R Z4710 u56 56) u120 120) u124 124),Z828,Z828⟩,⟨Z1573,(R Z5367 u84 84),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z6244 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3572,(R Z7436 u95 95),Z262⟩,⟨(R u86 Z1125 86),(R (R Z4890 u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u107 Z1828 107),Z5603,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3759,(R Z7697 u95 95),Z389⟩,⟨Z1209,(R Z5072 u78 78),Z1209,Z1209⟩,⟨Z1992,(R (R Z5779 u56 56) u120 120),Z1992,Z1992⟩,⟨(R u113 Z2714 113),Z6758,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4268 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1371,Z5234,Z1371,Z1371⟩,⟨Z2176,Z6024,Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z6954,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,(R Z7270 u95 95),(R u65 Z128 65)⟩,⟨(R Z908 u22 22),(R (R Z4752 u78 78) u84 84),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1589,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z6306,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,Z3613,Z7494,Z308⟩,⟨(R u86 Z1141 86),Z4928,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1866,(R (R (R Z5647 u56 56) u120 120) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z6502 u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3818,Z7782,(R u1 Z423 1)⟩,⟨Z1275,(R Z5116 u78 78),Z1275,Z1275⟩,⟨Z2035,(R (R Z5824 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u86 Z2778 86) 126),Z6800,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨Z609,Z4452,Z609,Z609⟩,⟨(R u92 Z1445 92),Z5260,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2219 43),Z6096,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7037 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3220 64),(R Z7137 u95 95),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z4552,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2242,Z6160,Z2242,Z2242⟩⟩,⟨⟨(R Z188 u84 84),Z3491,(R Z7348 u16 16),(R Z188 u84 84)⟩,⟨Z988,(R Z4794 u84 84),Z988,Z988⟩,⟨Z1731,(R (R Z5528 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6368,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z349,Z3672,Z7552,Z349⟩,⟨Z1161,(R Z5009 u124 124),Z1161,Z1161⟩,⟨(R u109 Z1918 109),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z6616 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨Z1314,(R Z5165 u78 78),Z1314,Z1314⟩,⟨(R Z2074 u56 56),Z5956,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R Z2837 u120 120),(R Z6857 u95 95),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,Z7193,(R u1 Z44 1)⟩,⟨Z810,Z4676,Z810,Z810⟩,⟨(R (R Z1543 u22 22) u62 62),(R (R (R Z5348 u56 56) u84 84) u120 120),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u107 Z2277 107),Z6208,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3545,Z7405,(R u65 Z227 65)⟩,⟨(R Z1067 u22 22),(R (R Z4855 u56 56) u120 120),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1778,(R Z5569 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2499 49),Z6406,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3715,(R Z7610 u95 95),(R Z377 u16 16)⟩,⟨Z1186,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1186,Z1186⟩,⟨Z1967,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),Z6725,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4128 u78 78) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1342,(R Z5199 u84 84),Z1342,Z1342⟩,⟨(R Z2100 u120 120),(R Z5998 u95 95),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2971 u62 62),Z6915,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3380,Z7232,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z5374 u84 84),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z6268 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z273 u22 22),Z3589,Z7454,(R Z273 u22 22)⟩,⟨(R u86 Z1129 86),(R (R Z4900 u56 56) u120 120),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1838,Z5609,Z1838,Z1838⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨Z393,Z3763,(R Z7707 u95 95),Z393⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5078 u78 78) u84 84),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1996,(R (R Z5785 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R Z6770 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4298 u56 56) u84 84) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z5242,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,Z6048,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z6974 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z148,Z3437,(R Z7296 u16 16),Z148⟩,⟨(R Z933 u84 84),(R Z4760 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1594,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1594,Z1594⟩,⟨(R u45 Z2336 45),(R Z6320 u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z321,Z3618,Z7506,Z321⟩,⟨(R u86 Z1145 86),(R Z4938 u84 84),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1876,Z5655,Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z6570 u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,Z7791,(R u65 Z446 65)⟩,⟨Z1280,(R Z5126 u78 78),Z1280,Z1280⟩,⟨Z2044,(R (R Z5834 u56 56) u120 120),Z2044,Z2044⟩,⟨Z2804,(R Z6810 u95 95),Z2804,Z2804⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z5267,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u43 Z2225 43),Z6112,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),Z7068,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35475 ok35475)
