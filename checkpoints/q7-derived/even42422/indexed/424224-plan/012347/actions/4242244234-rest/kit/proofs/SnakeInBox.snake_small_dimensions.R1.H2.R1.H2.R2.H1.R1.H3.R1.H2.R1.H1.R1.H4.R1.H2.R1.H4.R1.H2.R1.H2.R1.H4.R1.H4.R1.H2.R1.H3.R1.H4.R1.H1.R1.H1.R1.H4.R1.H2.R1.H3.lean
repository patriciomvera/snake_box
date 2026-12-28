import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34190 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210255) (lf 3589) (lf 3589)) (node (lf 8033879178167428) (lf 27421874206) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17070651) (lf 12662652016648) (lf 17070651) (lf 17070651)) (node (lf 108187) (lf 8385584908751908) (lf 108187) (lf 108187))) (node (node (lf 27022135943) (lf 11980317154348) (lf 27022135943) (lf 27022135943)) (node (lf 5372024291182269986) (lf 7260510969424942) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17071665) (lf 9020274242518024) (lf 17071665) (lf 17071665)) (node (lf 64868007) (lf 6697285060158502) (lf 64868007) (lf 64868007))) (node (node (lf 2285640201) (lf 6415532250651664) (lf 2285640201) (lf 2285640201)) (node (lf 32123999911) (lf 7895481355115584) (lf 32123999911) (lf 32123999911)) (node (lf 104011) (lf 27938283532) (lf 104011) (lf 104011)) (node (lf 67492585) (lf 12943168136240) (lf 67492585) (lf 67492585))) (node (node (lf 29165431433) (lf 8948808133663768) (lf 29165431433) (lf 29165431433)) (node (lf 24878343831) (lf 15348377084964) (lf 24878343831) (lf 24878343831)) (node (lf 30253882057) (lf 7331287736023054) (lf 30253882057) (lf 30253882057)) (node (lf 201607) (lf 9020143246014520) (lf 201607) (lf 201607)))) (node (node (node (lf 83595) (lf 199017) (lf 83595) (lf 83595)) (node (lf 31048683143) (lf 7893279110618152) (lf 31048683143) (lf 31048683143)) (node (lf 17062723131) (lf 5851894024521736) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 7330603494040612) (lf 48719) (lf 48719))) (node (node (lf 71179) (lf 51213370) (lf 71179) (lf 71179)) (node (lf 6588487205) (lf 55663662) (lf 6588487205) (lf 6588487205)) (node (lf 34410429624) (lf 16236883745804) (lf 34410429624) (lf 34410429624)) (node (lf 28628523) (lf 8386822127777830) (lf 28628523) (lf 28628523))) (node (node (lf 21242377) (lf 8949631693648912) (lf 21242377) (lf 21242377)) (node (lf 6589010449) (lf 55679052) (lf 6589010449) (lf 6589010449)) (node (lf 31864494795) (lf 15967641956364) (lf 31864494795) (lf 31864494795)) (node (lf 66973415) (lf 13494268229680) (lf 66973415) (lf 66973415))) (node (node (lf 41760395) (lf 27420301336) (lf 41760395) (lf 41760395)) (node (lf 8668436978551958) (lf 14525086070822) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 7755433910044820) (lf 8314801699702804) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 206095) (lf 9023441780922424) (lf 206095) (lf 206095)))) (node (node (node (lf 51712645) (lf 215971) (lf 51712645) (lf 51712645)) (node (lf 14105727527) (lf 7895065817026600) (lf 14105727527) (lf 14105727527)) (node (lf 17062190623) (lf 11700577260552) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 8175715625236516) (lf 54887) (lf 54887))) (node (node (lf 9434640309819908) (lf 6554757911556112) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 8199096845) (lf 30112530486) (lf 8199096845) (lf 8199096845)) (node (lf 8036082504795268) (lf 13078728558604) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248621) (lf 15965762904106) (lf 62248621) (lf 62248621))) (node (node (lf 76309) (lf 27686640656) (lf 76309) (lf 76309)) (node (lf 12806297306258) (lf 29966229512) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105873039) (lf 17620136927244) (lf 28105873039) (lf 28105873039)) (node (lf 55869) (lf 17623358165040) (lf 55869) (lf 55869))) (node (node (lf 25677344399) (lf 23126890526) (lf 25677344399) (lf 25677344399)) (node (lf 25818393768) (lf 31197024304) (lf 25818393768) (lf 25818393768)) (node (lf 108183) (lf 7330601346556948) (lf 108183) (lf 108183)) (node (lf 208167) (lf 8390123615475772) (lf 208167) (lf 208167)))) (node (node (node (lf 43855495) (lf 14044983498768) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 25009615916) (lf 31317118629) (lf 31317118629)) (node (lf 34275686047) (lf 6627324605788168) (lf 34275686047) (lf 34275686047)) (node (lf 61196965) (lf 6274522836128806) (lf 61196965) (lf 61196965))) (node (node (lf 27824824975) (lf 8947707548285968) (lf 27824824975) (lf 27824824975)) (node (lf 14911036971) (lf 8951011720338490) (lf 14911036971) (lf 14911036971)) (node (lf 27030030985) (lf 17614499761164) (lf 27030030985) (lf 27030030985)) (node (lf 66969319) (lf 7331291494119466) (lf 66969319) (lf 66969319))) (node (node (lf 41758355) (lf 7892177451498520) (lf 41758355) (lf 41758355)) (node (lf 29221) (lf 29978816524) (lf 29221) (lf 29221)) (node (lf 13040393745) (lf 6485625849009166) (lf 13040393745) (lf 13040393745)) (node (lf 9024756340350174) (lf 9020142440708146) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 18979) (lf 14593535013918) (lf 18979) (lf 18979)) (node (lf 33738816187) (lf 17622164897848) (lf 33738816187) (lf 33738816187)) (node (lf 56988313) (lf 6274247689784356) (lf 56988313) (lf 56988313)) (node (lf 205113) (lf 9023170124238928) (lf 205113) (lf 205113))))) (node (node (node (node (lf 34315) (lf 212315) (lf 34315) (lf 34315)) (node (lf 7394316839) (lf 8951007962242078) (lf 7394316839) (lf 7394316839)) (node (lf 33341) (lf 15961199482888) (lf 33341) (lf 33341)) (node (lf 8811378329097370) (lf 12941289087012) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 22722974341) (lf 14041901471788) (lf 22722974341) (lf 22722974341)) (node (lf 23533541003) (lf 6768204634420270) (lf 23533541003) (lf 23533541003)) (node (lf 17068593) (lf 8317823746088968) (lf 17068593) (lf 17068593)) (node (lf 48345959496) (lf 6627328632320038) (lf 48345959496) (lf 48345959496))) (node (node (lf 4464137) (lf 23391656976) (lf 4464137) (lf 4464137)) (node (lf 25681546895) (lf 55672896) (lf 25681546895) (lf 25681546895)) (node (lf 53843595) (lf 34393317388) (lf 53843595) (lf 53843595)) (node (lf 34422249704) (lf 16241715602480) (lf 34422249704) (lf 34422249704))) (node (node (lf 14863981684872) (lf 7894101596861464) (lf 14863981684872) (lf 14863981684872)) (node (lf 24878337687) (lf 14527769911332) (lf 24878337687) (lf 24878337687)) (node (lf 54893201) (lf 9020137608869902) (lf 54893201) (lf 54893201)) (node (lf 200969) (lf 8386961982651448) (lf 200969) (lf 200969)))) (node (node (node (lf 6836920372497540) (lf 209257) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6415535501558918) (lf 24471694376) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740691487) (lf 6485212726839304) (lf 8740691487) (lf 8740691487)) (node (lf 114383) (lf 9019453366887460) (lf 114383) (lf 114383))) (node (node (lf 40705675) (lf 53577292) (lf 40705675) (lf 40705675)) (node (lf 8199099941) (lf 6768205708162102) (lf 8199099941) (lf 8199099941)) (node (lf 102083) (lf 11702186289164) (lf 102083) (lf 102083)) (node (lf 62248651) (lf 8177090283216934) (lf 62248651) (lf 62248651))) (node (node (lf 38083720) (lf 7894512839983120) (lf 38083720) (lf 38083720)) (node (lf 8737018385) (lf 15421670998094) (lf 8737018385) (lf 8737018385)) (node (lf 31867640517) (lf 13494268229644) (lf 31867640517) (lf 31867640517)) (node (lf 128635) (lf 16380497262640) (lf 128635) (lf 128635))) (node (node (lf 49624725) (lf 8952244107526168) (lf 49624725) (lf 49624725)) (node (lf 14970409) (lf 14523744937002) (lf 14970409) (lf 14970409)) (node (lf 45639) (lf 11702187873300) (lf 45639) (lf 45639)) (node (lf 213279) (lf 9020281221839932) (lf 213279) (lf 213279)))) (node (node (node (lf 13491068014725) (lf 212349) (lf 13491068014725) (lf 13491068014725)) (node (lf 7663276581) (lf 14595953563688) (lf 7663276581) (lf 7663276581)) (node (lf 34276212411) (lf 9018899852973064) (lf 34276212411) (lf 34276212411)) (node (lf 124645) (lf 8316590553594916) (lf 124645) (lf 124645))) (node (node (lf 10615529999) (lf 7258445358575632) (lf 10615529999) (lf 10615529999)) (node (lf 25412589221) (lf 7261199774810170) (lf 25412589221) (lf 25412589221)) (node (lf 54366919) (lf 16239836547084) (lf 54366919) (lf 54366919)) (node (lf 16317982808236) (lf 6697285597029418) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40184453) (lf 8952243033784336) (lf 40184453) (lf 40184453)) (node (lf 8527424342803602) (lf 15352396292104) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132404879) (lf 17623895037964) (lf 32132404879) (lf 32132404879)) (node (lf 6886012574028586078) (lf 6627330242932786) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 15281266961550) (lf 7189590321421342) (lf 15281266961550) (lf 15281266961550)) (node (lf 25818386584) (lf 15349186064434) (lf 25818386584) (lf 25818386584)) (node (lf 102039) (lf 6908801195208724) (lf 102039) (lf 102039)) (node (lf 207147) (lf 8176268870715454) (lf 207147) (lf 207147)))) (node (node (node (lf 5509489161) (lf 11841667356696) (lf 5509489161) (lf 5509489161)) (node (lf 24874666633) (lf 14595417739308) (lf 24874666633) (lf 24874666633)) (node (lf 34275679903) (lf 8175436989231112) (lf 34275679903) (lf 34275679903)) (node (lf 16248995154084) (lf 8174478943081510) (lf 16248995154084) (lf 16248995154084))) (node (node (lf 27829018251) (lf 6766963657297936) (lf 27829018251) (lf 27829018251)) (node (lf 8468585999) (lf 34140126266) (lf 8468585999) (lf 8468585999)) (node (lf 28104297097) (lf 12942094390284) (lf 28104297097) (lf 28104297097)) (node (lf 66969263) (lf 9020141366966314) (lf 66969263) (lf 66969263))) (node (node (lf 48049799) (lf 7892864646271000) (lf 48049799) (lf 48049799)) (node (lf 31253) (lf 14525079779342) (lf 31253) (lf 31253)) (node (lf 13040390673) (lf 13075775774734) (lf 13040390673) (lf 13040390673)) (node (lf 8989227831901374) (lf 8388198127935538) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 84643) (lf 7050089782607902) (lf 84643) (lf 84643)) (node (lf 33738290859) (lf 16247776401468) (lf 33738290859) (lf 33738290859)) (node (lf 63003) (lf 8174203796737060) (lf 63003) (lf 63003)) (node (lf 219451) (lf 9023586199198828) (lf 219451) (lf 219451))))) (node (node (node (node (lf 75397) (lf 213345) (lf 75397) (lf 75397)) (node (lf 5299825134215644166) (lf 8952244912832542) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50690747) (lf 6624438387743752) (lf 50690747) (lf 50690747)) (node (lf 47693) (lf 15964957597732) (lf 47693) (lf 47693))) (node (node (lf 27022140041) (lf 12530341407790) (lf 27022140041) (lf 27022140041)) (node (lf 25144678027) (lf 7894104549651502) (lf 25144678027) (lf 25144678027)) (node (lf 5769115597764849712) (lf 11289062546444) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 61198025) (lf 8175441015762982) (lf 61198025) (lf 61198025))) (node (node (lf 10884489743) (lf 7260506942893072) (lf 10884489743) (lf 10884489743)) (node (lf 16380782793894) (lf 7895344989902920) (lf 16380782793894) (lf 16380782793894)) (node (lf 8247326714725514) (lf 14317562913804) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34421723344) (lf 13081412923440) (lf 34421723344) (lf 34421723344))) (node (node (lf 79387) (lf 7261195211407384) (lf 79387) (lf 79387)) (node (lf 33201942195) (lf 16246159497252) (lf 33201942195) (lf 33201942195)) (node (lf 59089553) (lf 5851895635134484) (lf 59089553) (lf 59089553)) (node (lf 208137) (lf 8387374299514936) (lf 208137) (lf 208137)))) (node (node (node (lf 18092549) (lf 209261) (lf 18092549) (lf 18092549)) (node (lf 8104935922943110) (lf 8949634914874408) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471211551) (lf 8314800089090056) (lf 8471211551) (lf 8471211551)) (node (lf 33866321) (lf 7331015810904100) (lf 33866321) (lf 33866321))) (node (node (lf 53302923) (lf 108739) (lf 53302923) (lf 53302923)) (node (lf 14645746219) (lf 14594346614838) (lf 14645746219) (lf 14645746219)) (node (lf 22274792260612) (lf 16237689055244) (lf 22274792260612) (lf 22274792260612)) (node (lf 62772907) (lf 9023164487094310) (lf 62772907) (lf 62772907))) (node (node (lf 54600328) (lf 7261743893483536) (lf 54600328) (lf 54600328)) (node (lf 10700453750265872) (lf 58828896) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 16247379040970) (lf 16380497262604) (lf 16247379040970) (lf 16247379040970)) (node (lf 66975475) (lf 16244131530800) (lf 66975475) (lf 66975475))) (node (node (lf 29577262228) (lf 6766965536346142) (lf 29577262228) (lf 29577262228)) (node (lf 17068569) (lf 14527771484202) (lf 17068569) (lf 17068569)) (node (lf 60951) (lf 9018901463585812) (lf 60951) (lf 60951)) (node (lf 199973) (lf 8387374836385852) (lf 199973) (lf 199973)))) (node (node (node (lf 10231303) (lf 211867) (lf 10231303) (lf 10231303)) (node (lf 14107824677) (lf 55660584) (lf 14107824677) (lf 14107824677)) (node (lf 25954180767) (lf 14311925768200) (lf 25954180767) (lf 25954180767)) (node (lf 118467) (lf 8177090014781476) (lf 118467) (lf 118467))) (node (node (lf 4866635143709728266) (lf 6062589015505936) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25278370980) (lf 8950049647657018) (lf 25278370980) (lf 25278370980)) (node (lf 54365831) (lf 22292745228) (lf 54365831) (lf 54365831)) (node (lf 17074789935) (lf 6627329169190954) (lf 17074789935) (lf 17074789935))) (node (node (lf 14588969297028) (lf 6132958833949720) (lf 14588969297028) (lf 14588969297028)) (node (lf 16016933) (lf 28362950668) (lf 16016933) (lf 16016933)) (node (lf 8389164252630158) (lf 11289065703438) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6885977045520137278) (lf 8175442626375730) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 25443865) (lf 6556821374921758) (lf 25443865) (lf 25443865)) (node (lf 8202774059) (lf 15972895871026) (lf 8202774059) (lf 8202774059)) (node (lf 25473609) (lf 8316450967156756) (lf 25473609) (lf 25473609)) (node (lf 203057) (lf 9023167708319806) (lf 203057) (lf 203057)))) (node (node (node (lf 4757210232804084740) (lf 39863832) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 12667110115464) (lf 27425544236) (lf 12667110115464) (lf 12667110115464)) (node (lf 8950050334530718) (lf 7331286930716680) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 29150759) (lf 12666678566950) (lf 29150759) (lf 29150759))) (node (node (lf 27829026447) (lf 8948394743058448) (lf 27829026447) (lf 27829026447)) (node (lf 6319525391) (lf 7895069038252096) (lf 6319525391) (lf 6319525391)) (node (lf 31327621769) (lf 15965762901004) (lf 31327621769) (lf 31327621769)) (node (lf 34288279215) (lf 9020691122784298) (lf 34288279215) (lf 34288279215))) (node (node (lf 6564361) (lf 23125317656) (lf 6564361) (lf 6564361)) (node (lf 8470687271) (lf 16246155302932) (lf 8470687271) (lf 8470687271)) (node (lf 30253883085) (lf 6626913094231054) (lf 30253883085) (lf 30253883085)) (node (lf 33866305) (lf 9023440975616050) (lf 33866305) (lf 33866305))) (node (node (lf 84517) (lf 7894514719031326) (lf 84517) (lf 84517)) (node (lf 33737762475) (lf 17622165946428) (lf 33737762475) (lf 33737762475)) (node (lf 113355) (lf 6274522567693348) (lf 113355) (lf 113355)) (lf 220481)))) (node (node (node (node (lf 75399) (lf 197987) (lf 75399) (lf 75399)) (node (lf 23532490375) (lf 6415535471877160) (lf 23532490375) (lf 23532490375)) (node (lf 97855) (lf 10188748761096) (lf 97855) (lf 97855)) (node (lf 58043085) (lf 6486178557617188) (lf 58043085) (lf 58043085))) (node (node (lf 7048438653193348) (lf 51207214) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8245123388097674) (lf 14594344517678) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34544646841) (lf 12663457324044) (lf 34544646841) (lf 34544646841)) (node (lf 61182633) (lf 6909078489036838) (lf 61182633) (lf 61182633))) (node (node (lf 12853773) (lf 7190413076100112) (lf 12853773) (lf 12853773)) (node (lf 6589012521) (lf 30117249096) (lf 6589012521) (lf 6589012521)) (node (lf 10891856397) (lf 17616110380044) (lf 10891856397) (lf 10891856397)) (node (lf 126583) (lf 16242520911920) (lf 126583) (lf 126583))) (node (node (lf 79507) (lf 14595412496408) (lf 79507) (lf 79507)) (node (lf 6697699689188502) (lf 17622159654948) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 124627) (lf 6485214337452052) (lf 124627) (lf 124627)) (node (lf 206093) (lf 9021517635559480) (lf 206093) (lf 206093)))) (node (node (node (lf 18098693) (lf 205711) (lf 18098693) (lf 18098693)) (node (lf 5513169417) (lf 7894516061208616) (lf 5513169417) (lf 5513169417)) (node (lf 17062196767) (lf 6626087655197704) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 9019865683750948) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 9434636550935556) (lf 5569595485728784) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 14642600485) (lf 7895067696074806) (lf 14642600485) (lf 14642600485)) (node (lf 28642216581) (lf 22024308748) (lf 28642216581) (lf 28642216581)) (node (lf 121453) (lf 12942094393386) (lf 121453) (lf 121453))) (node (node (lf 47000211) (lf 7895337473710096) (lf 47000211) (lf 47000211)) (node (lf 15494707) (lf 14521856968712) (lf 15494707) (lf 15494707)) (node (lf 14919441935) (lf 16244131530764) (lf 14919441935) (lf 14919441935)) (node (lf 65918651) (lf 16383181627440) (lf 65918651) (lf 65918651))) (node (node (lf 81439) (lf 7892865451577374) (lf 81439) (lf 81439)) (node (lf 25952611993) (lf 17620550615082) (lf 25952611993) (lf 25952611993)) (node (lf 126681) (lf 17612083847188) (lf 126681) (lf 126681)) (node (lf 197927) (lf 9021518172430396) (lf 197927) (lf 197927)))) (node (node (node (lf 52236935) (lf 219519) (lf 52236935) (lf 52236935)) (node (lf 14105727497) (lf 7189592200469548) (lf 14105727497) (lf 14105727497)) (node (lf 25684700831) (lf 6626912288924680) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 9023164218658852) (lf 124611) (lf 124611))) (node (node (lf 21378702983) (lf 7188488930737168) (lf 21378702983) (lf 21378702983)) (node (lf 89647) (lf 7895343110854714) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 13491315428364) (lf 14114132549) (lf 14114132549)) (node (lf 12886153763527726) (lf 8316179042037802) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 40185491) (lf 7047752515075096) (lf 40185491) (lf 40185491)) (node (lf 26149) (lf 55336972) (lf 26149) (lf 26149)) (node (lf 13040393805) (lf 8314800894396430) (lf 13040393805) (lf 13040393805)) (node (lf 34560929471) (lf 6909080099649586) (lf 34560929471) (lf 34560929471))) (node (node (lf 17052177) (lf 8949358694788126) (lf 17052177) (lf 17052177)) (node (lf 5660817894048293914) (lf 15349992946744) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994505) (lf 9020688169994260) (lf 56994505) (lf 56994505)) (node (lf 213303) (lf 9023168513626180) (lf 213303) (lf 213303)))) (node (node (node (lf 20573393543) (lf 42810398) (lf 20573393543) (lf 20573393543)) (node (lf 15967659051144) (lf 34136456236) (lf 15967659051144) (lf 15967659051144)) (node (lf 8740698673) (lf 9020136803563528) (lf 8740698673) (lf 8740698673)) (node (lf 61197991) (lf 16240104988710) (lf 61197991) (lf 61197991))) (node (node (lf 7259959083474570) (lf 7048713514014736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914706983) (lf 7895343916161088) (lf 14914706983) (lf 14914706983)) (node (lf 8177095005538440) (lf 24710766604) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773969) (lf 8389846321647658) (lf 62773969) (lf 62773969))) (node (node (lf 20574972553) (lf 6767377047903256) (lf 20574972553) (lf 20574972553)) (node (lf 5588619561984091158) (lf 15347303339044) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 54894281) (lf 8175437794537486) (lf 54894281) (lf 54894281)) (node (lf 67486401) (lf 7331293373167672) (lf 67486401) (lf 67486401))) (node (node (lf 30781297317) (lf 7261745772531742) (lf 30781297317) (lf 30781297317)) (node (lf 8809175004828826) (lf 11288257239048) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128735) (lf 6907841270010916) (lf 128735) (lf 128735)) (lf 202053))))) (node (node (node (node (node (lf 5637) (lf 216399) (lf 5637) (lf 5637)) (node (lf 15690632610948) (lf 8950870523287582) (lf 15690632610948) (lf 15690632610948)) (node (lf 16021037) (lf 12937530972168) (lf 16021037) (lf 16021037)) (node (lf 128715) (lf 9018903611069476) (lf 128715) (lf 128715))) (node (node (lf 20573393541) (lf 12530072972332) (lf 20573393541) (lf 20573393541)) (node (lf 5372023466279846922) (lf 14593002335278) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17331158577) (lf 7331836686534664) (lf 17331158577) (lf 17331158577)) (node (lf 60657319) (lf 8175028698899494) (lf 60657319) (lf 60657319))) (node (node (lf 4464141) (lf 6767375974161424) (lf 4464141) (lf 4464141)) (node (lf 25681548943) (lf 27699223616) (lf 25681548943) (lf 25681548943)) (node (lf 20748875) (lf 31165800460) (lf 20748875) (lf 20748875)) (node (lf 62247633) (lf 13080607614000) (lf 62247633) (lf 62247633))) (node (node (lf 29173822101) (lf 6767926803721240) (lf 29173822101) (lf 29173822101)) (node (lf 33200369331) (lf 14524548673572) (lf 33200369331) (lf 33200369331)) (node (lf 54893257) (lf 8175712672446478) (lf 54893257) (lf 54893257)) (node (lf 203659) (lf 6909218343910456) (lf 203659) (lf 203659)))) (node (node (node (lf 99979) (lf 201065) (lf 99979) (lf 99979)) (node (lf 24607805063) (lf 23397948456) (lf 24607805063) (lf 24607805063)) (node (lf 8740695599) (lf 5992631513925640) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 8175028430464036) (lf 65119) (lf 65119))) (node (node (lf 3938827) (lf 50415168) (lf 3938827) (lf 3938827)) (node (lf 8200149547) (lf 30110433326) (lf 8200149547) (lf 8200149547)) (node (lf 34410428600) (lf 16374323223564) (lf 34410428600) (lf 34410428600)) (node (lf 29152811) (lf 9020140830095398) (lf 29152811) (lf 29152811))) (node (node (lf 10884489737) (lf 7050087903559696) (lf 10884489737) (lf 10884489737)) (node (lf 8737021457) (lf 30118297676) (lf 8737021457) (lf 8737021457)) (node (lf 31863445189) (lf 16242520911884) (lf 31863445189) (lf 31863445189)) (node (lf 66973367) (lf 14318905096240) (lf 66973367) (lf 66973367))) (node (node (lf 49102491) (lf 27688737816) (lf 49102491) (lf 49102491)) (node (lf 8668436843023510) (lf 17622160179238) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 15147331855508) (lf 9018489146722324) (lf 15147331855508) (lf 15147331855508)) (node (lf 214297) (lf 9023579219876920) (lf 214297) (lf 214297)))) (node (node (node (lf 43330181) (lf 199555) (lf 43330181) (lf 43330181)) (node (lf 7661178377) (lf 26887622696) (lf 7661178377) (lf 7661178377)) (node (lf 25954186935) (lf 6626362533106696) (lf 25954186935) (lf 25954186935)) (node (lf 24340948616226) (lf 8316453114640420) (lf 24340948616226) (lf 24340948616226))) (node (node (lf 73231) (lf 6765864145661968) (lf 73231) (lf 73231)) (node (lf 14645746213) (lf 8952248134058038) (lf 14645746213) (lf 14645746213)) (node (lf 8036632260609156) (lf 13491046991884) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245581) (lf 16240641859626) (lf 62245581) (lf 62245581))) (node (node (lf 40184467) (lf 8951006083193872) (lf 40184467) (lf 40184467)) (node (lf 16655125669538) (lf 14525078206472) (lf 16655125669538) (lf 16655125669538)) (node (lf 28105870991) (lf 16248963387404) (lf 28105870991) (lf 28105870991)) (node (lf 13378873889699900) (lf 16386939738160) (lf 13378873889699900) (lf 13378873889699900))) (node (node (lf 15277104901262) (lf 6415534129699870) (lf 15277104901262) (lf 15277104901262)) (node (lf 25818393752) (lf 34415116336) (lf 25818393752) (lf 25818393752)) (node (lf 114375) (lf 8315763772384276) (lf 114375) (lf 114375)) (node (lf 197931) (lf 9023442317793340) (lf 197931) (lf 197931)))) (node (node (node (lf 52252295) (lf 42803216) (lf 52252295) (lf 52252295)) (node (lf 24874667657) (lf 25814925356) (lf 24874667657) (lf 24874667657)) (node (lf 25683648159) (lf 6697693350490120) (lf 25683648159) (lf 25683648159)) (node (lf 62245573) (lf 6485629070234662) (lf 62245573) (lf 62245573))) (node (node (lf 27829019279) (lf 6133644954980368) (lf 27829019279) (lf 27829019279)) (node (lf 8468586023) (lf 55669818) (lf 8468586023) (lf 8468586023)) (node (lf 28104298121) (lf 22829618188) (lf 28104298121) (lf 28104298121)) (node (lf 62770895) (lf 8175716430542890) (lf 62770895) (lf 62770895))) (node (node (lf 48049811) (lf 21246262296) (lf 48049811) (lf 48049811)) (node (lf 29205) (lf 28369254412) (lf 29205) (lf 29205)) (node (lf 13040392777) (lf 6626363338413070) (lf 13040392777) (lf 13040392777)) (node (lf 9024756340341950) (lf 8386961177345074) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 20003) (lf 7894102402167838) (lf 20003) (lf 20003)) (node (lf 25416263339) (lf 14526165583932) (lf 25416263339) (lf 25416263339)) (node (lf 15422343712920) (lf 6485353923890212) (lf 15422343712920) (lf 15422343712920)) (node (lf 210235) (lf 9023445002147920) (lf 210235) (lf 210235))))) (node (node (node (node (lf 4650039322884967428) (lf 218459) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 13838868007) (lf 15421658415134) (lf 13838868007) (lf 13838868007)) (node (lf 17070637) (lf 16236078438408) (lf 17070637) (lf 17070637)) (node (lf 113245) (lf 13078728564772) (lf 113245) (lf 113245))) (node (node (lf 27017941637) (lf 45172268) (lf 27017941637) (lf 27017941637)) (node (lf 31587130027) (lf 7190417102631982) (lf 31587130027) (lf 31587130027)) (node (lf 17331155505) (lf 8388192490790920) (lf 17331155505) (lf 17331155505)) (node (lf 48345959464) (lf 6697697377021990) (lf 48345959464) (lf 48345959464))) (node (node (lf 6581132809) (lf 8948807059921936) (lf 6581132809) (lf 6581132809)) (node (lf 32128196263) (lf 30115151936) (lf 32128196263) (lf 32128196263)) (node (lf 61710027) (lf 12668289180684) (lf 61710027) (lf 61710027)) (node (lf 32005804240) (lf 16379155080240) (lf 32005804240) (lf 32005804240))) (node (node (lf 14868143221908) (lf 25004373016) (lf 14868143221908) (lf 14868143221908)) (node (lf 33200369319) (lf 15352403632164) (lf 33200369319) (lf 33200369319)) (node (lf 59089609) (lf 9020275047824398) (lf 59089609) (lf 59089609)) (node (lf 201993) (lf 9020280684969016) (lf 201993) (lf 201993)))) (node (node (node (lf 68101) (lf 199021) (lf 68101) (lf 68101)) (node (lf 8104935923207842) (lf 8949360036965416) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062723119) (lf 6625950216243208) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 6627328363884580) (lf 130783) (lf 130783))) (node (node (lf 44899979) (lf 54101582) (lf 44899979) (lf 44899979)) (node (lf 6051088909) (lf 7894105623393334) (lf 6051088909) (lf 6051088909)) (node (lf 104131) (lf 19876816908) (lf 104131) (lf 104131)) (node (lf 62248619) (lf 8388196517322790) (lf 62248619) (lf 62248619))) (node (node (lf 27955371144) (lf 25807585296) (lf 27955371144) (lf 27955371144)) (node (lf 5478632320136138768) (lf 55680078) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8318658068976836) (lf 14318905096204) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65147) (lf 17617452562480) (lf 65147) (lf 65147))) (node (node (lf 58030741) (lf 34131213336) (lf 58030741) (lf 58030741)) (node (lf 14970393) (lf 14524550246442) (lf 14970393) (lf 14970393)) (node (lf 61017) (lf 6274520420209684) (lf 61017) (lf 61017)) (node (lf 217375) (lf 7331843665856572) (lf 217375) (lf 217375)))) (node (node (node (lf 69127) (lf 213919) (lf 69127) (lf 69127)) (node (lf 6587435529) (lf 27424495656) (lf 6587435529) (lf 6587435529)) (node (lf 25954184879) (lf 12662652035080) (lf 25954184879) (lf 25954184879)) (node (lf 117443) (lf 8386959298296868) (lf 117443) (lf 117443))) (node (node (lf 10615537167) (lf 7891764060893200) (lf 10615537167) (lf 10615537167)) (node (lf 31855040165) (lf 14594347663418) (lf 31855040165) (lf 31855040165)) (node (lf 60658375) (lf 16377276024844) (lf 60658375) (lf 60658375)) (node (lf 122479) (lf 8175029235770410) (lf 122479) (lf 122479))) (node (node (lf 55915157) (lf 34129116176) (lf 55915157) (lf 55915157)) (node (lf 16020019) (lf 15971274248200) (lf 16020019) (lf 16020019)) (node (lf 8389164252632262) (lf 17624163474444) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6886012574028577854) (lf 6697698987634738) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 7824008685366414) (lf 7893277768440862) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 95803) (lf 14526162962482) (lf 95803) (lf 95803)) (node (lf 126615) (lf 7331013663420436) (lf 126615) (lf 126615)) (node (lf 208171) (lf 9020693807138878) (lf 208171) (lf 208171)))) (node (node (node (lf 9804456457) (lf 13423423281176) (lf 9804456457) (lf 9804456457)) (node (lf 31321313957) (lf 7895066353897516) (lf 31321313957) (lf 31321313957)) (node (lf 6768549873409182) (lf 8316174478635016) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 118375) (lf 8315216432485414) (lf 118375) (lf 118375))) (node (node (lf 23529856647) (lf 7189176125509648) (lf 23529856647) (lf 23529856647)) (node (lf 14914708015) (lf 7191381591232576) (lf 14914708015) (lf 14914708015)) (node (lf 29178038921) (lf 13079533868044) (lf 29178038921) (lf 29178038921)) (node (lf 62758575) (lf 8316591358901290) (lf 62758575) (lf 62758575))) (node (node (lf 6414433838244998) (lf 22588444696) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 18965) (lf 14522665423892) (lf 18965) (lf 18965)) (node (lf 11827525788405776) (lf 14312731074574) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 131713) (lf 9021516830253106) (lf 131713) (lf 131713))) (node (node (lf 85667) (lf 7190827272011806) (lf 85667) (lf 85667)) (node (lf 25684698795) (lf 17617452574268) (lf 25684698795) (lf 25684698795)) (node (lf 6237280849675981850) (lf 8314941286140964) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 209815)))) (node (node (node (node (lf 83589) (lf 215393) (lf 83589) (lf 83589)) (node (lf 5299825683971458054) (lf 34132786206) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 49641133) (lf 7328125834763272) (lf 49641133) (lf 49641133)) (node (lf 59095765) (lf 16239836553252) (lf 59095765) (lf 59095765))) (node (node (lf 27022144137) (lf 13424771230766) (lf 27022144137) (lf 27022144137)) (node (lf 31590276779) (lf 25010140206) (lf 31590276779) (lf 31590276779)) (node (lf 25954187961) (lf 11426502024204) (lf 25954187961) (lf 25954187961)) (node (lf 61197993) (lf 8386547249868838) (lf 61197993) (lf 61197993))) (node (node (lf 4463113) (lf 7893825645210640) (lf 4463113) (lf 4463113)) (node (lf 16378768215182) (lf 27432884296) (lf 16378768215182) (lf 16378768215182)) (node (lf 105037) (lf 15966836646924) (lf 105037) (lf 105037)) (node (lf 64874163) (lf 13493731356720) (lf 64874163) (lf 64874163))) (node (node (lf 15482395) (lf 14594338750488) (lf 15482395) (lf 15482395)) (node (lf 24608853655) (lf 16247770109988) (lf 24608853655) (lf 24608853655)) (node (lf 7895689420968080) (lf 5992633124538388) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 198925) (lf 9020693001832504) (lf 198925) (lf 198925)))) (node (node (node (lf 9705989) (lf 197999) (lf 9705989) (lf 9705989)) (node (lf 86569) (lf 7050091124785192) (lf 86569) (lf 86569)) (node (lf 17062196791) (lf 9018487536109576) (lf 17062196791) (lf 17062196791)) (node (lf 6345578553394901072) (lf 8175440747327524) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 13904191757451) (lf 58803808) (lf 13904191757451) (lf 13904191757451)) (node (lf 14641550861) (lf 7894517940256822) (lf 14641550861) (lf 14641550861)) (node (lf 22275329131524) (lf 17612083832844) (lf 22275329131524) (lf 22275329131524)) (node (lf 65918635) (lf 9023439365003302) (lf 65918635) (lf 65918635))) (node (node (lf 13380115) (lf 7895062595801104) (lf 13380115) (lf 13380115)) (node (lf 10700453750263824) (lf 66693246) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 16247378252996) (lf 17617452562444) (lf 16247378252996) (lf 16247378252996)) (node (lf 66975467) (lf 17618526308400) (lf 66975467) (lf 66975467))) (node (node (lf 57768090) (lf 7048440515153950) (lf 57768090) (lf 57768090)) (node (lf 14963225) (lf 15971283161130) (lf 14963225) (lf 14963225)) (node (lf 111315) (lf 12251944214548) (lf 111315) (lf 111315)) (node (lf 202021) (lf 9020693538703420) (lf 202021) (lf 202021)))) (node (node (node (lf 37556871) (lf 213375) (lf 37556871) (lf 37556871)) (node (lf 14103628297) (lf 30108860456) (lf 14103628297) (lf 14103628297)) (node (lf 34276212399) (lf 15961199501320) (lf 34276212399) (lf 34276212399)) (node (lf 124651) (lf 8388196248887332) (lf 124651) (lf 124651))) (node (node (lf 21378702987) (lf 6555170228419600) (lf 21378702987) (lf 21378702987)) (node (lf 31720821924) (lf 7895068232945722) (lf 31720821924) (lf 31720821924)) (node (lf 60657287) (lf 12254360128524) (lf 60657287) (lf 60657287)) (node (lf 12886153764588590) (lf 6697697913892906) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 8139287) (lf 6414433812757528) (lf 8139287) (lf 8139287)) (node (lf 16016917) (lf 29973563404) (lf 16016917) (lf 16016917)) (node (lf 8389164117101710) (lf 6274107298039822) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34560931575) (lf 8316180115779634) (lf 34560931575) (lf 34560931575))) (node (node (lf 17055249) (lf 6767927609027614) (lf 17055249) (lf 17055249)) (node (lf 8471209515) (lf 16246163167282) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 9020138414176276) (lf 25473561) (lf 25473561)) (node (lf 207153) (lf 9023442586228798) (lf 207153) (lf 207153)))) (node (node (node (lf 4758337232222555140) (lf 42807320) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15967659052196) (lf 7895478670761004) (lf 15967659052196) (lf 15967659052196)) (node (lf 8950050333482142) (lf 8175711867140104) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62771943) (lf 12941557522470) (lf 62771943) (lf 62771943))) (node (node (lf 6132957785691270) (lf 6133919832889360) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14910510631) (lf 26893914176) (lf 14910510631) (lf 14910510631)) (node (lf 31329718921) (lf 16240641856524) (lf 31329718921) (lf 31329718921)) (node (lf 8953285932850350) (lf 8177090820087850) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14955029) (lf 8948670694709272) (lf 14955029) (lf 14955029)) (node (lf 8470160935) (lf 17622155460628) (lf 8470160935) (lf 8470160935)) (node (lf 54894285) (lf 8386131711779854) (lf 54894285) (lf 54894285)) (node (lf 67501793) (lf 9023578414570546) (lf 67501793) (lf 67501793))) (node (node (lf 11817509) (lf 25811255326) (lf 11817509) (lf 11817509)) (node (lf 6697975103968410) (lf 17622166470718) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128733) (lf 6485628801799204) (lf 128733) (lf 128733)) (lf 222127)))) (node (node (node (node (lf 83591) (lf 200035) (lf 83591) (lf 83591)) (node (lf 31050257063) (lf 6556272961281064) (lf 31050257063) (lf 31050257063)) (node (lf 8740697655) (lf 7328538151626760) (lf 8740697655) (lf 8740697655)) (node (lf 113365) (lf 6626916047021092) (lf 113365) (lf 113365))) (node (node (lf 7048439726935172) (lf 47793718) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8245948021818506) (lf 7894516866514990) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25953925304) (lf 12938336279564) (lf 25953925304) (lf 25953925304)) (node (lf 16042568028328) (lf 7331290957248550) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21242381) (lf 7260781820802064) (lf 21242381) (lf 21242381)) (node (lf 8737021485) (lf 8952250549977160) (lf 8737021485) (lf 8737021485)) (node (lf 14651005453) (lf 12943973445644) (lf 14651005453) (lf 14651005453)) (node (lf 33353271) (lf 16379960389680) (lf 33353271) (lf 33353271))) (node (node (lf 79499) (lf 7895063669542936) (lf 79499) (lf 79499)) (node (lf 8668436978558118) (lf 14522670142502) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 108179) (lf 6625951826855956) (lf 108179) (lf 108179)) (node (lf 208141) (lf 8389848200695864) (lf 208141) (lf 208141)))) (node (node (node (lf 18106885) (lf 209263) (lf 18106885) (lf 18106885)) (node (lf 14103629349) (lf 25813876776) (lf 14103629349) (lf 14103629349)) (node (lf 8470158879) (lf 7329775102217224) (lf 8470158879) (lf 8470158879)) (node (lf 17622443342040) (lf 6697971986495524) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 4830535838627795972) (lf 5921439209238544) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8200149517) (lf 7895342573983798) (lf 8200149517) (lf 8200149517)) (node (lf 30789700229) (lf 12254091692044) (lf 30789700229) (lf 30789700229)) (node (lf 28613165) (lf 13079533871146) (lf 28613165) (lf 28613165))) (node (node (lf 47001235) (lf 27418204176) (lf 47001235) (lf 47001235)) (node (lf 25146779283) (lf 15346490689544) (lf 25146779283) (lf 25146779283)) (node (lf 6020685853485732934) (lf 17618526308364) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17488499299514) (lf 17620136927280) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 16530959) (lf 22590017566) (lf 16530959) (lf 16530959)) (node (lf 24878338713) (lf 28368203824) (lf 24878338713) (lf 24878338713)) (node (lf 111255) (lf 6486176410133524) (lf 111255) (lf 111255)) (node (lf 200999) (lf 8319479992864828) (lf 200999) (lf 200999)))) (node (node (node (lf 39657095) (lf 221567) (lf 39657095) (lf 39657095)) (node (lf 14107824649) (lf 7259960945171500) (lf 14107824649) (lf 14107824649)) (node (lf 34275686071) (lf 6697281033626632) (lf 34275686071) (lf 34275686071)) (node (lf 8530729332999330) (lf 9023439096567844) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23526186631) (lf 7258857675439120) (lf 23526186631) (lf 23526186631)) (node (lf 6589011495) (lf 8950874281383994) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 15965226028044) (lf 10890807817) (lf 10890807817)) (node (lf 66969323) (lf 9019866489057322) (lf 66969323) (lf 66969323))) (node (node (lf 41759383) (lf 7188490004479000) (lf 41759383) (lf 41759383)) (node (lf 26133) (lf 58482700) (lf 26133) (lf 26133)) (node (lf 10892384785) (lf 6485350971100174) (lf 10892384785) (lf 10892384785)) (node (lf 34560925375) (lf 7331292567861298) (lf 34560925375) (lf 34560925375))) (node (node (lf 25440785) (lf 6768202486936606) (lf 25440785) (lf 25440785)) (node (lf 5660817894048289818) (lf 15972897443896) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 9023436949084180) (lf 56994457) (lf 56994457)) (node (lf 214327) (lf 9023443391535172) (lf 214327) (lf 214327)))) (node (node (node (lf 22720877191) (lf 51199006) (lf 22720877191) (lf 22720877191)) (node (lf 87595) (lf 6556823522405422) (lf 87595) (lf 87595)) (node (lf 17071677) (lf 6909211901459464) (lf 17071677) (lf 17071677)) (node (lf 64872167) (lf 17614499766310) (lf 64872167) (lf 64872167))) (node (node (lf 7259959083474566) (lf 7189451003418640) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14910508559) (lf 27430787136) (lf 14910508559) (lf 14910508559)) (node (lf 8177644761352328) (lf 25248686092) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 67493609) (lf 9023165023965226) (lf 67493609) (lf 67493609))) (node (node (lf 24870465173) (lf 7189589516114968) (lf 24870465173) (lf 24870465173)) (node (lf 5588619561984085014) (lf 28362956836) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59089615) (lf 8316175283941390) (lf 59089615) (lf 59089615)) (node (lf 34560655552) (lf 8175718309591096) (lf 34560655552) (lf 34560655552))) (node (node (lf 30780246661) (lf 7895064474849310) (lf 30780246661) (lf 30780246661)) (node (lf 8809037429298330) (lf 11425696716808) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114331) (lf 7330053738222628) (lf 114331) (lf 114331)) (lf 206149))))) (node (node (node (node (node (lf 5639) (lf 201041) (lf 5639) (lf 5639)) (node (lf 15691169481860) (lf 7895476791712798) (lf 15691169481860) (lf 15691169481860)) (node (lf 31291) (lf 13074970449928) (lf 31291) (lf 31291)) (node (lf 104091) (lf 12254091698212) (lf 104091) (lf 104091))) (node (node (lf 22720877189) (lf 12804950881324) (lf 22720877189) (lf 22720877189)) (node (lf 5372024290913567754) (lf 7893829671742510) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17070649) (lf 9020686559381512) (lf 17070649) (lf 17070649)) (node (lf 8671741968485542) (lf 8386134933005350) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 6581132813) (lf 7189588442373136) (lf 6581132813) (lf 6581132813)) (node (lf 32128196267) (lf 8951012525644864) (lf 32128196267) (lf 32128196267)) (node (lf 54368971) (lf 31703719948) (lf 54368971) (lf 54368971)) (node (lf 67492561) (lf 14317562913840) (lf 67492561) (lf 67492561))) (node (node (lf 29173822089) (lf 7893826718952472) (lf 29173822089) (lf 29173822089)) (node (lf 25684176551) (lf 15349182394404) (lf 25684176551) (lf 25684176551)) (node (lf 59089613) (lf 8316450161850382) (lf 59089613) (lf 59089613)) (node (lf 209815) (lf 7331430812122168) (lf 209815) (lf 209815)))) (node (node (node (lf 83603) (lf 202089) (lf 83603) (lf 83603)) (node (lf 31052357287) (lf 8948810281147432) (lf 31052357287) (lf 31052357287)) (node (lf 8740695583) (lf 11288260397064) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 8315765919867940) (lf 48671) (lf 48671))) (node (node (lf 11278859) (lf 51216448) (lf 11278859) (lf 11278859)) (node (lf 6588487181) (lf 8952247060316206) (lf 6588487181) (lf 6588487181)) (node (lf 35395) (lf 17611278523404) (lf 35395) (lf 35395)) (node (lf 62773995) (lf 9020278269049894) (lf 62773995) (lf 62773995))) (node (node (lf 21258769) (lf 7190825392963600) (lf 21258769) (lf 21258769)) (node (lf 6588486161) (lf 8952251086848076) (lf 6588486161) (lf 6588486161)) (node (lf 31864494789) (lf 16379960389644) (lf 31864494789) (lf 31864494789)) (node (lf 64868023) (lf 15968178829360) (lf 64868023) (lf 64868023))) (node (node (lf 49100435) (lf 55652376) (lf 49100435) (lf 49100435)) (node (lf 94777) (lf 28364529706) (lf 94777) (lf 94777)) (node (lf 14872050501780) (lf 6274245542300692) (lf 14872050501780) (lf 14872050501780)) (node (lf 218393) (lf 8316593774820412) (lf 218393) (lf 218393)))) (node (node (node (lf 51718789) (lf 201607) (lf 51718789) (lf 51718789)) (node (lf 14107824679) (lf 8950596987555880) (lf 14107824679) (lf 14107824679)) (node (lf 25954186927) (lf 7330049980126216) (lf 25954186927) (lf 25954186927)) (node (lf 118501) (lf 8386821859342372) (lf 118501) (lf 118501))) (node (node (lf 6316368399) (lf 7047339124469776) (lf 6316368399) (lf 6316368399)) (node (lf 14641547789) (lf 34139077686) (lf 14641547789) (lf 14641547789)) (node (lf 8036632797480068) (lf 14315683858444) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245549) (lf 17615036637226) (lf 62245549) (lf 62245549))) (node (node (lf 28628560531) (lf 55648272) (lf 28628560531) (lf 28628560531)) (node (lf 16654588003474) (lf 14526151952392) (lf 16654588003474) (lf 16654588003474)) (node (lf 32132931215) (lf 17623358165004) (lf 32132931215) (lf 32132931215)) (node (lf 130687) (lf 17623895038000) (lf 130687) (lf 130687))) (node (node (lf 15281266963606) (lf 6556271619103774) (lf 15281266963606) (lf 15281266963606)) (node (lf 24878076056) (lf 34418262064) (lf 24878076056) (lf 24878076056)) (node (lf 114327) (lf 9019451219403796) (lf 114327) (lf 114327)) (node (lf 199979) (lf 9023579756747836) (lf 199979) (lf 199979)))) (node (node (node (lf 6977933276680327) (lf 37783056) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31321313959) (lf 7191378906877996) (lf 31321313959) (lf 31321313959)) (node (lf 34275684015) (lf 6908799584595976) (lf 34275684015) (lf 34275684015)) (node (lf 62245541) (lf 6626366559638566) (lf 62245541) (lf 62245541))) (node (node (lf 23529856651) (lf 6415119933788176) (lf 23529856651) (lf 23529856651)) (node (lf 6589009423) (lf 30113579066) (lf 6589009423) (lf 6589009423)) (node (lf 31325523593) (lf 12254897001484) (lf 31325523593) (lf 31325523593)) (node (lf 62770863) (lf 8316453919946794) (lf 62770863) (lf 62770863))) (node (node (lf 41758343) (lf 6133646028722200) (lf 41758343) (lf 41758343)) (node (lf 16009749) (lf 34418262028) (lf 16009749) (lf 16009749)) (node (lf 10891858449) (lf 12663457341454) (lf 10891858449) (lf 10891858449)) (node (lf 9024756338244798) (lf 9020279879662642) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 22051) (lf 25005945886) (lf 22051) (lf 22051)) (node (lf 33738290867) (lf 15971287879740) (lf 33738290867) (lf 33738290867)) (node (lf 47643) (lf 6626091413294116) (lf 47643) (lf 47643)) (node (lf 212283) (lf 9023448223373416) (lf 212283) (lf 212283))))) (node (node (node (node (lf 69253) (lf 207763) (lf 69253) (lf 69253)) (node (lf 5298136284355380230) (lf 55655454) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31277) (lf 17610473216008) (lf 31277) (lf 31277)) (node (lf 25475661) (lf 13491046998052) (lf 25475661) (lf 25475661))) (node (node (lf 22722978441) (lf 51206188) (lf 22722978441) (lf 22722978441)) (node (lf 25144153739) (lf 7260785847333934) (lf 25144153739) (lf 25144153739)) (node (lf 33849913) (lf 9023435338471432) (lf 33849913) (lf 33849913)) (node (lf 24753131261992) (lf 6908803611127846) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 10876100105) (lf 6767925729979408) (lf 10876100105) (lf 10876100105)) (node (lf 32123997839) (lf 8952249476235328) (lf 32123997839) (lf 32123997839)) (node (lf 54367883) (lf 12943168136204) (lf 54367883) (lf 54367883)) (node (lf 34422249680) (lf 17616110380080) (lf 34422249680) (lf 34422249680))) (node (node (lf 14868143221896) (lf 7050088977301528) (lf 14868143221896) (lf 14868143221896)) (node (lf 25683650215) (lf 15971281588260) (lf 25683650215) (lf 25683650215)) (node (lf 30253879953) (lf 9020687364687886) (lf 30253879953) (lf 30253879953)) (node (lf 204041) (lf 7331843128985656) (lf 204041) (lf 204041)))) (node (node (node (lf 3412485) (lf 203117) (lf 3412485) (lf 3412485)) (node (lf 8104385361822854) (lf 6768203829113896) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723103) (lf 7329637663262728) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 6697697108586532) (lf 114335) (lf 114335))) (node (node (lf 53288587) (lf 108707) (lf 53288587) (lf 53288587)) (node (lf 14641550885) (lf 25012237366) (lf 14641550885) (lf 14641550885)) (node (lf 100933) (lf 12251944200204) (lf 100933) (lf 100933)) (node (lf 65920747) (lf 9021515219640358) (lf 65920747) (lf 65920747))) (node (node (lf 54600334) (lf 8950044010512400) (lf 54600334) (lf 54600334)) (node (lf 10700453750265896) (lf 30118821966) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 15146256012484) (lf 15968178829324) (lf 15146256012484) (lf 15146256012484)) (node (lf 63035) (lf 16243326221360) (lf 63035) (lf 63035))) (node (node (lf 49362068) (lf 6133646834028574) (lf 49362068) (lf 49362068)) (node (lf 8739122713) (lf 14525355555882) (lf 8739122713) (lf 8739122713)) (node (lf 42567) (lf 6485626654315540) (lf 42567) (lf 42567)) (node (lf 218399) (lf 8176268602279996) (lf 218399) (lf 218399)))) (node (node (node (lf 3936775) (lf 219517) (lf 3936775) (lf 3936775)) (node (lf 14105727525) (lf 27692932136) (lf 14105727525) (lf 14105727525)) (node (lf 25954184863) (lf 12937530990600) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 9020278000614436) (lf 120551) (lf 120551))) (node (node (lf 4865508142411944966) (lf 20438855696) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31859235499) (lf 7894518477127738) (lf 31859235499) (lf 31859235499)) (node (lf 52792967) (lf 17614231324684) (lf 52792967) (lf 52792967)) (node (lf 17074804303) (lf 8315766725174314) (lf 17074804303) (lf 17074804303))) (node (node (lf 28628560517) (lf 5921852599843864) (lf 28628560517) (lf 28628560517)) (node (lf 14968357) (lf 15972884860936) (lf 14968357) (lf 14968357)) (node (lf 7825252091006094) (lf 6624851509913614) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6886012574026480702) (lf 6908805221740594) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 8139281) (lf 23395327006) (lf 8139281) (lf 8139281)) (node (lf 8471737907) (lf 14527773581362) (lf 8471737907) (lf 8471737907)) (node (lf 8670640303869078) (lf 8316176089247764) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 198961) (lf 8177093504442430) (lf 198961) (lf 198961)))) (node (node (node (lf 9808650761) (lf 11979106311192) (lf 9808650761) (lf 9808650761)) (node (lf 31317117577) (lf 7262022529488940) (lf 31317117577) (lf 31317117577)) (node (lf 8950050334534830) (lf 9019861925654536) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 29151847) (lf 9018903879504934) (lf 29151847) (lf 29151847))) (node (node (lf 27824823943) (lf 7892863572529168) (lf 27824823943) (lf 27824823943)) (node (lf 14911036943) (lf 7261750335934528) (lf 14911036943) (lf 14911036943)) (node (lf 31325522569) (lf 13491852301324) (lf 31325522569) (lf 31325522569)) (node (lf 34288293551) (lf 9020278805920810) (lf 34288293551) (lf 34288293551))) (node (node (lf 78361) (lf 8948395816800280) (lf 78361) (lf 78361)) (node (lf 93751) (lf 28358762516) (lf 93751) (lf 93751)) (node (lf 11828556983736336) (lf 16236883763214) (lf 11828556983736336) (lf 11828556983736336)) (node (lf 33881697) (lf 8389847395389490) (lf 33881697) (lf 33881697))) (node (node (lf 87715) (lf 7261196016713758) (lf 87715) (lf 87715)) (node (lf 25684694683) (lf 17620555333692) (lf 25684694683) (lf 25684694683)) (node (lf 114397) (lf 9018628733160484) (lf 114397) (lf 114397)) (lf 211265)))) (node (node (node (node (lf 99973) (lf 218465) (lf 99973) (lf 99973)) (node (lf 5299825684776764422) (lf 7189454224644136) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50690733) (lf 9016975707610120) (lf 50690733) (lf 50690733)) (node (lf 59095757) (lf 16377276031012) (lf 59095757) (lf 59095757))) (node (node (lf 5921439234722948) (lf 12805219316782) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6556273527833738) (lf 8949635720180782) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34544647869) (lf 19071507468) (lf 34544647869) (lf 34544647869)) (node (lf 61197001) (lf 9019865952186406) (lf 61197001) (lf 61197001))) (node (node (lf 6581131785) (lf 24465402896) (lf 6581131785) (lf 6581131785)) (node (lf 16380782793870) (lf 7895482428857416) (lf 16380782793870) (lf 16380782793870)) (node (lf 14649955853) (lf 16241715602444) (lf 14649955853) (lf 14649955853)) (node (lf 65922739) (lf 14318368223280) (lf 65922739) (lf 65922739))) (node (node (lf 15480331) (lf 7894513913724952) (lf 15480331) (lf 15480331)) (node (lf 25683644055) (lf 16383598451748) (lf 25683644055) (lf 25683644055)) (node (lf 109267) (lf 11289871009812) (lf 109267) (lf 109267)) (node (lf 199949) (lf 8177092699136056) (lf 199949) (lf 199949)))) (node (node (node (lf 18094597) (lf 201071) (lf 18094597) (lf 18094597)) (node (lf 6587436581) (lf 7190828614189096) (lf 6587436581) (lf 6587436581)) (node (lf 8471207455) (lf 11425699351560) (lf 8471207455) (lf 8471207455)) (node (lf 34553049809) (lf 8316178236731428) (lf 34553049809) (lf 34553049809))) (node (node (lf 10346570253) (lf 58820192) (lf 10346570253) (lf 10346570253)) (node (lf 8200149541) (lf 25817546806) (lf 8200149541) (lf 8200149541)) (node (lf 28642218693) (lf 11429454825484) (lf 28642218693) (lf 28642218693)) (node (lf 61707947) (lf 12254897004586) (lf 61707947) (lf 61707947))) (node (node (lf 39660179) (lf 26881331216) (lf 39660179) (lf 39660179)) (node (lf 10700453749739536) (lf 34150087776) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 16247379040964) (lf 16243326221324) (lf 16247379040964) (lf 16247379040964)) (node (lf 66975419) (lf 15970863194160) (lf 66975419) (lf 66975419))) (node (node (lf 29577262228) (lf 7189178004557854) (lf 29577262228) (lf 29577262228)) (node (lf 10981929802813464) (lf 16246161070122) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 114393) (lf 12664262647828) (lf 114393) (lf 114393)) (node (lf 207141) (lf 8177093236006972) (lf 207141) (lf 207141)))) (node (node (node (lf 39654023) (lf 215423) (lf 39654023) (lf 39654023)) (node (lf 7663276553) (lf 34135407656) (lf 7663276553) (lf 7663276553)) (node (lf 34276212383) (lf 16236078456840) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 9021514951204900) (lf 120515) (lf 120515))) (node (node (lf 23526186635) (lf 6766276462525456) (lf 23526186635) (lf 23526186635)) (node (lf 31724755626) (lf 26892341306) (lf 31724755626) (lf 31724755626)) (node (lf 8106588688450694) (lf 12666678561804) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12885122300288046) (lf 6908804147998762) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14430743) (lf 6555171302161432) (lf 14430743) (lf 14430743)) (node (lf 31283) (lf 28364526604) (lf 31283) (lf 31283)) (node (lf 107089) (lf 6485213532145678) (lf 107089) (lf 107089)) (node (lf 34560931567) (lf 9019867562799154) (lf 34560931567) (lf 34560931567))) (node (node (lf 25443857) (lf 7893827524258846) (lf 25443857) (lf 25443857)) (node (lf 5658706694147429402) (lf 17620552712242) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23368217) (lf 9020275853130772) (lf 23368217) (lf 23368217)) (node (lf 208177) (lf 9023580025183294) (lf 208177) (lf 208177)))) (node (node (node (lf 4758337233298133510) (lf 39880216) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15965644998792) (lf 55662636) (lf 15965644998792) (lf 15965644998792)) (node (lf 8949980942916766) (lf 8316449356544008) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 64869095) (lf 14315952300070) (lf 64869095) (lf 64869095))) (node (node (lf 7258857692533894) (lf 6415394811697168) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14914706987) (lf 8950600208781376) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701663940) (lf 17615036634124) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62773993) (lf 9021515756511274) (lf 62773993) (lf 62773993))) (node (node (lf 14955017) (lf 6415533324393496) (lf 14955017) (lf 14955017)) (node (lf 5586648824694721558) (lf 15346766466084) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 28105874065) (lf 9019450414097422) (lf 28105874065) (lf 28105874065)) (node (lf 67501761) (lf 6697974670850104) (lf 67501761) (lf 67501761))) (node (node (lf 10276865685341188) (lf 8950045889560606) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8809175004832938) (lf 9776422983688) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113307) (lf 6626366291203108) (lf 113307) (lf 113307)) (lf 198981)))) (node (node (node (node (lf 99975) (lf 202083) (lf 99975) (lf 99975)) (node (lf 24606232199) (lf 6767379195386920) (lf 24606232199) (lf 24606232199)) (node (lf 8740697647) (lf 8313700577454088) (lf 8740697647) (lf 8740697647)) (node (lf 113357) (lf 6697284791723044) (lf 113357) (lf 113357))) (node (node (lf 7048439728771718) (lf 51211318) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948290253962) (lf 25815449646) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 17618139969720) (lf 13075775757324) (lf 17618139969720) (lf 17618139969720)) (node (lf 120427) (lf 8175715893671974) (lf 120427) (lf 120427))) (node (node (lf 10884489741) (lf 7894100523119632) (lf 10884489741) (lf 10884489741)) (node (lf 6589012497) (lf 7895482965728332) (lf 6589012497) (lf 6589012497)) (node (lf 14649952781) (lf 13081412923404) (lf 14649952781) (lf 14649952781)) (node (lf 66973427) (lf 17616915689520) (lf 66973427) (lf 66973427))) (node (node (lf 95899) (lf 26883428376) (lf 95899) (lf 95899)) (node (lf 8668436978558102) (lf 29974093862) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 29181184661) (lf 6696320571557908) (lf 29181184661) (lf 29181184661)) (node (lf 197903) (lf 9023166903013432) (lf 197903) (lf 197903)))) (node (node (node (lf 39129733) (lf 218023) (lf 39129733) (lf 39129733)) (node (lf 7663276583) (lf 8950047231737896) (lf 7663276583) (lf 7663276583)) (node (lf 17062194735) (lf 8174200038640648) (lf 17062194735) (lf 17062194735)) (node (lf 17622443342032) (lf 6909078220601380) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 9434640309819914) (lf 6062176698642448) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14645748269) (lf 7895480012938294) (lf 14645748269) (lf 14645748269)) (node (lf 8036632798268098) (lf 12666410125324) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 25028547090476) (lf 13491852304426) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 47003283) (lf 8950868644239376) (lf 47003283) (lf 47003283)) (node (lf 32664022707) (lf 14522662278152) (lf 32664022707) (lf 32664022707)) (node (lf 6020121941324106766) (lf 15970863194124) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66157) (lf 16248963387440) (lf 66157) (lf 66157))) (node (node (lf 5155429569463331854) (lf 8948396622106654) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25952604825) (lf 29978816560) (lf 25952604825) (lf 25952604825)) (node (lf 108231) (lf 6626913899537428) (lf 108231) (lf 108231)) (node (lf 202023) (lf 8389848737566780) (lf 202023) (lf 202023)))) (node (node (node (lf 43851399) (lf 13420736819216) (lf 43851399) (lf 43851399)) (node (lf 24874667685) (lf 23398997036) (lf 24874667685) (lf 24874667685)) (node (lf 25684696735) (lf 7330599735944200) (lf 25684696735) (lf 25684696735)) (node (lf 62247653) (lf 9023576535522340) (lf 62247653) (lf 62247653))) (node (node (lf 27821153927) (lf 7892176377756688) (lf 27821153927) (lf 27821153927)) (node (lf 8468586027) (lf 7895480549809210) (lf 8468586027) (lf 8468586027)) (node (lf 14112033289) (lf 16240104983564) (lf 14112033289) (lf 14112033289)) (node (lf 62772943) (lf 6697972791801898) (lf 62772943) (lf 62772943))) (node (node (lf 40185479) (lf 7258858749180952) (lf 40185479) (lf 40185479)) (node (lf 31289) (lf 28366627852) (lf 31289) (lf 31289)) (node (lf 13040393801) (lf 6626088460504078) (lf 13040393801) (lf 13040393801)) (node (lf 34291441343) (lf 8175717504284722) (lf 34291441343) (lf 34291441343))) (node (node (lf 25461273) (lf 7190414955148318) (lf 25461273) (lf 25461273)) (node (lf 25685227187) (lf 16246164740152) (lf 25685227187) (lf 25685227187)) (node (lf 59093705) (lf 5992772710976548) (lf 59093705) (lf 59093705)) (node (lf 219447) (lf 9023580830489668) (lf 219447) (lf 219447)))) (node (node (node (lf 22722974343) (lf 44123688) (lf 22722974343) (lf 22722974343)) (node (lf 7931189803) (lf 6767929756511278) (lf 7931189803) (lf 7931189803)) (node (lf 8740696625) (lf 7331424369671176) (lf 8740696625) (lf 8740696625)) (node (lf 62770887) (lf 6486178826052646) (lf 62770887) (lf 62770887))) (node (node (lf 7259959083209862) (lf 7259819748120592) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25681548967) (lf 8950875086690368) (lf 25681548967) (lf 25681548967)) (node (lf 8177645701663880) (lf 25517645836) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62771921) (lf 9023439901874218) (lf 62771921) (lf 62771921))) (node (node (lf 24870465161) (lf 14591922822168) (lf 24870465161) (lf 24870465161)) (node (lf 25684176563) (lf 29973569572) (lf 25684176563) (lf 25684176563)) (node (lf 30253883025) (lf 9019862730960910) (lf 30253883025) (lf 30253883025)) (node (lf 199555) (lf 8316455798995000) (lf 199555) (lf 199555))) (node (node (lf 11842341913732) (lf 7262020650440734) (lf 11842341913732) (lf 11842341913732)) (node (lf 8809174868251802) (lf 11700575672328) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108235) (lf 8174478674646052) (lf 108235) (lf 108235)) (lf 209221))))) (node (node (node (node (node (lf 34311) (lf 206161) (lf 34311) (lf 34311)) (node (lf 85543) (lf 27690310686) (lf 85543) (lf 85543)) (node (lf 16021037) (lf 14311925749768) (lf 16021037) (lf 16021037)) (node (lf 128667) (lf 12666410131492) (lf 128667) (lf 128667))) (node (node (lf 27015844485) (lf 14041878648867) (lf 27015844485) (lf 27015844485)) (node (lf 25144679083) (lf 8949360842271790) (lf 25144679083) (lf 25144679083)) (node (lf 17070641) (lf 8177086256685064) (lf 17070641) (lf 17070641)) (node (lf 119401) (lf 9019453635322918) (lf 119401) (lf 119401))) (node (node (lf 10876100109) (lf 7893275889392656) (lf 10876100109) (lf 10876100109)) (node (lf 32123999887) (lf 15421667328064) (lf 32123999887) (lf 32123999887)) (node (lf 61709003) (lf 31972679692) (lf 61709003) (lf 61709003)) (node (lf 67490513) (lf 15966836646960) (lf 67490513) (lf 67490513))) (node (node (lf 12664958429320) (lf 24467500056) (lf 12664958429320) (lf 12664958429320)) (node (lf 33201943223) (lf 15349987703844) (lf 33201943223) (lf 33201943223)) (node (lf 30253882001) (lf 8386818906552334) (lf 30253882001) (lf 30253882001)) (node (lf 198921) (lf 8175855748545592) (lf 198921) (lf 198921)))) (node (node (node (lf 99987) (lf 207209) (lf 99987) (lf 99987)) (node (lf 31052353159) (lf 6556822717099048) (lf 31052353159) (lf 31052353159)) (node (lf 17062723127) (lf 6274106492733448) (lf 17062723127) (lf 17062723127)) (node (lf 115423) (lf 8386134664569892) (lf 115423) (lf 115423))) (node (node (lf 11279883) (lf 52528712) (lf 11279883) (lf 11279883)) (node (lf 14642600491) (lf 34136980526) (lf 14642600491) (lf 14642600491)) (node (lf 101059) (lf 11289867855884) (lf 101059) (lf 101059)) (node (lf 65919723) (lf 9020690585913382) (lf 65919723) (lf 65919723))) (node (node (lf 28089589385) (lf 7261194137665552) (lf 28089589385) (lf 28089589385)) (node (lf 8737020433) (lf 34144844876) (lf 8737020433) (lf 8737020433)) (node (lf 31867642573) (lf 17616915689484) (lf 31867642573) (lf 31867642573)) (node (lf 17487962426550) (lf 16243057784880) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 49100427) (lf 30104666136) (lf 49100427) (lf 49100427)) (node (lf 17068599) (lf 29975142442) (lf 17068599) (lf 17068599)) (node (lf 15146928408724) (lf 9018626585676820) (lf 15146928408724) (lf 15146928408724)) (node (lf 210207) (lf 8386962519522364) (lf 210207) (lf 210207)))) (node (node (node (lf 51726981) (lf 211325) (lf 51726981) (lf 51726981)) (node (lf 14103629321) (lf 7262021992618024) (lf 14103629321) (lf 14103629321)) (node (lf 25954186911) (lf 8315212405953544) (lf 25954186911) (lf 25954186911)) (node (lf 120549) (lf 9020140561659940) (lf 120549) (lf 120549))) (node (node (lf 10611335695) (lf 7188076613873680) (lf 10611335695) (lf 10611335695)) (node (lf 14645746189) (lf 7190831030108218) (lf 14645746189) (lf 14645746189)) (node (lf 20746823) (lf 15964957591564) (lf 20746823) (lf 20746823)) (node (lf 62233261) (lf 6486179362923562) (lf 62233261) (lf 62233261))) (node (node (lf 55913107) (lf 30102568976) (lf 55913107) (lf 55913107)) (node (lf 16655124874386) (lf 14527762571272) (lf 16655124874386) (lf 16655124874386)) (node (lf 27836386959) (lf 16386939738124) (lf 27836386959) (lf 27836386959)) (node (lf 17347436095) (lf 17624163474480) (lf 17347436095) (lf 17347436095))) (node (node (lf 15281266963598) (lf 6767377853209630) (lf 15281266963598) (lf 15281266963598)) (node (lf 13219017609368) (lf 14524552343602) (lf 13219017609368) (lf 13219017609368)) (node (lf 126663) (lf 6627326216400916) (lf 126663) (lf 126663)) (node (lf 203051) (lf 7331843934292030) (lf 203051) (lf 203051)))) (node (node (node (lf 70153) (lf 51191824) (lf 70153) (lf 70153)) (node (lf 31317118601) (lf 7261747651579948) (lf 31317118601) (lf 31317118601)) (node (lf 34275683999) (lf 7331012052807688) (lf 34275683999) (lf 34275683999)) (node (lf 60132005) (lf 7330054006658086) (lf 60132005) (lf 60132005))) (node (node (lf 27824823947) (lf 6555857423192080) (lf 27824823947) (lf 27824823947)) (node (lf 14911036967) (lf 8952248670928954) (lf 14911036967) (lf 14911036967)) (node (lf 31327621829) (lf 12667215434764) (lf 31327621829) (lf 31327621829)) (node (lf 66969295) (lf 8386822664648746) (lf 66969295) (lf 66969295))) (node (node (lf 48053911) (lf 6766964731039768) (lf 48053911) (lf 48053911)) (node (lf 31269) (lf 14522663851022) (lf 31269) (lf 31269)) (node (lf 13040392721) (lf 12938336296974) (lf 13040392721) (lf 13040392721)) (node (lf 9024755801373886) (lf 9020692196526130) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 26147) (lf 8949633572697118) (lf 26147) (lf 26147)) (node (lf 25416259227) (lf 16246165788732) (lf 25416259227) (lf 25416259227)) (node (lf 63051) (lf 7329778860313636) (lf 63051) (lf 63051)) (node (lf 215355) (lf 9023585662327912) (lf 215355) (lf 215355))))) (node (node (node (node (lf 71301) (lf 211297) (lf 71301) (lf 71301)) (node (lf 5299825684777029154) (lf 30106239006) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25953662637) (lf 9776431897608) (lf 25953662637) (lf 25953662637)) (node (lf 49757) (lf 14315683864612) (lf 49757) (lf 49757))) (node (node (lf 27017945737) (lf 17480964701228) (lf 27017945737) (lf 27017945737)) (node (lf 31590275755) (lf 14593539208238) (lf 31590275755) (lf 31590275755)) (node (lf 33849905) (lf 9023572777425928) (lf 33849905) (lf 33849905)) (node (lf 48345944104) (lf 7331016079339558) (lf 48345944104) (lf 48345944104))) (node (node (lf 12853775) (lf 7190138198191120) (lf 12853775) (lf 12853775)) (node (lf 32128196239) (lf 34141699136) (lf 32128196239) (lf 32128196239)) (node (lf 61707915) (lf 13080607613964) (lf 61707915) (lf 61707915)) (node (lf 34422247632) (lf 12943973445680) (lf 34422247632) (lf 34422247632))) (node (node (lf 14868143220872) (lf 7190826466705432) (lf 14868143220872) (lf 14868143220872)) (node (lf 25683650199) (lf 15972892200996) (lf 25683650199) (lf 25683650199)) (node (lf 54891153) (lf 9023436143777806) (lf 54891153) (lf 54891153)) (node (lf 206089) (lf 8176268065409080) (lf 206089) (lf 206089)))) (node (node (node (lf 9703941) (lf 207213) (lf 9703941) (lf 9703941)) (node (lf 8104935117636742) (lf 25008567336) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471211567) (lf 8174062599686152) (lf 8471211567) (lf 8471211567)) (node (lf 115297) (lf 6908803342692388) (lf 115297) (lf 115297))) (node (node (lf 44906123) (lf 108611) (lf 44906123) (lf 44906123)) (node (lf 8199099917) (lf 8949636793922614) (lf 8199099917) (lf 8199099917)) (node (lf 11404968918811652) (lf 12664262633484) (lf 11404968918811652) (lf 11404968918811652)) (node (lf 62772939) (lf 8389845784776742) (lf 62772939) (lf 62772939))) (node (node (lf 27955371144) (lf 7191375148781584) (lf 27955371144) (lf 27955371144)) (node (lf 10699422554935312) (lf 8952251355283534) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 16245767640260) (lf 16243057784844) (lf 16245767640260) (lf 16245767640260)) (node (lf 33355323) (lf 17617720998960) (lf 33355323) (lf 33355323))) (node (node (lf 57750676) (lf 6555859302240286) (lf 57750676) (lf 57750676)) (node (lf 17068585) (lf 14526160865322) (lf 17068585) (lf 17068585)) (node (lf 61011) (lf 8315214016566292) (lf 61011) (lf 61011)) (node (lf 198949) (lf 8317006091683900) (lf 198949) (lf 198949)))) (node (node (node (lf 10228231) (lf 210303) (lf 10228231) (lf 10228231)) (node (lf 7661177353) (lf 15421661036584) (lf 7661177353) (lf 7661177353)) (node (lf 34276212407) (lf 13074970468360) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 9020690317477924) (lf 124647) (lf 124647))) (node (node (lf 4866635141830415366) (lf 5921851526102032) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31859235493) (lf 25818595386) (lf 31859235493) (lf 31859235493)) (node (lf 60661447) (lf 11704602217484) (lf 60661447) (lf 60661447)) (node (lf 17074802255) (lf 9019454172193834) (lf 17074802255) (lf 17074802255))) (node (node (lf 55913093) (lf 6062590089247768) (lf 55913093) (lf 55913093)) (node (lf 29235) (lf 28358748172) (lf 29235) (lf 29235)) (node (lf 8389164252632206) (lf 5992632319232014) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6886012573489609790) (lf 7331017689952306) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 17055257) (lf 8948808938970142) (lf 17055257) (lf 17055257)) (node (lf 8471737899) (lf 15971285258290) (lf 8471737899) (lf 8471737899)) (node (lf 111193) (lf 9019863536267284) (lf 111193) (lf 111193)) (node (lf 201009) (lf 9021518440865854) (lf 201009) (lf 201009)))) (node (node (node (lf 9808654857) (lf 13423691717656) (lf 9808654857) (lf 9808654857)) (node (lf 31321313929) (lf 7895341231806508) (lf 31321313929) (lf 31321313929)) (node (lf 8950050334534814) (lf 6909074462504968) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27577895) (lf 12254360133670) (lf 27577895) (lf 27577895))) (node (node (lf 27829018247) (lf 22586347536) (lf 27829018247) (lf 27829018247)) (node (lf 8468059687) (lf 14595422982208) (lf 8468059687) (lf 8468059687)) (node (lf 29180138121) (lf 14316489167884) (lf 29180138121) (lf 29180138121)) (node (lf 34288291503) (lf 8317003675764778) (lf 34288291503) (lf 34288291503))) (node (node (lf 14955031) (lf 6133920906631192) (lf 14955031) (lf 14955031)) (node (lf 7664854567) (lf 14526155098132) (lf 7664854567) (lf 7664854567)) (node (lf 28105874121) (lf 17611278540814) (lf 28105874121) (lf 28105874121)) (node (lf 33881665) (lf 9023166097707058) (lf 33881665) (lf 33881665))) (node (node (lf 91811) (lf 14594340323358) (lf 91811) (lf 91811)) (node (lf 33738815147) (lf 17617452580412) (lf 33738815147) (lf 33738815147)) (node (lf 113363) (lf 11704335356964) (lf 113363) (lf 113363)) (lf 213313)))) (node (node (node (node (lf 71303) (lf 220075) (lf 71303) (lf 71303)) (node (lf 24607806119) (lf 23129511976) (lf 24607806119) (lf 24607806119)) (node (lf 25819444396) (lf 5991532002289672) (lf 25819444396) (lf 25819444396)) (node (lf 115421) (lf 17614231330852) (lf 115421) (lf 115421))) (node (node (lf 7047339141565572) (lf 13425308103726) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245948290520738) (lf 7261198164197422) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34544647865) (lf 12251138890764) (lf 34544647865) (lf 34544647865)) (node (lf 61196969) (lf 6697972254930982) (lf 61196969) (lf 61196969))) (node (node (lf 10876099081) (lf 6768200607888400) (lf 10876099081) (lf 10876099081)) (node (lf 16380782791822) (lf 55677000) (lf 16380782791822) (lf 16380782791822)) (node (lf 14651005509) (lf 16379155080204) (lf 14651005509) (lf 14651005509)) (node (lf 17212950553778) (lf 15967641956400) (lf 17212950553778) (lf 17212950553778))) (node (node (lf 81563) (lf 25809682456) (lf 81563) (lf 81563)) (node (lf 33201942183) (lf 17620549042212) (lf 33201942183) (lf 33201942183)) (node (lf 108227) (lf 6274108103346196) (lf 108227) (lf 108227)) (node (lf 203021) (lf 8388198933241912) (lf 203021) (lf 203021)))) (node (node (node (lf 9710085) (lf 203119) (lf 9710085) (lf 9710085)) (node (lf 7661178405) (lf 14594342944808) (lf 7661178405) (lf 7661178405)) (node (lf 17062196783) (lf 6485350165793800) (lf 17062196783) (lf 17062196783)) (node (lf 9022690991124688) (lf 8386546981433380) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 9432437527680004) (lf 66684542) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 6588484109) (lf 8950049110786102) (lf 6588484109) (lf 6588484109)) (node (lf 28641168005) (lf 11704333781004) (lf 28641168005) (lf 28641168005)) (node (lf 8812479994762410) (lf 12667215437866) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 40708755) (lf 7262018771392528) (lf 40708755) (lf 40708755)) (node (lf 91699) (lf 28355598344) (lf 91699) (lf 91699)) (node (lf 106063) (lf 17617720998924) (lf 106063) (lf 106063)) (node (lf 65922747) (lf 16245742149680) (lf 65922747) (lf 65922747))) (node (node (lf 57768084) (lf 14591119085598) (lf 57768084) (lf 57768084)) (node (lf 25952612009) (lf 16383600024618) (lf 25952612009) (lf 25952612009)) (node (lf 111303) (lf 16237689069588) (lf 111303) (lf 111303)) (node (lf 208165) (lf 8317830725410876) (lf 208165) (lf 208165)))) (node (node (node (lf 43848327) (lf 217471) (lf 43848327) (lf 43848327)) (node (lf 14107828777) (lf 6415536008748076) (lf 14107828777) (lf 14107828777)) (node (lf 25684700847) (lf 17610473234440) (lf 25684700847) (lf 25684700847)) (node (lf 120483) (lf 8389845516341284) (lf 120483) (lf 120483))) (node (node (lf 27821153931) (lf 7047751441333264) (lf 27821153931) (lf 27821153931)) (node (lf 31724755620) (lf 7262024408537146) (lf 31724755620) (lf 31724755620)) (node (lf 102985) (lf 12941557517324) (lf 102985) (lf 102985)) (node (lf 12886153764576302) (lf 8175441552633898) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 14433815) (lf 6766277536267288) (lf 14433815) (lf 14433815)) (node (lf 13388309) (lf 29975139340) (lf 13388309) (lf 13388309)) (node (lf 10892384841) (lf 6625951021549582) (lf 10892384841) (lf 10892384841)) (node (lf 34560931519) (lf 6697973865543730) (lf 34560931519) (lf 34560931519))) (node (node (lf 25461279) (lf 24469072926) (lf 25461279) (lf 25461279)) (node (lf 5660817894048293930) (lf 17622163324978) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 59093717) (lf 7331838297147412) (lf 59093717) (lf 59093717)) (node (lf 210231) (lf 9021519246172228) (lf 210231) (lf 210231)))) (node (node (node (lf 4758337233298133508) (lf 51195928) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15967659052168) (lf 30109909036) (lf 15967659052168) (lf 15967659052168)) (node (lf 98881) (lf 8386818101245960) (lf 98881) (lf 98881)) (node (lf 61198023) (lf 15965226033190) (lf 61198023) (lf 61198023))) (node (node (lf 7259957204161670) (lf 6556132301101072) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14910510607) (lf 7262025213843520) (lf 14910510607) (lf 14910510607)) (node (lf 7614145052117128) (lf 23903887372) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 67493613) (lf 8319477576945706) (lf 67493613) (lf 67493613))) (node (node (lf 5047131659050690568) (lf 6556270813797400) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984091174) (lf 14522669618212) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 30253883081) (lf 6908800389902350) (lf 30253883081) (lf 30253883081)) (node (lf 34560918209) (lf 6909080904955960) (lf 34560918209) (lf 34560918209))) (node (node (lf 23264053893) (lf 7191377027829790) (lf 23264053893) (lf 23264053893)) (node (lf 8809175004832922) (lf 10188741416968) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114379) (lf 6696735035905060) (lf 114379) (lf 114379)) (lf 200005)))) (node (node (node (node (lf 75403) (lf 209251) (lf 75403) (lf 75403)) (node (lf 31052354215) (lf 7189591663598632) (lf 31052354215) (lf 31052354215)) (node (lf 8740697631) (lf 9017388024473608) (lf 8740697631) (lf 8740697631)) (node (lf 49759) (lf 6908391025828900) (lf 49759) (lf 49759))) (node (node (lf 7048439728771716) (lf 48842298) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 88621) (lf 8950048037044270) (lf 88621) (lf 88621)) (node (lf 34410429628) (lf 14312731057164) (lf 34410429628) (lf 34410429628)) (node (lf 29153899) (lf 8316453383075878) (lf 29153899) (lf 29153899))) (node (node (lf 12853769) (lf 25002275856) (lf 12853769) (lf 12853769)) (node (lf 8737021481) (lf 8951014136257612) (lf 8737021481) (lf 8737021481)) (node (lf 5984586550283113484) (lf 13493731356684) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 64874167) (lf 13081949796400) (lf 64874167) (lf 64874167))) (node (node (lf 41760403) (lf 7895338547451928) (lf 41760403) (lf 41760403)) (node (lf 8668024526163094) (lf 15349182918694) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 15147331855556) (lf 7329639273875476) (lf 15147331855556) (lf 15147331855556)) (node (lf 200975) (lf 8390123078604856) (lf 200975) (lf 200975)))) (node (node (node (lf 43324037) (lf 203659) (lf 43324037) (lf 43324037)) (node (lf 6587436553) (lf 14595416690728) (lf 6587436553) (lf 6587436553)) (node (lf 17062194719) (lf 9018624975064072) (lf 17062194719) (lf 17062194719)) (node (lf 17622443339984) (lf 7331290688813092) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 9434640309031940) (lf 6414020422152208) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14642600461) (lf 55667766) (lf 14642600461) (lf 14642600461)) (node (lf 7473132551373956) (lf 12941289080844) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62248653) (lf 14316489170986) (lf 62248653) (lf 62248653))) (node (node (lf 7400970914441363) (lf 7895474912664592) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32662972051) (lf 28355616776) (lf 32662972051) (lf 32662972051)) (node (lf 6020685853350202382) (lf 16245742149644) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66109) (lf 16386402865200) (lf 66109) (lf 66109))) (node (node (lf 25677346447) (lf 7893140329486366) (lf 25677346447) (lf 25677346447)) (node (lf 13219017609368) (lf 28374507568) (lf 13219017609368) (lf 13219017609368)) (node (lf 126675) (lf 6697282644239380) (lf 126675) (lf 126675)) (node (lf 207143) (lf 9023167439884348) (lf 207143) (lf 207143)))) (node (node (node (lf 52240007) (lf 13421542128656) (lf 52240007) (lf 52240007)) (node (lf 22726658697) (lf 24472742956) (lf 22726658697) (lf 22726658697)) (node (lf 34275686063) (lf 9019449608791048) (lf 34275686063) (lf 34275686063)) (node (lf 61196997) (lf 11704603792422) (lf 61196997) (lf 61196997))) (node (node (lf 23529857679) (lf 21244165136) (lf 23529857679) (lf 23529857679)) (node (lf 6589011471) (lf 27697650746) (lf 6589011471) (lf 6589011471)) (node (lf 14114132489) (lf 16377544461324) (lf 14114132489) (lf 14114132489)) (node (lf 62772911) (lf 6909079025907754) (lf 62772911) (lf 62772911))) (node (node (lf 48050839) (lf 14589775330328) (lf 48050839) (lf 48050839)) (node (lf 14961173) (lf 28368203788) (lf 14961173) (lf 14961173)) (node (lf 10892382737) (lf 9018625780370446) (lf 10892382737) (lf 10892382737)) (node (lf 34290392767) (lf 8316454993688626) (lf 34290392767) (lf 34290392767))) (node (node (lf 25461265) (lf 7260783699850270) (lf 25461265) (lf 25461265)) (node (lf 25685227179) (lf 16247775352888) (lf 25685227179) (lf 25685227179)) (node (lf 59093657) (lf 11429457447972) (lf 59093657) (lf 59093657)) (node (lf 202041) (lf 8389851421921360) (lf 202041) (lf 202041)))) (node (node (node (lf 27017941639) (lf 51204136) (lf 27017941639) (lf 27017941639)) (node (lf 5370334616419582986) (lf 7190142224722990) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17071673) (lf 8175849306094600) (lf 17071673) (lf 17071673)) (node (lf 62770855) (lf 6626916315456550) (lf 62770855) (lf 62770855))) (node (node (lf 74257) (lf 23123220496) (lf 74257) (lf 74257)) (node (lf 23533014671) (lf 14596228291648) (lf 23533014671) (lf 23533014671)) (node (lf 8177645701662856) (lf 26324525068) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 67493585) (lf 12668289180720) (lf 67493585) (lf 67493585))) (node (node (lf 24870464137) (lf 23393754136) (lf 24870464137) (lf 24870464137)) (node (lf 24878343847) (lf 14523743364132) (lf 24878343847) (lf 24878343847)) (node (lf 54894225) (lf 6909075267811342) (lf 54894225) (lf 54894225)) (node (lf 199939) (lf 8386824543696952) (lf 199939) (lf 199939))) (node (node (lf 15691170269858) (lf 7895339352758302) (lf 15691170269858) (lf 15691170269858)) (node (lf 96829) (lf 18266200072) (lf 96829) (lf 96829)) (node (lf 128723) (lf 8315216164049956) (lf 128723) (lf 128723)) (lf 218445))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171943d003ce8262ea03a3a098ba855800e1649039003e0a2135990e12e98763378696119988a8448f8a3c08f76108800e857a11a644615f8558e8262e859e40e615b08c8175855ce8262ea15682884d664384ba61d8cde1a583d21028cca3339912641894a84691126224f7b3e8841e3c1cf063de51130f4840a33399063329912628980e2978a3a444a089846e11a350a14f3e5903f3218f0a40f60a3628a14e8289889853c53e135990e12e987633786963a098ba11998a20f4a1168539916856840a3238cca3338536644990615e8d3e25298e232187be40d98fa3c086e63dd841d856ce8262ea15702186b660d614f845853e12e98761a58e8262e84660f48d6214c860e182982663e80a21b9841a3dc8efa41084d664384ba61d8cde1198d15845c53e62883d2007840a826d80e332857e64446973a098ba1a5a05212ea03b1a798cd1a5c5b262883d21a598fa1a798ce12e987617385ca6459826358815614e87be40ec6aa638469716c98a20f485d617185d264598766098d6212e815663385321a585926384e8362883d28269836021827240e9fe21028c923329fda1a39912845a14e3a085b2852853280e815663e85d2609614f153857a50ad42a6224e83119865a3e68efa3e1a11a62287c63a098e1846cd42140611782698360f4808640e840a3249fda1b682721a398a284598e21f187ba62298fa84688fa63361171ae88f263386fa63e503b11998a214fa136622a11663384ba1359876814990e8448cde3e18f8a3e38efa3c08f063e68f7640e84220038c86350991216798e22438659845e1161aea14d854cd4e3548c11853c826638611384498a1852d88a85298a1845e136622853e826983609c98a20f486821b6a11663386ba638859e60399120528d421428f863e28efa3c08f9a3dda146852e05216e871a63e614763382720f4868e38a8cb21a0808611998a2851871a84298f9851c6da5a3969261d841a02580a20149826850c15a054a13f0d58c11845e1166226137165859284d613b3dc90863e661376388e82644613332d80521138cb60148e4a848c2d21d0609b826988a8478592848612700f851a1a3611f0f4a11e3238c921b498e21f1868e00f8535847c3d2102801e008a11e1a38ca614d611f1f1a12183ad80e00798a20f4857615f98e264487c683a609b628a09a828c54a603609b84786da84986c663384d664384f612ea05261d84668288cca333a09a644990628e980d84bcf9a19760a333783d21028022015808e1a2980e6418ca68288a2628e8d92644612713d846614f86c663384ba1359876814990e337a1266448d42140a12b3e18efa4108d15849c59e848c6d2638611f84686c6633611b13da11711998a212e84d661da0526438cde1078f763c08f8a844d80e843c14a15284fd842c8fa19661073dda1034228f8983fc3d2007840983ec33a1fb60f70f48409824c3d282460f3253808e333898183bc94e0238cce26160eb3558535839c3d233083fd838d0863e160df00b853129acb761d04a5f29a8be229760db253898a0148c3a835ca1229860d380a8369833c17e832d05e3ccd01a3cc60c72eca0c330d8b45827e09e3e160bf3cb8ff341f8ff1827cefa82760bb052856605f60b70f483f982cc3d20238cce10060af416a0ab41f8f6552ccd6a058853550ac7c663851130558d0e444840a3238cca14c860e385510f52c9876343848250a8cde16c910e444802201583f6603a08a828988a1838e16829cd5636460a3052a09e3be8f723e1841e13f86da19c87961a098b9827cf2605f54b361d911252ca05217285ce60999160558d6214c609b33299123508502825cd7a3e1908641560931eea08f1a086860088c92102608b6039826095820a47d60873098bae31c608328e95f581fc3ca02885e21084f4f4288f4d07dcc0a29641f307c802e07d607b0f783320ce868d81dc09e337842181cc3de80a805209c835d81bcb6a2d9a06b0cda0670588c11818cb6a2d98152817c15a304605b0558d5614e60573528de5814d87662885b66224b1b3138bba2c68c71813c1b2810604b120846a61760473138ae22828a99810c32e0e1603f314a01980ec3de1f5868e329852d80dce7239b8cb5800e0020e589ff0d0805127cc9fe2db89f180cc3d233384094a8c5b206292a180bcd5e3568c114a8d2a206492b980ac3320cd8051809cbc20c660230d08165408d096408601f2868aa5806c9922a8601739a8ec9295ca0a295601339a8e2a1a3600f61a989612298a5802cd6214e600739188e10c7c52a14c833a3598d6a304430f0c78b760c3500b1f3815e14d47eb3fb908a40247e71fa8c0e1f960030b0833e0e55fff18684617fec3460e25ff77fd9ffa50783a64a35ffb0eb83be46f5ff74f996160ea92557f9dfe64f996160e8932d7f9dfe65079ff30e7934d7fbc32e0e25feb7fa87621d595697fad32e1d3930d7f9c3ba0eb92c57f8ccae3239fdf02184097f6c2721a25fd70f083e9) (ReplayFast.packedGroup 6 0x27e5093425909185ac6721ec616722c82ce7fe61634249096429615f0ad8315855cce63b0502340890913d6d02e3d6614b0ad9ff9821cc4e82143eb0d0838901dc0760fa612b2ec8c362d0611b30c896a2d04f730398f724218f0d845cd063408b99844ce6a83ace463b158270f58d068464caf0f587821c58b9a341982509ecca632b827a1a34f4b40b8f493e2cf8a4228f9e19860df3d8908a3e7865d814c01284598b91a5c6963d8585b33c9859645c15e304590f33f8d628378461616c0ba118401300498ce00386c261658a335185ee0538505622c0b62e6587709c86830f7868160dc14e17885052d1cc262d158270318459603c2a25a4cc360d9568f3208d7950ae0e23d74ff74068ff540cc1fe05b4f878268f5d3d9c3de3248689258cc923298d91140ce8e36944ff33a8cb501bc94a2584013628800e616801211a987611986fe0f7849a6438cf211780c203180325a396921a28c923898b9a1e28bc234d401362883de003985a0f0942a1bfa0521e5850216c8f66622854213f806e11784ca643980e3d790863e19032852801205399161869825603c00e61683c2603406f3278cfe01b991513fc79602e84fe6094f6783aa051140c7961bf83de84aa1561188cfe645a11201bc3de003985a0f085421708d461408f8e41f8f660fa806e7f69835855c6fe84dc3de00c868984ac7961bf83de327846202e982613fa113622a0eb1f1a11113fc00e61683c216f854205384fe3e3907e3d9980d004cd463368011814d42a1bf83de003985a84d868150ad8a20f7987650a85b2172a05217385c6609991663e815635887d614e542b628800e61683c250a90863d7a0ea603c3ea019980d50ad876628a12a50a6147051820a05b612b3e18f720f7800e61683c21b6a12a1be841a3208ce263e800200280a2645982683a83ea1418f62622908a358860e0558f9e14e87c663888f219660eb003985a15b980d50ad87662883de003985a851868250a800e61687960f0a15662287c683a61573e18f7214084fe320800a108542b15a854250a614b0f0854213f6147003985a84dc2721b5983584ac00e61683c21b686fe61d846a107611f2ec8b99846c0c6117611700386b26166113003985a83ac6ce6384013141801232160cf345904b3e8834f41f90490d2c34e0d28051828c80205b4f2b4228f29827cf8e3c1a07d823c5fe02e85323268461822c5d61964eff3dc90863e68655005cefe005603b3598c117f7e13a19949672528965644c3d27f759072948a4630444070f48cc2101511333290630f4840540ec0be2e6498b25389893dec0c62e643fb35083ca0528a3a0fe4e8302e8459200cf2a1a5d08a3e7440b114845600b8c9a14e43ff0f483fd0fee096141400f10283d21a5840602198366038056008880214f943e64183fa00387961ad86d262e98e21a08592167a14a62299123a0814a28ea09e1414697603880214f840a332869662299123a0943e6418efb01a814a28ea0ce35e480310298a20f483fe33299128449039102c3fa00387960f4880210298ce1a798ba1b19061102c4d664388020fe800e0f4840a62e8f7a6388efa1b4988a4449835102c4d664384ba61d8cde20084660fe800e0f486721ad9836021840a3328cce64499062529112622a052350841e3218f764229035444dfe202183fa00387960f4853684591113dec8020fe800e1e58f7a3c0506360d808609c840a324868d3dec8020fe800e1e5876e20b4f030f4a08d200c4660fe800e0f4853e84d988a41898ba20098ce12e84d661da0526438cde3be98e2167980e644814a350a12a1414efb1e5879e63e86fa3de8681200c802644859e82248031d2906262ea136622853e0fe800e1e583d23508802638980e05286c660d82721a0a14a1418f863e28efa3c08f9a3dda145418e136622853e0fe800e19c87a2638859e60399120528d4280e988a11984ba1359876814990e337841e84185053c2cf0a41848032008f7b09ca0a1200c3fa0038802119879662883d21a086da1ae98ce12e84d61be987664398fa33785c63de8659826d0863dc43fb0f183ca61d988a0fe84ba633a09a164a089826c3c661d83fa12e98ce0f398ba0f2988a0f4a11e60d808609c840a324868e1f1a08b1ae98e10fec3ca62283d20fe869633285960ff43fb0f398ba0f2988a0f4853e83a83f91a5c69640e400f62883d2003a08a14fa09a0ff611315f980d822c00e0f4a08a33283fe101859e02198e2828c6d260d608b003903a1a5988a3a0991250f9906603814a28ea096142543f0f4808e3338405443c94a01a8a3a259503b64498a20f4a0b20ff83fa6418c8a330801a021990e6038a5e60d8a3a82286b61b1910e38598ba63386fe7ff4e8364498a20f48d3a34f8d42645988a1a5a0b20fe990600785326038a5e1838a3a822469764498a20f48592638980e1ae86aa1b498ce62e983602182721018c923308cce7f6868e643990629786fe1be850e28e987663e8482)) (q (ReplayFast.packedGroup 6 0x8c9c1ca0758051319c0ba319632330ea2b1295cae6295631f046830d8c6c2b6863a04e85c631719e8e2d8c4ce368aa630f34c8b1e27c84f2022a30b33389898c1c2b681063032f783618bfcb960c6627f0aea27d8bec0ae13962f72e38aa58bcc8ce0e262ef0aa87560bb4e9329d907a3a462eb30b83658b9cb960e262e33018a658b7c43e3928d098b6ce462338ed18b5c0a604b62d3230a2cf39a8ec52f3cbce3a45fff2eb9ffd8b2ccb62858dba2a562c701e812d80be1e63b04a9380b8a9228862c32638a798afcd1632190458aec08225f4b1b30b8b1960dc2d260d62b741e8a758acc32e0d762af0b080518aace5631162a70e1834623662a32dda0418a7ca0a2a5629b30b8c711a5dfd61a586698a5c32e8a4cc360d762330b0827d870ccfe11861bb3918ec5849ccbe260612310ea12180cc08e80c610f2818a75836c08a260608f10b873181dca42304604b3da8f32060600302c8b997ffcc2631b590f0218b4960dc2c601450a3022a0d9425cc5a800431f0f6831d1bdce361bd450333685010fec5660fe508b1b4a231421caf286e507f314a1c1102c3da10250770f6a08d41cc3c660d50670f6990d414c47e8125037010a12540bc48e81d4e970f2a10d106c3c61064c670f59ffd108c3c6108442b0f18429107c3c610745070f28505142c3ca142495f252895d29ecc4229e4c3f30f8c65311cc463a5437b31283793a6cc463a64e933118e913a8cc463a84a7f3108a7d29dcc4229d4bd740b8bd53c5d07e3c54fbf41f8fbd321d08a321401742280153fbd08a3fb4f634228f61404d0964044fc74288fc53f5cfd641d501b3f590513fecfd63fe500f406900d3d0d01a3d04f1f4068f1d3f0d0723f0501742190653ced0863ce4c8740d8c852f5d0162f550134048bd58a3ccde109c3c6109628b1f5852e329852a8a1c03e1a362830cba22b0ad83893a7cc463a76157315a155889cbc288a612b2bca2250facc5a0fa605b2caa129259c072259585b0f59859628c3ca6284e830f58e81813cc5a8136043316a041807c3da8166017315a015804cc52807600b0f7a01162ec3da802497b2538979261c94e2614e2f2cc8e2d402c3da402427f2cd827d100c3d2100445f0f5845d118c3d6118452b0f6852931ecc4e31e4c733138c7131bcc4e31b445b0f58459115c3d611544530f584512d3cb2a2d34b432ca8b412d2cb2a2d24a232558a2125fc94e25f498325389812a6cc522a64c7f3138c7d26ac95226a453b0f6853914bc3da14b45370f6853514cc3da14c4a9f3148a9d2a5cc522a54aa33148aa12a9cc522a94ed33158ed13b0cc563b04ecb3158ec9004c01262e468f0f7868d1a4c3de1a4468b0f786891a1c3de1a15fdb0f79fd90e4cc5a0e4438731683850e2cc5a0e24ec73158ec53b3cc563b34b032ee8b0186ace3a86a54b30f694b189fc05285c82b20c4627b30ba1dd89dcc2e3f9627330b8c4e2ee8b1631c626f0208a5989ac32e899c2ce231839731683957fbcc5a7fb62632f98361897cc3a0d7625b01e8136895c0320a862532828a610e3cc5a0e3624b315a249893c8ce865624b0b388ce7fb6157390a155891ce0e098624330d829e0d7623f2e5831588ecc522648b9988dd80666b848e69662331b186d6715618f316a18d2c0cc4e2c04fff426902e3ff622f06981b20144b0330a8b0231c614b313a14988ac2b60478311889cdd680654df2ab94dd427d0a2311909e3a562233978c462198e363a561df313a1dd83acc5a233a0e9806cc5a078a01931dcc4e31d6113315a11186ec99286e621f2e48311886cc4e2ef8c75885c0be07b50034289001862c3da86246f721e86f5846cb2a8466213316a1497fecc5a7fe600f73b84b680346f710486f51cdca0a30447331cc8b961cd620f0a582be2ed8315882cbe62fa87ed859cc5a859611322da111881ca8a07c61972fa8bda8656203047a02587fcc4e3bca1dd87ecaaa09861f704180f201461f3218832687b60c72caa0c587bc6f23ecc7b23ec8fcb4258fc985ece5685e4faf4288fad87aceea24f617f30da17d376cdda879ce3a3908cb5830cb2a8304fe73138b162ee8c6d3f8cfe63f861e32ef8c4e30b8b2231c507b42b900741e9005877cb2231e61db31688c27fe48af80d88ad875c886874c82224d61cf0cba19985dcb3230448af22b87ee1fc867a85d61cb01e80f280a8365871c1ca01461c32bf8aa186fcc5a2239ff92d1cb2a2d150831b39c51409c6f23edd0823ed4f4740990823d161bb3738a9586dcc5622a8ec6303838986ccc5622a9fed86bce663988cb586acb323988e2d17bc5ee79461a73158e6a2308ed12cfcb2a2cf502b40b902904fcc562348dd23b3413b04e801a04f4ddf3768dde32d61a336d8dc232d619f1d586f1866cc5a226a1970b38389864c32e0d9604f0b2a04d863c3420698385862cd5614c6187428909d860cc4638d884e3a5617f0a5836185ecc4638d887e3a561771498cb585cc2920a1805185bc992) (ReplayFast.packedGroup 6 0x941c4fa9415cb770b999a15f9cb5943cd6214b650b1239bbd941c6326f7647b91e93ad781d5ca19c9581740dd0216e85de7375d0378185b674065030ea93c96dddb761b086c66cb5b776dd86d670c64ff93f997615099ed93fc5561529c0993ed9ca75a856e6f864f733283fd319ccfe31964f31fb9fd593bcc262eb8c7593aceca3b38e4286b64e70cba242813a22e249a4a5938cc1a30f64df22aa22d073c1da0738051936ce222a28e11935c0862d364d31188e4233f8ed1933cc362cf63c32eca3c1932cc367b561c70ce83650b2e4828a59fee0cb838e0a782ca87164c72f98bea1fc64c32c7a0f192fe11611864bb2e482ca2a6a4b7286805192ccaa22a78b923028395846cbb28464d533548a2192bc5323588d56386436f30d829e0db62b7368898e281a2b63a864ab30da19188be48288b64a780a969188be22e27fe4820e4838e0b289fd928e1e63b3649f06a81b6014649b0cd8332925c10a03d80510d6c35a2fa836d376cec63768ec9924caf23738e1d923c12291c648b3248685921cafe91dc1c2096646b346901a3db63d730e83618f4c88e24f52ab0d1838d460d2aa0ea918162de4821a046f31db877a1bc957e4d2915a458a4761d2a3d60cba46a57186720ed928a813a3d222aa4820e3868206f81a65508052217810a6df82e262d63d35998eda8f463d71dea3d63ee64830cf82c20e2647f3b6935591ec6724f264778f5966191ccb1e098646f224893d91ac32e91a62330cfa23191ac8220d664670cb8361918e0ce199645f15b858a6db645b34680e6915cf1e413645302e8461913c33e304644b0fca1e5911cc063b262af0b2a2ad910c88e207893d90fc1be0e361b73bba1b590ec8a206f839186de43231d8b722dda1b590dc5ae80785a190ccbea2f988aa8b9a42f22a8ec590acdd238462ef30aa2ed909c1e20e364230cc8a22304640b19c88622029ead8f5c6f28f5877a2eaa409904c3320d863d730b832e0d889328f55ed70ce88220d84fcf20a85ad312ded61ac9ca91fbe0aa3cb46f31db957e1fb86f25714bab30ba1fd1bcc6721bc4b5f35d8e851bcce5a2ea877a1d2a422904880a4d2941a0c988620e887b25988fce3f48eee3ed86f22d78c2e5068c4a31ea40a2c38afa81696425958a062f564232ea877a1fb88aa0cba1b20e38b960b082a2021a42220a85a216b83668078be61838ed1908d4ea202877a2eaa1b20b082a202188aa907876e1fb9876909852a9089541909e4266869e0215b9c35909e1b22e5893204f642321784fa7644bab1fb877a1db82821d296664d2a3d22ea8eda30b96616fadbea909a42275c85826716427150856e15a99d1908c55215599f56fadbea70499721579bdd6fae42265b85766fa6423152854665f6257006a255907c01e00f82a1906c08a262641738d930d904c2ae0aa92c533accee33a8b99903d34a2e99661902d34a8f99289901d4260e89355900c3a24c363ff4e083a24b863fb154856a76250838fe90827b063fb1aa86b2723509f4278c3d8fbd3c64c4839a48e63eb8fba3e98fdc2720a8605b30896411fbc77a0ce88220d98c2e81687ee24f605b2238fbb4d296620e894191fbc33a208836624ba20a1db9fda32c8c9e32483de8168fba1fb605b208876e2248e6a8169fda3898eea3b163ef8fba3f34b183aa4d363ef0ed839a50763eb46691be0e8928d8f8ce267f64fbb3ee8ed6208893d8f6c01e14c4fbb1de888e2248fba30ba3da4d594260e896698f6ceda59850272bd8c793eec33a305c8220d947ef1de876e8f688220ce87ee30583651fbc77a1db8fba8f696661de934a395877a208876e1d2957e0aa8e368f887ee19b82720a88086168850e550887a4098c451fbc8220ce87ee223941a0d98c2e0e896618f9c39a50663e353a881a39588220cea3e68f88e858f9ce36395908e861a17a311941a20c887a0e395420d981be30b928a0ed96618f8cd76590a3df30e83653eec77a1dba03686ba3c60a08fba8f6c74a8f44fbb2f98fb98bbcb0a31e4fbb1de934a1db874a2eaced6571957e59986720aa8eda2198e361bc96623ee8fe687f8f4a58b928a2ea80d68bb6263303a2618f5cc762498b760e263d3571934a55f966688888660aa86728f3ce36409d02642a63cb8408f9d8f1cc0e2f9835d8f0c9922bc89f9816c33a8da496f25b829e81663bf3c28d798eecdd23b363b73748ec9427d09e40763b333c84618ebcb1209563ab007812d8e9c156014507705590758e8c88624e639f358860214c639b2f88c6d8e5cace2b494c98e4c956304638f3b694f18e2cdd280563873738a958e0cb6e2a5637f2298de23b3637b2e583958dde1ae3b0637310b84e58dbcd4a32d636b39a87ed8d9e0be2576363227a1ae3b1635f1259e398d6cbbe8d3635733189810d0c34207383858d4c9aa2e6634f30b8c758d2ce6a3b463472648a958d0c2be0c6633f2c48a618cecb728cdcb960c463333028a61843c98e843632f06e80518cac9863318a61))) (q (q (ReplayFast.packedGroup 6 0x75ede621599d799d2cc8e3268d3509fc2b209f623f2dca23d9d1c33628681659d0d9626538572655673f0f783d61cf66ef0afa6ee0c6651b152a519887cb6e887673b9ce890a2449e559cede3a2439f0178fe73a24288fe2449e3d9cee73a788890e7ba673b24088f678753b320f93b11eccbc20c48316049878103bd0a63f287b103ac0ea00080ed9cdcdd68d167330ae80fe0c4672f0a5a0c19cac8ba7fe67273918e3a1a267232ee8aee31c671f2db8c714a7c2ce2319fed45ed17a0e9929d9c6cafa31c8b6e2dd8a9a30283854ecc83621093b14b0d2c20e983ae46552c34b083be45c661b06d80f609460af162a0ad963c4829634a932f88a91985c84e986652b94aa61595fc54a95f665b0b083858cfcc3a8cf47af39587ad94ac5b299662f333fa529421c2ce8bc43c3315908501dc3c201d5067180906586fc2b686f64b72a88a9e268a4b5390ce4238ea1ae8688ec9847cb2a8474a772ae898e29d67172ca8c369c4cc122a4c15a2a4670f253a4cd9c2ca0695c67073b891499c0defa68d8a3a7bb643f0cba43d9bfc32e95e66fb20a85a99bdc69e7be66f32f983659bbcb721cf66eb89184ed9b9c94e2558c3a2c48a599b8c94e9b591619b7ce0a09866db208833a224a3699b5cc3694266c32538c272eb8c262cf5ec739d8c11610cb1e9b050536109ec64149bd212598799b4c7da30466cf9b29db215c9d6d9b2c5421569e319b1c78a225893d725ce46725650b2eda5099b0c94e254811e2f089ed9afcafe8e166bb67c9a4615399cd8e1c956254a385860cb1e04a5ec761098a6708847273b5c970af8b99617c3a243b54b77c49c961a69ec5479c88a24f4bd3610985d1ebcede86047ab1eb8bd21ea418f06394b606291f9063c19606391e5965c156358a5959adcc56313a62f98b94a99accaca57866af0ea918536fcdca36f8cb59aac60603266a70e893219a8c0860da669f006801e07e669b0e892cd9a5ce2e32d669335b8cb5962c0a2962502f0f1902d9a3c0ae04a56832e28b6a0c4567759d96819a2cc9a14c66870f6853632a80515efc3ae4c2577b5de857e5ef66831c288e599fc70a99eccf211566773158c4e3bd667333084da01f8401999c4ce99953bb21688424ee65ab3c78f695c7c54a96a569b28e94c959dd6765a684965c75677126967599bccfe117578322589355a0d6fa5a084a65e0666b33c845d983c0ae0298625490d1c220f92415cfe60e4fa573b21c95515bad6ea5de96fa11b97395bae66a5ba84925cf666b11e846a5c2666733ca66302b845d997cd42141665b316a606996888221b93b5996cc5631693ea21a95a159dc4b259d665733f8455992c0ba1146607981a649994c882568552f54b818e481664f34f8d79992cc56316a64a54a885a4e2664b3158c5a20f88424e766473b88ede552664354d8eda54f663f01e813198ec0ae116663702b845198cccf2116662f3b694a598ac23219a6627080809a0386623216884e21093a1987cf3205b547b21c94794dec8424de661b21f88664ed66173158c5a544938e21c953d984c09e977660f21895a1982ccfe11646e31b8841d981cc563168856214883a4f36603027842597fc9be34665fb3148c5a97dc0a607e65f3826841d97bcd4614165eb3368d19979c0a217da5dd978c85a5186587002a585977cce210865db053a59d975c15662e65d38618e99973cd1a972d01a3e065c702981e94b4d1764dc929a0ed919d45dd2d20e883aa45d52d34b4839a47665c305385be966e59a19565bf33f8e8196ec23296a57b702e81f91bbc6ee5ed977a12697091bbc6ee5e084a25be46ef12484ae5c746eb1bb8b621ba65b705585fe14c65b301a895e82f817196bc05e7f560af969a0ae35e646b336a46996ac14a967646b91aa5a70199fd5968c9d283c659f35185c2197a59b8f28505963c0a296365971838531964c65e2008175963ccde962c5ca197a58784e8421960cffa3c8657f05285b6141657b228a43d95dcda23a665732638aba29e656f02a82f294d656b371899e2a549db2768cbe020898509bcba22ae8c3d054c26e0548051959cba2958cc1e30f655f2bf8e15956c2ce22683912d4d0ae42c900640a8a762d48c3d955c2968a4655367d9c121629e4d953c08232f89da260654b165a4f5942c2962d0585f9429c666f48486617650b942846e1279879942d8d211c9d21740c3da0f583de7409d9273085c675a586b70e83766a9584361a849a12084b2610586b94284a611d9869942e50a612654770b858268445531549dc672085427924553154854615a9bf9154dc221549d81950e5427209a5a15b9e49950e542681856a66365431608576708653f3738b26388653b55f8412550653701e813594cc4761209c1194be52e94c9c9215e9c7594cc56a15c9f4994bdc16796858678f652b18084558fbd10619c9109460e3ee46083b60e891a5949dc7e695856e79165231bc8789947c672530651b15f9dd5945c54a6856513180a50d) (ReplayFast.packedGroup 6 0x996c33e996682735aa8258adcaae8ad64a70dba4a592ec2c292e6363391a3618bde2f63b3616b218a169a7fce1e2928e11a7eca0e35b69f73638a65a7cce0e3808a5da7bcd8ea7acb0629869e722fa349a78cb360a869df16a911216869db15f997d00ac04e00a82a1a75ccc264469d31ee8741555c67a5555ad73958e8564fd93e08a9ad5a73cb362cc8689a72ceda58763b73baa3b5a70cd2aa7069c72dd8745554c86a55469c33488cb58e4cb2e8e469bf1579d89a6ecc1e3a169b780a8c11a13ce0aa1369b32828a9da35c33aa3569af2828ae629867b311286212d0cb063854737314873525cc9722d04a573148a0a2b9a56a2958d8635fa175074c1d29ec69ab3fb9045a69ccce2994adf2828ade8d169a3314a56a85d6573400a57185dccb680da175a67ce462278ecd41fc99241f699b9278251a60e9824296997302835da64c99e2e64e9f3068e9da63c2960c3698b86aa1a18bfcb728bf4e433908ec5a61c42e13869833f287b5a5fccc6262690b2c6a909a5ee0660578531a42cb0e8f78c0a8ca484b212a909a5dc4ee1388d2e83d613b197841b84e8419a5ccfd63e065e320fa5e1a5bd43e16b696b021a0b5557c85a557696711fa611a58e766831695f0f783da1f9507f0718dd641f695b36385ada55c62218a80ba11769533318b3da53cec63b08dd2235553f21a953da52cb1e27e69470e8931da4dc33aa4d69432218935a4fc11a098693b3559009a4dc8228f7626f30e8c0a89ba029a4ccc0a8cf692f3baa92b2278941a49cc0a0d96923098a91f0298259a46cd729ae856615f9d6d622c0be6226917096826206a80a601469132c48261811c9a2811632b8ca8a59a43cb0e8214c973258051a42c85253d69072c482592baca0a2ba8a61a40c0ba079689ba268dce2bd8be22f98a962e38ec1843caae84368ff2c48a5da3ec2fe09868f730a8ae29c7a29da3ccbbe31c682325ba8229d968ef20ba8eb3638a61a39cdd2a2a4a2b28a8e85a38cb1e38868df37ba3495cec87e5ce68db3b9a3596b7da1262b82026b768d72098369a34ce4622da349a33c33a0d768cb33189799cccbc20a5896e9cca6d6253a02a9554b5f30888162d768c705b8422a30cf063cb68bf10b84e9288cd6a28868bb30ba621a2dc7022e6638b22fa3892d1cbae2d168b32ee89922bb89eda2bc33a8ba68ab39188ca3b468a739188ca8ee68a33b9a3b9a27cdd6385689b3b99025a25ce463b068933b98fe5a23cb1634c8e15a22c54272368872c8a085568ce5639695a1a20cee689e6067819831d9e7cc229e741bb40b809e3dc40cb014983610e80f606e89a2032687f62ea8260cd8c11586d61a566885a573561b20f8872586687b81e835da08d836a0866df9b785a5393cc923936877118899e33f8aa59d5e1161174ca33288cb2393a755a1cccb232a89567b1686f2558a1a85c585b138985a13c686b3bca359a19c2be1d0686302981e5a17c8a68ee685b1d0873238f868d91cc11e91c630b023a309a15c97e0228359a14cd5614e684f37c8ec1a12c89694868470219061a10c606807683f021a7e5a0ecc8e3248e75a0dc2721a3683315b9a5da0bce26393682b1148456030a115a09c16214e6823266a11da07d4b2304681b35585359f2c0f610e84e184cc3d20f685a1555c3de19da1310b9c2e621c886256142e7573887e55542e30b982e1635d8d69f268173038365849c9ce84944471118745a04c82a3bc89459eecb762dc873e9cfa7b9a03cef293b680b30ba80720aa1c560ec0a604a42e70b982ea60e47231c8871e2e668033918ecd9ffce5a39595cd9fecb6a30458d73318b4d0b8db9a0b898d59fdc80a4c467f38f18ed13a7ca062ac8da22d48e9d9fbc0a606aa7659facd5614b64e32aca4e18c3c1228c3602f3baa02d9f9ccca83d67e33ba89458cbc89e24f41af06ba32d9f7c1c609667db3ba89415a4c33a5a467d73229061548ce0a09648839f5887222095219f5d5ce21a95499f4c8223baa46d9ddcc36831a77580bcdce80b67cf7749d8a15a9c059f2e0c62608b4d9f1cc3630467c337581c62a767bf314899284761eb227a1e99eec43a01467b7055862d9ecc1de01467af2b18ace462602f0f0a4923018a1634aa02d9eac89280567a71dba3718bee2fa13c67a320a83599e7ce5a9e5679b3608cb529acb7229a62fb8be812d94fe53e38467930eaa7919e5c80e2d767930e8917d9e3c8928b34a3f35d816a28f67372bca735889e31a889678b070a0419e1c8aa070838d906ccc6906678302b81319dfcc36988677b0a583599dde0f22d3677313e87b59dbc76e87551774149175988c33a2098365557c84a20f955d4ece6224ec93cd9dac01a00781e585bcbba2bba16d321cc8641a67670a3829e01467633498d2e86b675f0cd83659d6c536323a0f59d5c9522cb8b99908c03e2cda4219d4e7527a08e067a267533838e0a79e672f2eda72d89fcb7689f674f1ac9a31798df267d08a3a6935d7b75e857e1529ddd)) (q (ReplayFast.packedGroup 6 0x35185e69e55073826a0e281f8c8241c65cb108a5ca345439723481e23b48c063038aa62e48395adfd2963b6928dadec1268096b778c986069206b7302e85fe1146b6f52c8d566458535adacb321a36b679cb9611ad8c2b60e16b5f87da999ad6c8d28a06b5705681ed4e8d28a4e1c3a6506484b43388470e990f520dc84a20d93a220e938520dc836211938982fe0be05f6b5308482065ff6b4f26ea5b1725cc567256b4b0aea001212c83e2126b471599bddad0c9c602c89a9acfd81e089992953ed5124e3886253e6b3bacda0422356b370af82b62356b330ce87de819655b844aa3a9438ec16e3c1c2956508b4229b8dacbc6ce70c5e937a4869e1b09c357a4dc561ac9e91acac2727f688861a34f87017a6023e19fd5a88c33a1f4a06532be82a1c48cad9dcc58a969624f1738da9885c7728754f573bca2753d4cef28bb40ef19c80ee8884b5b396880e9dc4b533688a062d4a57529fcf523d590124018b5a29f4153054aa210facbbe0b38c4e39188ce421a24ea8883ea3008c722e68a868856b270318459054c1520e26b232efa299ac7c61e3876b1b204874e2486b1722ca281ac4c2ce7fb40ff0ae80fe8096b0f907a25607b637b8de8ed1ac2cd8632d6b070b38389848e95e39a8e461fca1220d26b0339a882dabfc65a3e88f069796afb14c888a14d609f8279071abdc5fe33c8e819a4cb2e2cc8bfa2ffa691abcccbe2616aef273897931fcbbe31f6ae72dd8712ab9450b0528d421426aeb3638a5dab9d82611780c22e667079c19169ab8d5463b895398a9e2a6239658b338846a96266b39ac9251ab7c02e00781316dec59699c5b2f0bf83591b4c6d21b39b791b4db2e1b486b670d5b2f6cb86aa6cd5b7b1b586b26de6adb00b801e04a6ad73189251ab4de4271e846a74c49e70c289e604e65ab018a5aa039690b3e08f969e5c42200285059c6c2cea8da4b33038395909c8d237881e292c54ab3b79ad5526cdce879a375521ccbe34d50fb20aa19141ecef24094b0f228a42529eca7a477a71a4b583b251d90fa529a80e5284a7b43e94a69c692d69e594762c694860e793762be949a2c394962ab8a062638c2e89e8b223b98ed631c94aa2dd8e568109fee06181be20c8a7a41e94452c3d0fa529a71a4b5a79651d839e4dd8b1a813832e2c3a25e94d826141ed07a95d679743e8baa529545f2c3945e8f7835a302808a296545fa43a90943ecc1eab4a71a4b583b647783a24dd83ba51da6fe511a1ce51490fe43eaad61ff882a208942e5178e5a19c885e13e87aa3f1908e9e594a28089495ab5e71a4b583a24dd83b6477a04e43f90fa92994a1ab4e71a4b583ba51d83a24dda1ce3b694aa22a878a9f6425f0708afe0976acf093833e0e1671b9cb94a12becafa9c66acb0a5a295932c29693266af249878545ec6fa1a046bf45e83b20e791a11abe6ae1af86ae7aa66af6e7869a6e246cb11c849673d46a74b092ae9ab93291a8eaca1a89b461a99c511a8c6ca1a89b89ab2dc8e6e986ae7b06ac763c89ba7d96ac326589f5aafc03200f81edaadc01eaad6abb0a4a7a1aadc156a776ab33b69425aabc3d20f5877a13865ab96a807559de82a1158cf259d6aab0558539aa9c4f213980ae118658326e80ea960895d010c046010802e9296aa344485aa82d5fa30ada1b1054c31a0c580a601e8151325c3d23259061752de5e752848211f846a7e89902726aa9f01f8405aa6c15614a425f0ada18e0e1825e0cfa1f5aa5c3260ab88620de6a9330e8a0a2b9a8e9808e93630d8b2a316832e813a1929bfa25e9d9882a0698a12808aa3a3046a8f026805a08080e5aa2ea8a16ba8421686a8b021911241885aa32381561818539a76c0a604b801e07b6553954a9d9aa1e7128de6a830368aca00367b714ba7b614d46e311e86e1a9fcd6614d69b70c3831a0a48b822e282baa6d6393316832e8e46a7b1d4841219c9cf9a73e9ce5ea6a770a48359a9cceee93b6a6f1dca20da9acc2e3056a678a0a466249a15da98ca962a789a20796a5f00b8459a96c5921f1aa1a1a3803e9d66a57126a5a505dc14605d6a5302885ca1086a4f02b84be04d6a4b7039c661209bc56ccc6b66cc68330cb838d954ea4a954856aa0c6553a929a0a160a551a92c586162857267d69dba92a9da65c858e95469db15ea9d9a92dc2666485767216a47845a351a90c03a00d803200681de9278b25a8fc8ee7fa6a3b359852d305c32e3056a373918ed1a8ce112391853a3598ec19c6c1c29c68be22fa8a9aa8bcb920e16a2b32e8d35a89c7728806a230ad8391a87ce6a3b06a031c2aa01a86c02200787c61648536329868da85c33a6036a130168a3aa83c9ba2576a0b1f598b9a81c5969f96a0318484ba11469cb02d80be2e683061e166071a0868600c8c9e1185b8f6e386ce6cc55c335a8531564d59221c883e5825593564885a57055eb3b68ee257a65233b8a9c9557e5221e153b355793b12a4cc0a2a463b7229a3b58c5ce3e8c5652b981a529) (ReplayFast.packedGroup 6 0x212514f0ec90cd430d0ce0e690f542ee8822c88c4e1e58b2e30bab22a1c832e43b839e43d4bcf0ad8bcd2e8d14e45a90ba455a7062e8a4e240790029c28186452a0ea8c190bf0ee90ed42ed16a452a47642e83be43050bb45aa47692e804600e81ee45287960ee83be42fa83242e832eacd838592ed14a45aa47692e83ba0ef90bead690b992ec79632a8c3a32c8e768e490bf0eb83be42f64b37749e561539f8591de6e6454613f2c4aae983ac3ae43d4c7f2c88c7d75dc8ce9c65b7730e894e255a9f56ccc2ce0e4551f233a0ea0b3a4b1546db761a786b26cc55177fbac1a81052ef4bb9c166fb854a660550f541ab2e7a455071ae9e91540c35284f54ff12a848673d54f70ef928952bc1ee8105303136aa9d4becbfe2fc8b994bdc10e09852ef4bb856e1559d754bbd9fa15099d536ccd5696d4daf36b8c8236c52df9489669485cd8a9e6407326e8071480c23a19a512f350a57d44acc2e41e5127626902308798210aac2aa3bca35a40850df67c997a15099cd408c2aa3bca4ee40888a20cb8c2e8d3907a2dda042ac3835d0aac88e2289526b0b88a244992fe40888a222a90de408889a22888320ed82aa48051272289545437c3b648542ab3b682a9408c8a24088baa55150db92986f1408ec2e22388a222a88324088c1e44992ee4c090de4368e5a19c880a3b6a3124298fca42487aa3a184f64be8d72808a6fa4bd92dd449c8aa228954e4088eda20ca31242c902a38d8e562e98c1e4278aaa228888e0aa951e44b912a808a476545a4e254651233b6954d408c89a22888aa5438edab0b889a22892ea2e9888e53d91264488c1e541832e813a4a6890a02220a94fe52b9502408a79d540d1264488c3e9388aaa92e9501b0bc8a29119541922e48a4186c2b0cba3dd9e2c92a38452f738da2aa42990929e782aa4bd64bb9e281c292e6c27208a3d1b08c07e04d63b3138a3b213c6c1f21982ab38d82a93a7c87a3a7610f42b9006843689b11b9e2d867cee6a2642ab88890aa3ed82aa19ca19d849c08a8496c1b06f88d99cac2b69ca6c17234a43d8adce3621ea2b5063c18e3b5ac1393b94e9a91c39a4b8621b30aa2196bcdd226bc85e276b4f7b3deaa458e5c91a78751f38e591f62b191f1913cb369135cfb6f186b273e46bf0ab86bdb03cbe635b6c0bb029e2a747846a7186c0bb029c1e11e9bcdb02c46e1249ce98e3e672003418f063a38d614d89661b846a6146c03051a795affcc9e392868e1ce6a0f38e8685535c062a83537f36d8d6d063ec0253594c60638ed6affabf24df6bff9478372aff6c07227a802370a361b00e51e4b894d6afd94c60638ed6afcc8aa2506b9b748849a738651f9cb94e990bdce66b385e275c61ef1c2a655445c07a0a8497f022897d394c8a20b246bf19c8326202a1ed063c6be8e3ab9a063911690b8e5252e93829f4874a06394be445942e104887653083265308e5a947880a3eccfb21ba6b9b06391161e0642f0cb88aa88a878987cc3060bd8b99394c6be8e388a606394be1d28ed68eda3ba8e2893e3948c0e2e58e321ff838a4e082ae530a51e87c61df0e4838e2e58c0e90b54df2bca345446cc9e34d46bf3b5818e445a35a1e243eb0e69289063c18e53187724b8818e531911a0fa86bd446d1fe0e6a1ce4e046bf06394c68e394ee3b58e462278ec630390861dca3fd063d4d63b594de06388ce0faa35a1af43eb3b5a279063d11650b8ed6537a8a652e863e391a8023b18dce2f983ea4e0885287781f20639ad10face463b18be6a2988ee87783ea1e45117445876e1dd94c6afc92e1445d11aae69115afcd1163b5a27aafc511b4458ed693b955d445d4ee3b894c61de92e21bc911a445ac02aff638f8e394edb00e4e60ed91fdaffe3fe53b6bfb30b8c79537cede53c54d73b894ed532d4ca2ae94dd532d4d62ac94c9afdc3a24e06bf30ec91fdafbc39e4b86beb93b86f1af9c09a26e80e69158d1da6ac7ba1a14d1326c895ea6a8d11a98ea6207c6be32a68de5af7ccde12280a2178a5c9af6ccda346904282685e640b68678bfa865af5c48e973ccde26ea5ce40b407301c806d109c09e337848e1096bd330ca4d5af3c0aa0be8129af2ccde9726bc70bf8791a1ee836a1e6bc3020a355aefca3208b925daeee83e9dd6bb728c925d8e6c7ca38a868d2bbcbba2bba39a8d16bb30d6a3c624c8ec5aebe2c60d764d7023a4d5aead086303a2d9a99c11a09467db229a7d9858e1623a64a3f2818a3d29dce3629d644730d82962edaa65852e72e4a24bcf8108c5a00e8046328929e07b48bb22ea14929dc26e368901e400a1862f38a758bde4468bd6ba701f830dab3c2b6863aace87d6ba315f98e92d4cc1a2ac8b5143ecc3a43e6b9f89f8319ae6ced68d66b9730e832e8c6835d3a8c86e3688e5e3a86b9330ea621ae3cc3aa498a65ae2e4c687149cb2e689ca0c6535b9c9a78d471d1c651083aa0ed935a8a092c9ae1c3de0f58731ae0c34639a88c21fc6797089816d81fcce2)))) (q (q (q (ReplayFast.packedGroup 6 0x5d94b2f59e83e25d8805e125a79e3db901a2cba8725d94b2f59e83e25d8824601784969e78f6a3c78b2a339a8a22cb83d6009973602780e626b89b6abc975d0f8d67a0f8a7c65d98dfa59e83e29f197665dba89a08597725b343e359e84968db83e2169a92e38197655dcd76659e976e6348e0e5dc692f8db853e0f896aa1698df291a976d9f1e36e0f8a7c6169691b039a8db002816d634c05e125a79e3d88f9e3d7a09a8db853e1b09756a2098d25cd975a1849ad9a28e36e0f885a5a26c05e125a79e3d88f9e3d7a09a8db853e1b09756a2097361328cf219785b21768e825b36883173a965a1fc5b21976873125a7fb26f8d1d9f1cb2a26b89ba5d78a4aa3267af336a5fd9e7e36e14f9fd59e6cb2a2cda5230bf91154b7d2de94896158dbd74a8db856e5aa636f2ca94e92cbcb322cb8cba8db671b3008bde0d7670b2308ef59b9c09a08580e59b4d68e34566bf3008bde0d94ad72d9a7f91fac95e1fa8ad59aecf2a05c668730c8a613d0e97236a419f29ca5e63df8f42067667f26d8a324758d3249766271519a5d158e62699f99c615899f599fc58e1599d71989da0a761855e79365d7a46a6ba1529db196fe91a78c5bff96f856e15f854a6ff65bf96f999215099e596fc54e15c996d5c8c56e15f9721960c9be91a657f41090468268f2a8a3800205f655b2caa7c5011c03a01181e5938caca2b1928d92ecee258c647730ea3293afcb8e3af8a957ebcbe22a54a2f28b9a767eb8a367ed643b26dabbd2a3cc522de8a8e30452df3b792dd28bca2e7f18a326a44a2f28b8a3a6a05e9305581e56cdcede4a5508b235a89623846bb42286ba1b186c26cd550f7a486aa54346bb1ae90893e1cce23e1638f26ba355801e006235610735185e6984a10614163871f7a6d18dec05a08b80e513fce3e13f636b1c6861298150df437a36a703854a6f9636b15b855675b63170d1a36987bc9ba01b61df2e5aae553ec83653e61d3018a58186dc05a98961a716482e1455c2424554a3f3088a3d4dfce664df60eb22aa1dd822ce46956600f15baa55053c54e0535d2324babe96f3c61687b5bc71bea9a9279c4de2795baf01faa4d6b6c4ca99f5a8f182aa092a4cbfa2a45a3f166a939288c16228855c305895c1683e38621159bf9af8845665c64618e94c565ac5fe3a08c9a96d595f358a87d5cec85a5ce4e6f39ba315651db521559955634c906822498b30e8c3626258a7186a5bd053c5be053a65d614c47e11e985125ccc3225c587b61e98a6707848272858a711d846a79a587b7549cea1269bcd61bdc6a15f9979617d85e61ba00e12b84aa61e586f617986e73884b2748585f61798a611f848263458a761798961239e2d617c47a122848662944a3128985ea92847a1229c21128d946ae684921289ced651dbc66ef84ae6f4585f11a8476a26516f0f6a4821aba68614a803a07589fd0e2cc5a3048b820e251436d19b2a6539b4215f818d1abc3da007804605589fd0b8c3fe82d8c8e0078535045c82a52c83da31686ae9209142aa6815607881d606faa7e14d88469a18ca6355811645b868e0cb9fee394a2822e086f2304951a30e808e01f84ee6578d325468b26617995a0b8994628b8a361b19a3d617d85e4a2595f055aa9a0f681e22118e52a9f94b20cb8c5a7fb8b823048c3a590595b9eb91962b29335651d92628d8a3a6eb5927657869e656585f455a38d45bcc5a0cb9fee30b8b823044a3f2ad8a3d045c82a450815614d8d563268c8e1aba482aa681d69a1a5960f6811624c8ca6323a1ce1a483fe546411707888462508e12045a1ce394955d045c2b634d8bc20458311455c23e0899a01450e8321abc82a0aa88a2226892624aa7ea14baa9a14aa50e3238ca6007803e1a486ae83d9141453d14e17385ca651514f66f85da64946af1ab914e15c858a6689a0e17d9929453d14e73c9e8617d9ad9453c56e66e85ce6a346af06386ad450d142454914e0639bda1739cb9454dbbe70a85f66a8514f15f996a1739995450dc266f585ca6ac46574788eda476441b106865544ec60e9754de30b3a8590e5cde20e54ea72348de2078a2f60e58ea68de50cf433a1a544ce2d2433cb968764c7f222a1d12f3cef231f48479b88bce45a90ee21191420e883ba43d914a2239fee2dda70e45850c30e890f52f3e6c2458484721191562f3916a43390f69b890ee430a1ce44e8e5a9b9a6fe4549132217914e45b8eda2d450cf2f3916a9b8985d430c3b64334bcf211a86a43b88463bc8bce89e90c1749c2b690e58431dca92d52bc8a6a28514f873a1b222a8eea2dd89429c3955d42ede3616d9d25311c4d6a114bcf211832e31687962cb8c2e86da8712e8cbb2933484b2f09c95211d14a211916a21290be45a98420ef90cd211d14a2128bce43b8b1aa3690ce2e888452f3d14a2128b1a4534b572d58c452e8cbbe2f3484b4528ba242e884a52ba8da43090ed52bcee6011803a8d38b722dd813e52b484b30b879632a8cb239da392) (ReplayFast.packedGroup 6 0x59504b4128665b1ad886773a88ba209cc99f3d806698a88266b635f8d79dd215d99e98d7c54a1519a6536fcdbe188449f1279c7270b84aa619449f12798da12498ad127c49e8d763fb9f3a3faa229e558fee3fa1519c2db19c9522558a962115a47b19ac6a67c857a6916c6b163857678c6c677879a3615f9ef9b18c2e64ea93c62199421b10c4d225166cf2a5a6279658dd65708a99539c15609654db0f68dbe62e54cf3868ce638854cb53294e65368ac65336547254a6ce2115813604a54615a857666658136999c8e15b9e5536fcdd62118dbd220ec42220939621b94215fdd7f6120847e60457f75fd84b266d5dcb5ff99a21239a05158c562b189dca152a625772ec6277285766796c6315e857e15399d1b17c5ca7326c5b3308cca9366c5782dac5301f8251b13c3e694166cf2bf8a9988fe6ce88f6c4b01fa7e5b11ddfe70c85727a96c4322093c59b2e32627f5b8fae19b8e211a22d88fe6ca7035bffa16874209ca23d156dbfe1566a9b14aaa9ab0fc15e0e16c3b1529b661a79b69b0dc57e75a5b576d59b5a1ad9d8d6d5c6c61a79b55b0cdb5e6d4857e6545963658854a1599b6d658d9561539961b0bd912324a83583fc52e14a8c8e83f6b479f9a5bd975eb0ea86a0f596fe5d696f59c7150856e67a500b70b9d8a1559a11156d00a156858aad1455b65c855a67166cf9b39be61539c695c9d72615f96f9b06ccea34d6bbf8458cea128546351899f95bfc69e5bf6b9b6669c2e1529c055ddc57e5dd586f61b9c0dadac57e71a6b2facb86c21b19b45acbdb9e1b59c71ac3cc8e324a28614d6af3130a0e5abbc07e82d6aeb1a18682329803e14d6ae71ac9ea59b2e6ca75b6a9f15299655fcea9e15c857e5fc6a9f618856e6056817091821664f546369a8572660545772d857215b9a914d9c0d64d9544f845a639512e4ee8d682a150dc086a0d8c924184de392082ce0e48de2aff8e8150ccbe6a05487b21e943250d8866512487b21e886e217945521ed44e21e9461a92c1060c3681f3018eba2a96687363a13e2c4a95a16aa0eea09a685890e22e88ac32e89055530ad831153ec2aa88a500b6ff9c26761855668246a71a9aa4a40283b60e693e1402c6a60ecaa4921dd00aa07483720d94fa554885e21d93b5554d5524e96a872dfaa85a93ea4e1b0869e7026a571a799eda93dc0e1ac9dfd2d1cc268368b45a92c6a6a9283ba0e791b9a92d2520e891a98c5c8c28c56a2718380a62a2824e9ae6a1301a895d9aec15607b4f139ae8f11a82cd461798505a7dc48e17981b9841c14a11c855684166973b7964906ec05a06e5a8f0f69a8e9a5625330ca251a7ac4c262969d3332859e64469ab153821616f814e8f2e3ca19763838e08c71377ce623998dde92866f79bd9ebd66fdf5266f9ec1a59c3d60f68621868ce62399a1a29284fb31d486723ec59bf1e99dd13ecc85e1048fb1011c95221199be0118dce2a9693ba548e1232f8b3da4bc76e62968a30088131a26c2bea8968731689bea06365cb0288cde172a5c99f1e1f60c467af2eda0c19e7cc66751679702184059c6d89a1239e4997bcb36ada4ae32b8a251856c606aa65bcf17faa995a6c5ce5a658d332faaed5dac20a176865d5d9c6da1e3575f200865d1b7c5ce1b757573cc8232060571b34f8a3a35e56975c6849a12596955c6d67212c97195d4c4825db574b12e9bcd5cdc60a16497351b8c5c61b857371efa50d5bbccda12b8d155b5c70a184a6495aac4be98e46df11e86de5a6cce2107567b351947e3368f96538cfd636954973e48f329e554939878f9151fc5c297b49671708d461418f923cca1590f8c3e25bb89664c083e25bb896601f974a2fe8b322ca8b362f7976651f975e5aa94969e684d25b591125da8a6628e949212086b65cd97521bf8689525d67a0f896ee5d997565d284ae5aa947e5d78bfa2f78cca5da8a6615f8a3a52583f2538567b0f896ee9af89665d5807e41884be9c6869e5d4547f2ca83e25bba0ee25989d28c2a6be2fe8bde298859e80c49670f896ee9af98d25d5967a5d2947e33084d68c0a0e650fa84601596aa14f859e5d796d608a976a28e8966534cffa3cd818151fc3e25bba6be59e974a5d984b25aa947e14f859e5da94d25d789baa848a3a3fd905e413968e34654d30f896ee2fe8b2a2f7a30aa7aa0ed51fd7660f896ee59e8b7a2d9a0325d789f626e94d2a0f947e5b554d35d796aa5d28bfa2f7976a299857e5a6547f59e83e25bb98d25d5a0325d789ba5d284b22ca807251f94d23fa86f212ea09a577973618d902d634c3e25bb874a63486c65b5671b2cc8b362df8b821a3a9d21a2636f826a8813bfe882173847e3bf63031358405634cb2a2cd8b822d980860c682a15dcc4c69a3576f337aa515d8c082a5f575b11d96cf3378d192cbcc028c043e31b097560f8a79a9c643e35d2967a017a36e14f86c25d584969e78f5e3db8f62826901a3e783e25d882462cb976ea20865e5cd85b2175975a6b6a7ae)) (q (ReplayFast.packedGroup 6 0xfac3eaa2b91e54a6ccbe8368369104d56654d841251c51e747983ea85991e60faac2658583ea0ce929a5f5ad65479c3ea47995cd5f5c762b3155cf0ce929a7f9554b1dd9fe552be96a0d651e70fa954a24f8886795894647997da5f894ae1bc8c36988ab32774a79e55154af52b8a79561c596862554b8cb9e554b3c21e6c443eb0fa832e8ba92cd54be09a84b53679639d454c6cb1e09652cf0fa832e0d992b330d96614a8cc8ea11529b85f9661489c5ce7515187ab19f7d409cd66aaa501306f82592f5ec1e4894a03573958621795490fac3ea2804baf461931a03692cd064c1924ac80da4a641930349365062c19254b818a065924d064d1aa4f681924e34a2b0e69255280ca0289ead4a93ba35ab5a928a0ec92bd280ed6e7f943eb2808c2e8d6a27a8d390262eb8a2a0fa8946a12893d0fac1f26c483ea4a84a2b8d38bae5064a0328a8bd650795ca79597d65f7893e225a32e280964a3de9575280c32659a9582397a22230890a64048a02281a7c2596632f4a382326994bd72209f5223a9e56251870a1db9d462f594a552bde562f5ac7e7514bd7120846a11f9f7eb499c8d28acbd628a52a346692a24bf4bd7867a27a8d3aa722dc94ae07c9b12795821e4a24a2b5f597de50795ca0c9a32e24f9e5620c88a655196469e78c2239687b63f48fc62f5908e28a9a65b5be72e5986d6b0e7ad4db59c7867c06d634d3966a572ad5fb0795819e7c5b616f85c29e75917355a8266458539b56e75e14e6d5709e8c11b54d31e0e69249b53e4ee4d26d4b93b9611469c84246955b73089ad520fed4a57e883e56d6d4b2168872563603ba09a039b51c6067d46d433598e75a3ac6aea065ec784f8b02363a8eaa41a0ee1698a0e06faaa9536d4da358815e7b16d3f0988e0a9546d3b11f9bd9adac56eada6d37abba0b6021830d664d9921ac9a2942acafe5964fb73ed91d203792453edc0d603494651bdd0aa3ed86f5a50c81ea506cdf00683eeb376d332238935b4bce5639695d1b4ac86e3686d274c098f1b48da36715de1e15b9c55b47c58a7a26d1b60da7bdb45e63a095679f7e2a79e6c4694b047a949b44c846070a5452d0cd8e2d06d0f351809e33885e6b42c422a5c8da5b41e35616b632b007a329194c652483864618f91d9b40cdfe095632b284a3294b6c0d603692d9480c57e48046bf21886bd893cce289340ef39780ed92dec6692d6bf33baabf1541c74a54161df2e0a1ddb32ce6ab326a1328eaa11a80c0baa8049732ed89712a4cbee2a46cff3708db6373884632d49cb2f089c9848c8b68486bdb123abd91afce5a1af6a23209aa21abfc5caabf40ef21980ed752c4667526c073baac05addc3daadd62cb3928b8e38fa2c9401d0068b0582b0829829b28e03230969932348dd96cdcb226cd5b17797820a6c567c788c8ddd835cb128354a1736e851e2854c533148e4aa6462c3281a2c1377c2b6863a7c5255e1e6a1349532548956b284ddb3778dd9b3ec96a2976bff93b9289811ebfe98e5cc7811834a7315e9771686b27a56cf71ee9875b3cce0609865772118afeb1962c32aba2c125cc29a25c610f1808de5368cda2843a575643e0326436c9f84f8b02b2768eb30aa8e9b3bc8469275eeb2459ee9b3ac412745465319486465106ce7347a45603a6ce300b8461ac9eb261cf6cdf042a3b10aec2ba03c8319811c1de8116b272e6a116ac96b07231ab0552ecd32a3854473228d2eaa948fb7d488fa7c0464f19386461949445193d21218f91dd18dc636191864e52e4637484863647f4ae330a8ae1b36c53200784019aec0a69ae4397234839692088469b2439723483960788b960e46cd7166a7e9b34e35e79545ef6b385ee75c6ccf2348629b32c8c20d187f9b0fd8ba44eac3d8d4c0320aca351344ccda3446cc71d39309011c95601143436dc987678641db0d081da01468eb2c2a8e9b30e09a40b4d6f11a9c7d285ca1635b67c32bfa7c1b2fda1265282226a06cbb3628d2a3886cb72b2a051b2cc07e1686caf1bc89393a7ce363a761a30988e0a16b4e438688e41b2acb12363a13e2768e21ac2cd7eac26ca784f943ea566ca32a98845b27e0eea566a873b896113dec8720c98e5e3de4b5f39a8b5d3ffe27a4a24f7b20280ed2d7c34631688c28b4aa868054a3f28f8ffe2d7472f288a3851cac72a1cb8f79378e1663786c9b1c587123de55532ef9551731cc2a1cd5af301faaa16b2c4a26179ab701f9111178daf21789ac2731a58e75b45e36ad9aca1789ce16dadb6a1ad9dfd6adc5b616f9ab54b5c7621d792d5a8bcc0aa8b6c971a786c2b2364ff93f9eaa1b09c51b24c87a4bb6c8f65d9c0a15f9c49446cc924466c8b1dea31d93fc69e1ac9c7193ee4fe93e6c871a790ddb1fe64a98d8251658d962b1fac8215397fe66899fe6819dca9736c831ad9a29b1fc54a159ac7b1ad9e11b0cd962b0c6c77120976f1729fde5db645b0278cde9166c7377385da6b16be7018abe5951c9569516c6f2f88bea) (ReplayFast.packedGroup 6 0x16f85b66c49d4612f98a52a4c00a7d996ce3319a667238a9214f85568299dd12a4c00a7d98ffa9539f7e69980660fa89d27dc96ce5d88c360208cc625389ae5f89e5608e849a803a46a3da8f6e3d89f8a3cc901a3e78d4a851816e5d68d1a1979b12050814a7518cd616c80a62a49dd20f598ba80aa1753fec00a7d996ce3fe808e795aa068d79a660fa96ce0029f663fe808ea819dd205298f2795822a01689ae5619f722739f7e05ba79e3cb55875b398f23fe800a7d9808e795a0d2699822a0fa89ae57395864138d1e7df60d31199111561d8f26999e5608a800a7d98ffa023805a5b383ea26b95ce3e995863cb8f168de809e44484c2751558705b8142052865e77485b25614ffb69998f201683ea26b9c8e795981208a84963fe9fd672355cf0168f323c795ce05b56cf0029f660fa96ce274a54e38856cf7e1800a7d9894e0fa89ae69998f201696ce0f4808e333a30a2629e5608a857e8539b129619f722739f7e12ca45a75180ba834a76605585aa80c658763c9a660fa800a7d99f865b39e5615fa14e6c4822a333808e262a30a0f4805a25389ae28d81823cb8f16418a03211985aa8de8156025a766834636714fa031853c00a7d98cce0239a6601683ea26bac023cb8f16aa3846641856cf63c805a26b9c8e1629e5608a849696b8ffb3da8f323c7a919002c3ea699800a3fe807e7958ff67e198a20fa800a26b8ffa6999e563fd9f865b389e27df894a8cb9dd20f2814a37c9f8a3518cda853947d8cbccca355a0bf1658d915b3de566999f7208e94d214facd299c9f7e387a5b296581466c44ff726ba32ea84857e5328ff65349226082905e7dc814a256db122569dd13fec00a69983ea26b9c8e3fe9f8679598125349f722789f7e803849a3db901a98754d301a823a5b3522701aa0be2574ffb723806a26ba32ea84858a3fd8ffa4178f36060817e05281467749b1225682367dc495ba89a64e7e2400b25683ea26b9a6663c9e5608a92265329f86002acd2ab194d227c400b69983ea26b9e5663c822a5329f86489806a8d9a5867df84b29e78f2e851816e6c4800a05280e67748f22165a596406a5ea7e2679f12c834e987e5ea96acdf27e2658769983ea79589ae63ca36608a94ca3819f858d9c9ae63c822a01a9f725b3ca328d98181534cd3295254cb01a857e28e94d2a8452276999e5608a806a7239812125807696a8f6a002a61d47dc48e5b351f302183590fada6679591f20fa9f6683ca2ba020a54e72398129cb9f7e019a00e3da8f3285194ca6c49f72093a2d50fad1f27959a6647d83ea01f9226628c53e9f9522701fa79e7dc8e0637c9f7e7e2a5863c98f328388fa608c98a26c480a6489a87f0938131489c46612f922619758a333298a21769dd219785961198401961ccda01f806a8519b12029824e04c846612f9d46173823205ba586197679f01aa79e5328f2e3c98ff2838a87e7df89b2257687f37a9b7a7e2a49f774814a51f43eb47d9a6601a91f279583ea31797da5f89c8e604a3563da8f623cc8f9e85194ca6c49f720938e0637c8b267df9f8a2a0849a08c865e5c785b21759dd24a2a01e7d48c368e163577238076803846611a9f7e7518cba33c8d35532c23a9e7818147dda6601a91f27959f8615f8a3a5329f7247da3567e19e5615f806a0fa8c5e2c9a49e6c4820a8518f363c2971a7e28dfa3718dd67df96aa4d9649f01f80a693684da04c51f76999f8628e9e5615f806a16b91f68d5c1fe060a1fb3cb8ff244351f77e18a3a795857e08c91f5532da667e18a3a795857e01a91f20fa8c5e08eab320609f8a3cba0aa3fcaa1226c9f7e33993026999e567e1857e72385ae01d94ca119846a375a63a75151f387e9f668d598f2795a1fa7d9a0f27238496604894e47c9a66016822a5f697e216ba5ae3da8f32851816e6c481420529dd20d6a8560f6808a30d828e927831d87ee1fa7dc98f27959a66a1f9f86ab1ce0637c9f7e6349f8993cda660169e5608a9c8e604849693c8181a1fdf72016822a15f8a3a0608f2e3cd8ff23c294d65c69f7e37e9f8987ee1fa47c55cf002a37947cde5669998f208a97da5f891f25739f723818df27df9f8a12c971e77498d27d9a0f2a328cc6723981230da0da803a2620da8f620ce8f9ea1f9915634c4b208a971e7748d5601689ba97aa45a411904e7518f623c7a00eaa39c8e6c4859696d55cf7959a6608a95ce7d9a0f23319c8e83686d66e955cf26dabb547cda6663c805a795822a0fa8c5e5f697e27e1857e47c9f722c995ce7d9a0f272385ae125a5ae3da8f623cc8f9e851816e1979b12050814a16ca4da77498d230d831d573d8f215f805a08a895a28e925e060aac63cd9f7e3c28dfa5c69f8947cda667959f8615f822a28d91f249785ae26d95cdad3cbe2a4965b326ca5b1accc182832a64d96cca3296c684b28eab4d8d5e8ca0dba3559e7ca3628c9f86af09f658cbca3628e9f7284bc9d27d957df3308d35573e0f27d951e7afa8945))) (q (q (ReplayFast.packedGroup 5 0x1f80ae12f8b1204c44237e1800a1d6817e5b39a663fd9e5615f9f7e2898d3e336a64e415905e3c2a09a83890163cc8faa6349d4612085ce5d4a07e893969a369865a19784226c49dd229b884e07f8096055ad4607b58d301f800a28980ae12f895a04c9b1207f814605e4ff71d69e563fda12d5d8c53e82d56cf05f93021d6495b029a87d05fdf86795800a2899c8e15c817e7dc895a50bdf7e480da6608e8066812a00d47ecd4216da3bea42495b7e19e5605f9f7272385721d6800a2899a6616b8a5e08e80662768182acc8c323cb8f367e28a6282a8f0a284a77235e846a3509d468e79dd11a8cd42825814d05fdf867959c8e15c800a2899a6616b80662569d461a89f7e126a00e82b8f6a34f8d423cc9f8a774817e050a39d256c06679585721d6800a289846a7f58f5e3da8f6e8388f323c2912e25646a31d689e27239e5615c80ae99984ce50b84927c086fe3c486a1256e1462564f130bfa5351d6de560028a2663c875a47e853e4809f720919a668d78d565b39f7e12c89be3c49b12965a5b67e29d4617381b93c4c05a0518f12aa356cf63c9e565d8875a47e853e4809f728d7aaf275196ce11f809e0029a660168246289a8821738f763dfa09a3ca8f1e3e681728de8666050814626da18a6c49f66181a0b213588f9480e5aa0029a662929f66634920147ec75a63c9e560028a2685d9f720919a6601681823cb834e47e9f7e12ca7f9915c5b610851fb1d6800a5d89e5663ca176699805a2899f7209181823cb8f063c9a0e237a9a6663c9e567e2a882751a49e7e29e5663c9f72091859636c9b12095a9b229c91f98fec42216d9dd185dc00a2898a4a7d99a66018822a0608f2e3fc94d6480ce067df475b5d898f2795800a2899f86699805a15f822a0608f2e3cd834e3c2a1767dc8a5e5a3875a7df84b297f475b699857e016800a289822a0608f363c28f2e0d38f063c58f323e9a1767dc968e023a3fa751809e11fa60248080e21d6a3027c063fb130943d85dca2615fa64e7e28dfa7df84b29b4614f33f8d622a2913a319a11237960d379588fa24e94c55d8d8f20028a2693c56cf37a9f89573c9ce83c4ffb7959dd28fea5d9320c49a16d8cde5d69042411a09a3d884220009fd52a4c0629b9a45697a450716d8cde346901aa4243eba20a972893400b69983ea26b800a7d996ce3fe89d2020a54e7dc9f7e2a4aa06774814a795823a834acd29679f8a561865e3e88f9a0d3a0e21418c823465587) (ReplayFast.packedGroup 4 0x68817e1d6807ea8144232138f91068c6a27dc9e560028a26723942e72386a27dc9e567e284226c48222068a58a75141a31a89f727959c8e1089b120889f8a1d68cf299984ce98e81a23fe862a124870a7c041a37e29e566c485da1a89f7229c82220028a2617e9f52699814605e8f263cc8f3a4058fa60688dae2168661108c6a27dc9e567e2800a2898422751846a1739a66019823a5d78181108df8a1d69e560028a261089dd2699806625946a31d686a205f807e628817e96a817e1a88cca1d6807e0029a662929f6601a8a4e2909e5628997da5f889667748d56165840211984be1349d4683485ce8e1853685681426c4820a964496705289651a8c17e00298127239a662929f6601a9e562898ff67df86a28034ff705f800a6049a662929f6601a875a7958a26278a3561a8d7563da4423133aaf505fc75a795800a2899f8605f83d201f96ce7df84227dc9a66297857e08e894e3fd9f8a1a89d461208cde96391fa6c49dd2029913a0d2a3dd3fde64eacc905e001884f3cc81791a8df8679584be6298cfe6c4a63a1809dd292c86a1108df865b39f7e795817e1d6800a2899a6615f8ff61089f8a2139d461208cde47e9dd2a899b12415c20a963484f)) (q (ReplayFast.packedGroup 3 0x1a89f72068884e01f8cca1089f7e290853e100846612f84d2751895e7d98a522919a668d7823a9659b125d485ca8268f9a19988fa182a3869fa495f33789b23469042411a09a3fb97522579b12000a5968fe4a4379586a27dc84227df884e068817e1d6800a2899a6608e8a427749586052817a3c98f328388fa63a5865e119848212b9d467c080ae99b974a1bf99bd290ccca01f859696584026c484be4d9484f6049c8e79584227df86a27dc800a2899201108c1a237a817d068c17e1d681a214fac4a60441a31a89f727959f8a0028a260689dd2699823a052842251f41a3) (ReplayFast.packedGroup 0 0x68cb264b7a706526417f26fabd9002c00a28997da5f89e561d6817e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,34409087036),(3,14315832778760),(4,14311925769224),(5,7081983121665035268),(10,28505354389),(16,55933067),(17,34276727966),(27,43505453572),(28,22279221422601),(29,20075359784997),(50,979322498721404693058692),(58,9293627408785417),(59,4512335069474330),(63,27026076295),(69,3483441563472314004),(78,13766483845257),(79,17626476142239),(83,20493046666767),(84,1995749850968336708246),(93,4830535838628321796),(95,3912691729845769),(98,3717733470827479055),(99,45154860),(100,3608801554493612553),(103,524930602805904386298886),(104,162549511983052530736529444249729),(107,3735817411837107844),(110,969752721797568010761),(115,3735817413582200452),(116,3735818307338051204),(118,1912738515754624294532),(124,14179607584911),(125,15146256009371),(151,7296518385906321),(155,12393708111568457),(158,31590016667),(159,12252776573075),(170,25954172462),(174,14868143219335),(178,7507628380734623),(184,12804953034917),(185,4583551327031819807),(195,24736245896),(199,4006951485453719178),(208,4618242835773677588),(210,6838640511356036),(211,203625),(214,96404),(219,55933061),(222,10066995192540174),(225,21381065870),(226,8811238468959898),(227,25543128206),(228,25543126158),(229,17546997218948),(240,34279888073),(248,55399466),(250,3912760048242185),(254,7499696068109),(255,30646816933),(256,15691170269828),(257,31316855428),(258,6556823552086183),(260,2069500516304773218343),(262,302730401320684568190982),(263,10351222040580135),(265,20217633197577),(266,10351222040579590),(273,4438239663630396551),(276,12530342776454),(277,15829952975015),(278,15828877659782),(279,15829951401606),(280,15829952974470),(295,9019865685884969),(296,15967658264617),(319,4457805617201508002),(320,6597816280586419758),(321,979571484398063472679),(322,10492441101620749),(330,12805221734026),(331,16105367754923),(332,16103756617354),(333,16105367230090),(334,16105367754378),(340,8175716446294061),(342,31720032301),(344,31724753965),(376,1097289192778657041242128),(379,4294053208595128367),(397,11980312183345),(403,11979775312433),(404,4041358911092064817),(405,4583550084989603856),(416,25012299410),(417,32529542323),(418,32528492178),(419,32529540754),(420,16655125669522),(421,1154648567874592772),(425,15418974089360),(427,25546276491),(430,25281251476),(431,8116831809055),(434,9018623878515209),(436,25279678612),(439,10351840919839271),(440,10351223251427879),(442,10911423485731878),(443,15972897474601),(444,28504847017),(445,6903986900071895574),(456,4006810751191576243),(458,2051487105161052909223),(459,2051559162755627710123),(460,13081444705446),(461,8811239547181722),(490,11052161512006698),(491,51304497719),(492,7085277397200020),(505,13081982624938),(506,1461915892652974084),(507,150285),(512,156429),(525,6768205737049151),(527,4582848052438531615),(529,105667),(530,8986473002528409),(541,1182753896725522791618731),(542,4582214044959669800),(544,4583551325974347839),(555,1088250721305269230191770),(558,15487026937497),(596,62490254),(597,2356471823832537466018),(598,7367300248048260),(600,32677140652),(601,2002275620002470404),(603,55939717),(604,28642194053),(606,15696548434117),(607,14595962014357),(608,15695473642116),(609,15696547383940),(610,30659676804),(618,15833181032070),(626,2273154701307704062614),(630,31328406153),(633,16040811896969),(636,15970888681608),(639,6838846670838916),(640,2346778279450777272383),(645,8812342414243501),(648,27702433451),(650,13213483679257),(651,9023445019983949),(655,2310140941799021073),(661,2032878054890896442522),(663,31730014916),(666,14937676148390),(669,1182882868545022357039),(670,86056),(671,1356446416869584292819982),(675,8811239142405263),(676,1025688345957397175817),(677,16383207118022),(678,14321487285390),(679,16383207117966),(680,16383207115918),(681,16383071587470),(693,17209454072986),(695,31998188233),(696,31734472397),(698,16247378778769),(699,17624188952265),(702,30253334161),(704,59087561),(707,14250881662618),(710,59085457),(715,55408788),(719,29584632516),(720,16386427818669),(721,15698295625928),(722,29046966420),(723,29583837332),(724,1182883748497923013679),(725,13449243308634686),(726,11052161374640666),(727,9024752302782111),(744,55939780),(746,59081361),(747,1848139093323991232521),(755,30249661073),(756,8175441031532585),(757,1059491344459233363767824),(773,29578589855),(777,59091652),(783,12393708111573072),(785,16042288302741),(786,9021516839714896),(788,8142461599575702),(793,32125832847),(795,17622442815696),(796,30256771280),(797,34418833624),(798,34418833616),(799,25953136815),(800,1894048491457236517),(801,25234301813794),(805,5922332856618116),(808,8952115276639382),(811,2051487104196962504871),(826,8213862748890262),(836,3912691738511876),(852,16314218419850),(859,1921853866328222618151),(872,1182883747260702948399),(875,25168269057070),(876,16309646347919),(879,4367519556364225698),(886,4620673727438872226),(887,1995748864086720455825),(888,6697699688140959),(907,33619044018),(912,9024753373904034),(915,17487959280310),(916,7507628783387807),(923,63796919),(928,15828877659791),(932,605636479971939107771462),(934,13449243308645438),(935,2310318100881632815),(936,13449173369910831),(937,17551295594138),(943,8989016565060799),(944,17626477227246),(945,17626477227198),(946,17626477223102),(947,17626476174526),(948,17557085609150),(958,3842390094796301),(959,2001853407536357385),(960,12806297311397),(961,203559),(962,208749),(964,7049610108670598),(965,203529),(967,207625),(970,201485),(972,207629),(974,199439),(976,10387031881980974),(977,181017),(978,219929),(979,211743),(980,59087553),(981,59085505),(982,219935),(984,201509),(985,30783661714),(988,5316783586016496644),(990,8813154168351),(993,2001501219681225225),(994,10524531889821712),(1003,211767),(1004,2199871742325576218),(1005,3609646665553687049),(1006,30120426648),(1007,203577),(1008,204601),(1009,211771),(1010,213819),(1011,31726066340),(1013,208751),(1016,222017),(1017,34418833609),(1019,201541),(1020,203589),(1023,34418829328),(1024,211791),(1025,29216401035790),(1026,9018903611072557),(1027,207697),(1028,27963244177),(1030,208745),(1032,3391712454533980680),(1033,17273598858895),(1034,220001),(1035,20217631100425),(1036,9439381952926724),(1037,16654183782027),(1038,4439367835568381575),(1039,27983080883234),(1042,12705962959327248),(1044,15965241806889),(1045,3697732239498765),(1048,30645766788),(1049,16448427742887),(1052,13689750181400079),(1053,12530075127439),(1054,30256766657),(1055,27835850385),(1056,17617465723008),(1057,34273574554),(1058,2365695228162574212254),(1060,213885),(1061,1792762621681473227908),(1063,605636479971047367548990),(1064,1116585245166032083297414),(1066,15421252354126),(1070,4293912191932849707),(1071,26212352577),(1072,26213925401),(1075,34288006815),(1078,3501596838788940934),(1079,12667243753517),(1086,27565316767),(1091,43515152909),(1092,31853726340),(1093,14588969297033),(1094,32676090024),(1096,17478134841902),(1097,6624438387745288),(1098,59088577),(1099,10492439893397005),(1100,34426680991),(1102,32126883471),(1104,4620001372040874004),(1107,8385307062066700),(1108,4293278740089167396),(1109,54534665),(1115,6697835649908356),(1117,1097658091632858952175647),(1118,13150433142418),(1120,7894102416891962),(1121,2365369490963500667452),(1129,1718398549105181473808),(1137,4041922276596145192),(1145,17622435723433),(1148,49367685),(1149,24753123380745),(1150,1007187698050587709479),(1157,8530935482505890),(1161,2678969353640458),(1168,2346092744527199895056),(1190,4205109460237383834),(1191,48062111),(1192,31585290901),(1194,25550470798),(1196,58833504),(1200,7892177464099352),(1203,4618310455741407761),(1204,7892865466310696),(1205,22588457529),(1206,4581578658210390537),(1207,34150121601),(1211,13079560617005),(1213,27970052741),(1214,17281662946454),(1216,61164169),(1222,52765326),(1238,9024748674442898),(1246,2345768479916733255710),(1247,17555203658922),(1249,28495610385),(1256,28495650881),(1260,8949636802314815),(1262,3681492463885779519),(1290,153381),(1292,128700),(1293,12805891771029),(1295,51728549),(1297,8069890065388196),(1298,17622424167556),(1299,2051487102957728377993),(1301,9023439096537645),(1303,15491464001681),(1304,8316590541527564),(1310,2346201177255962234911),(1311,10492577332614666),(1313,16042560686760),(1316,10523153062433796),(1317,10523152658993668),(1322,13378803286966844),(1323,25278107813),(1324,27295045803),(1325,4294124544271113278),(1326,17623914205841),(1330,3840053633884173),(1331,34421722832),(1332,2854891215411213),(1333,22279223282185),(1334,615279337554111820473136299),(1335,31998186697),(1336,14328713020230702),(1337,27962188427),(1341,28491956801),(1342,13284240077358),(1343,9018623882711561),(1344,8811376984816277),(1345,25279678521),(1347,25281258660),(1349,4582425427141536913),(1350,24742807700),(1351,17626459618958),(1352,34556158606),(1355,10382763206135824),(1359,2346201392622937601567),(1362,7894518365770398),(1364,15483263068296),(1365,566855775901243746072466564),(1367,28502748312),(1380,4582918421183233567),(1384,17480565716544),(1389,13378874560780860),(1392,27291900075),(1395,16039743163045),(1402,8950600209580616),(1414,4583551739885551135),(1437,1021971353181759667769385),(1438,1164148172610763511306),(1440,29970737288),(1443,25028546304044),(1444,55933115),(1445,8177296181584425),(1446,10351840516657191),(1450,15828877396617),(1461,13150294462095),(1466,15349182973993),(1467,24753937347121),(1471,14523743367716),(1478,12814753950095373),(1479,3908838338076685),(1480,8318033647131149),(1481,8318858279798797),(1485,16449640158885),(1486,6768205724679711),(1487,2346201817042747686455),(1490,16449639108261),(1492,20217631886863),(1494,24753123380773),(1496,22591899693),(1497,13219013931063),(1498,5480285985354817037),(1499,1893767015942594575),(1500,6520605427962500),(1501,7436561538898445),(1502,8318860967041549),(1504,13288140271279),(1517,7259960295104138),(1519,4041639275942919704),(1525,7893826718958137),(1527,16042560671909),(1532,8314800073628168),(1533,8174200024224268),(1539,6625265192346756),(1540,17617462034477),(1545,26757124263),(1546,2363746079900447283720),(1549,6838365632402564),(1550,5921439236297348),(1552,34276208281),(1556,3320501219772092967),(1558,3321064861379665544),(1559,15967658250281),(1562,3429009824099616799),(1563,8316178223094308),(1565,25012299413),(1566,8177090298945577),(1570,8670640303840903),(1576,31852922925),(1577,32122162831),(1581,13081712879263),(1582,16448965138058),(1589,8353843111864452),(1601,4511953607518947994),(1603,14872040524421),(1604,30646815381),(1605,2310120247737564355755),(1609,12668313282572),(1615,7328118302055433),(1617,5991520191924756),(1622,4042272605250820632),(1623,2310156276534583319723),(1624,571710386875463680889739819),(1626,11842745355919),(1636,16241730312204),(1637,13217237851665),(1647,2364612604068494342203),(1649,9018898758523429),(1667,66953411),(1679,31859234459),(1681,16243077705773),(1699,605626820571494679295383178),(1709,31853726345),(1714,8354663843843113),(1717,13378874560788540),(1718,16037322251431),(1719,9016975707627537),(1724,12942122764937),(1733,4618380824486093325),(1739,25281507977),(1740,25549422222),(1741,8952320478183952),(1749,12668319115306),(1754,12668313301040),(1757,53839533),(1758,16317833628297),(1763,3483476612014219908),(1771,13766353039497),(1777,16655798596275),(1779,12804953034383),(1786,25277581357),(1791,1755797851649368208022),(1813,3393192122308909581),(1829,8986886527348377),(1837,9023439096535588),(1841,605527382910294641493230724),(1854,6486178854367270),(1856,25544123439),(1864,15487836451497),(1865,13286388871825),(1874,9020278269049897),(1885,17555458440846),(1886,8317003665267213),(1906,8174200023962124),(1921,15418175045683),(1935,25550745665),(1944,4620003023987448376),(1956,6133853018201734),(1957,6697699014376504),(1969,4060712864018939537),(1973,29578589844),(1978,1755833876720207296561),(2024,34276195993),(2027,16384952213190),(2037,20072003291652),(2038,32528492181),(2039,10383794401464336),(2040,31586339477),(2041,30115183768),(2042,25817591865),(2043,49888918),(2044,15413589082655),(2045,30115183760),(2046,25550470806),(2047,34418830032),(2048,4439367835568378503),(2049,8703759729908894),(2050,34291410578),(2051,20080192932365),(2052,16383070510219),(2053,17626474052795),(2054,8388202044153503),(2055,16311526184591),(2056,3844293036322930321),(2057,13837351070856),(2058,13353362459780),(2059,8986266843054754),(2060,51730597),(2061,8847113526539938),(2062,2171499380147937171098),(2063,16383207117454),(2064,41757838),(2065,460271872022596196981351561),(2067,41755271),(2068,27952979976),(2069,8953286335503534),(2070,55679069),(2071,4511425704485265035),(2072,17209454042763),(2073,2309849960699147671194),(2074,8811378329081483),(2075,17209454057099),(2076,7753917499247748),(2077,2310120247737570400922),(2078,63530651),(2079,5378642594998538279),(2080,7190820693508109),(2081,59091664),(2082,9024747328854187),(2083,6697699689193129),(2084,6733227524708517),(2086,199463),(2087,1913118077396995599),(2088,10734259294966788),(2089,16317171194027),(2090,203557),(2092,26486067365),(2093,23129574020),(2094,9436912354597380),(2095,8354807197816485),(2096,56732308),(2097,55939732),(2098,187149),(2099,40963984424),(2101,16247378223755),(2102,15695473642133),(2103,10312394461958160),(2104,199467),(2105,31317905573),(2106,17626462240398),(2107,28506688165),(2108,27432946341),(2109,30646815364),(2110,17205419931314),(2111,12805221734053),(2112,201515),(2113,3908425483557385),(2114,5478597685923043368),(2115,4584082397619377831),(2116,34426681015),(2117,8142874722520726),(2118,28642218644),(2119,8670639898856598),(2120,1205996180605975709438596),(2121,16039743163029),(2122,27835850399),(2124,49371811),(2125,32528492167),(2126,498946417027274514438),(2127,27566103185),(2128,4511425014470614667),(2129,9432784883685892),(2130,40181776),(2131,4620109469126053519),(2132,8354875116201114),(2133,17626477220583),(2134,13150429730447),(2135,14868144796308),(2136,13414058936556606),(2137,49114783),(2138,5660817756474064410),(2139,15973171958408),(2140,6836921314907270),(2142,26268053302815),(2143,28637738137),(2144,3772092912580758660),(2145,211839),(2146,16309915047562),(2147,21380014731),(2148,57768095),(2149,29712019103),(2150,25952075418),(2151,66962127),(2152,9055326151189128),(2153,13012990513317),(2154,66971314),(2155,8989294401258658),(2156,34276195990),(2157,9291426235685385),(2158,17626477198519),(2159,25953123993),(2160,16448428265094),(2161,57768123),(2162,2032643267233972560521),(2163,50687647),(2164,1894190602793263113),(2165,25953136823),(2166,34274623126),(2167,8107686178672279),(2168,59060881),(2169,8989020060222626),(2170,34276210871),(2171,22279221416452),(2172,4439367421650088597),(2173,3500503712831706249),(2174,36133177869),(2175,30256759441),(2176,13837351070865),(2177,8423450695245967),(2178,15212555105970),(2179,28636704409),(2180,25550470809),(2181,25953136281),(2182,34418825881),(2183,26749511816),(2184,26268053304887),(2185,7085412153373329),(2186,55918213),(2187,6838846670840452),(2188,23932512403),(2189,4185966541855019532),(2190,8670227180917398),(2191,8316179056717869),(2192,7507628377325201),(2193,34555110024),(2194,66940575),(2196,16246439517901),(2197,28494080647),(2198,7472853366680201),(2199,53818516),(2200,65894548),(2201,12599194104974),(2202,24607800974),(2203,3754221039612924550),(2204,115401),(2205,67224265),(2206,67224209),(2207,3500503713500958852),(2208,49888921),(2209,32529540747),(2210,13149490731179),(2211,10351428197436934),(2212,55915668),(2213,55918228),(2214,59093200),(2215,16383207119558),(2216,56966798),(2217,4582425770742852750),(2218,26268053335102),(2219,6836922120737924),(2220,57753236),(2221,2292126543291641391),(2222,14595962014345),(2223,3736772694003746),(2224,22962928652814),(2225,7047339814490758),(2226,4457592790163484322),(2227,17626476149947),(2228,17626476148383),(2229,7047339143139972),(2230,17557083483807),(2231,8389854532038313),(2232,17280321821380),(2233,33201667738),(2234,59078810),(2235,67224269),(2236,16448427479207),(2237,9024754719489166),(2238,2143431677812311924868),(2239,33200091784),(2240,31321311876),(2241,41759374),(2242,28507736741),(2243,3826243933271566993),(2244,26268053306423),(2245,17548748612767),(2246,6836922121267857),(2247,12667106699409),(2248,53821076),(2249,3500961729889246852),(2250,7755158359740555),(2251,31863166629),(2252,16247379040923),(2253,17002741966984),(2254,33191962760),(2255,31729226897),(2256,14868151087752),(2257,16383207118025),(2258,17556546616507),(2259,67224280),(2260,1163827537165161588667027),(2262,67224217),(2263,9020141366960685),(2264,2365785021154450566818),(2265,51726893),(2266,13150431563407),(2267,26746787483145),(2268,8175443316134564),(2269,2365785584796439774370),(2271,9024755793232559),(2272,8389372021939914),(2273,4006951489216804523),(2274,34426681007),(2275,16313948112969),(2276,33612203679),(2277,6627323667576880),(2278,33738286738),(2279,16447085301386),(2280,9020487395799223),(2281,3500820990655270020),(2282,7047339142091398),(2283,27552717960),(2284,3321064861379661958),(2285,34291155631),(2286,17626476149935),(2288,15971561345672),(2289,128660),(2290,10523500694491152),(2291,6903987312525075478),(2292,17618139444895),(2293,27563996308),(2294,16103756617349),(2295,53835930),(2296,33199580821),(2297,28495589905),(2298,30106267792),(2299,6556823281493548),(2300,15414409048081),(2301,14592593963652),(2303,11840996295212),(2304,12527371316255),(2305,17475993402465),(2306,6697973864754719),(2307,30120423513),(2308,29577259155),(2309,12527379213848),(2310,16315023723157),(2311,28494080651),(2312,4511848055745124499),(2313,17551438208671),(2314,17626473549999),(2315,3392699689545523247),(2316,17626469597855),(2317,6627467174693007),(2318,3681984076846471689),(2319,25547325073),(2320,17618139175583),(2321,28639051417),(2322,2356417672327721208482),(2323,8811378326978195),(2324,15829952974479),(2325,5299825340776992262),(2326,1894047872303763972),(2327,8313688345028621),(2328,1895105054083928080),(2329,29577264788),(2331,17626462255291),(2332,52769425),(2333,7473408101683332),(2334,12806291744286),(2335,17475182051864),(2336,49888915),(2337,54345361),(2338,6556824222386820),(2339,52777617),(2340,17626472488649),(2341,3500750621911618697),(2342,6837403560780425),(2344,2365785303046307806370),(2345,14663336150150),(2346,55933087),(2347,9021516304963210),(2349,4294759441364491396),(2350,15420040187969),(2351,2051487103508289498246),(2352,14389802781329),(2353,15212555105962),(2354,28639065753),(2355,56732356),(2356,4602480794114018950),(2357,29583821445),(2358,17623922351759),(2359,4600510672747176580),(2360,15412511414857),(2361,3843905938436734609),(2362,4620674419198098594),(2363,67224277),(2365,31854776485),(2366,12254926890029),(2367,17616928852096),(2368,12803054531601),(2369,3068222044403683876),(2370,29583837337),(2371,16448965138603),(2372,16448964613799),(2373,3320915998990948907),(2374,4258094769580038669),(2375,45167148),(2376,14593398482057),(2377,7331290688813101),(2378,15350261963839),(2379,8316593789500461),(2380,6625946055496231),(2381,7048439730082438),(2382,14593002328615),(2383,2365785232539590430864),(2384,15968194580525),(2385,51192462),(2386,31854514341),(2387,31326309001),(2388,31724750893),(2389,55915673),(2390,17209721459866),(2391,16386971770513),(2392,24206461153360),(2393,24206461149257),(2394,31058927306),(2395,13766483585673),(2396,14537822084567566),(2397,62490257),(2398,13286388872337),(2399,1705744125377083522947594),(2400,1025688660897550309897),(2403,3697732239499279),(2405,32123213455),(2406,501162027321578617839626),(2407,2001325298223685642),(2408,14389802781321),(2409,20072003291661),(2411,20072003291657),(2412,3699934612167178),(2414,3908838473093133),(2415,16242537164845),(2416,978832084474884268047),(2417,7258857692533897),(2418,7222132231695),(2419,3699106897743369),(2420,14539958843399230),(2421,6662652217611941),(2423,10351839440555526),(2424,4582213068229726239),(2425,20218434833935),(2426,24753937354792),(2427,55407795),(2428,13693737389019175),(2429,7259959083209865),(2430,15347834754185),(2432,10351222039006729),(2433,12806297312423),(2434,16447352950406),(2435,16378768200327),(2436,10351839440555529),(2437,6768202503454263),(2438,23532479111),(2440,57767597),(2441,8423386415454379),(2442,10700453749739533),(2443,17484855968296),(2444,16035036089990),(2445,12530342776457),(2446,15828877659785),(2447,7048439326118534),(2448,4583551738283589678),(2449,8952247061086766),(2450,12530342776463),(2452,2346201810574659575327),(2453,16448428265639),(2454,41756302),(2455,10492439491008010),(2456,15829951401609),(2457,31320526473),(2458,16036109831814),(2460,31317904009),(2461,67485376),(2462,16036111405223),(2463,1102195555332212230461961),(2464,4582425771145514654),(2465,3700001513133398673),(2466,15897598187146),(2467,5922471102452356),(2468,4295746193206367394),(2469,4583552556868868161),(2470,3464685946727845919),(2471,14179607584389),(2472,15143561147525),(2473,3717731950794407967),(2474,1829674582451022270599),(2475,13150835797144),(2476,2069644981265318058560),(2477,29974659624),(2478,7259960828305033),(2479,108220),(2480,59091651),(2481,4618489546378399896),(2482,3501490389229839492),(2483,7332601490135211),(2484,6569914935939192872),(2485,55937177),(2486,34276210354),(2487,9054294956384904),(2488,99993),(2490,9055050736935560),(2491,6486524062937736),(2492,65894554),(2493,8316455817369660),(2494,31726066346),(2495,25949978257),(2496,4258307129145063480),(2497,30115987585),(2498,9057802609587871),(2499,56732355),(2500,2310156276534588028047),(2501,4512023976665494671),(2502,4185964470067024423),(2503,30256767175),(2504,30256766665),(2505,34290362002),(2506,25144671897),(2507,109209),(2508,28641150105),(2509,27836125871),(2510,17617467277377),(2511,16929735394966),(2512,8314801683179532),(2513,27827707019),(2514,31602348200),(2515,17616110373388),(2516,14379578871856),(2517,2051487103507484191878),(2518,6556135953077380),(2519,57768075),(2520,8989294794986146),(2521,7507624615810182),(2522,11978433175173),(2523,25953136297),(2525,28641938068),(2526,55933081),(2527,55932589),(2528,7048441742037636),(2529,8986265760117905),(2530,8390129542856381),(2531,17626476151483),(2532,6414020433439775),(2533,31316855445),(2534,28368513673),(2536,50682516),(2537,8176061791425188),(2538,17626474054331),(2539,55915156),(2540,8389780305698474),(2541,4295673070035752614),(2542,1026546182058183462818948),(2543,16933634019990),(2544,27836112529),(2545,1995749427243638925457),(2546,6486522854449799),(2547,2715965431768216003084),(2548,66945723),(2549,31048419972),(2550,34276208815),(2551,27971640977),(2552,34276210872),(2553,31854774916),(2554,16311526185131),(2555,1968079205578614054537),(2556,17556546616468),(2557,7894101596863000),(2559,17484860683872),(2560,17626474052791),(2561,29578589869),(2562,30249678509),(2563,59091649),(2564,30249676973),(2565,14312722932233),(2566,16311525660298),(2567,8989291306385038),(2568,1163753587530411975191178),(2569,27295046827),(2570,4006810749039628455),(2571,17487959256243),(2572,49888910),(2573,32529540757),(2574,34157218490),(2575,31854774933),(2576,16312200418959),(2577,30645766805),(2578,1967268540397655049),(2579,17557085608657),(2580,16311526184586),(2581,14595962014396),(2582,3429292678999256210),(2583,17626476151471),(2584,6132957785691273),(2585,6697699686036104),(2586,59081369),(2587,7297136859622022),(2588,25277581441),(2589,3736100264967216262),(2590,32538457267),(2592,20218437193225),(2593,59091601),(2594,1390112808202592697209865),(2595,16386969932457),(2596,34284615881),(2597,17626477223095),(2598,13838566896273),(2599,16248989654703),(2600,7048439057683078),(2601,34426678959),(2602,17557083483823),(2603,59078843),(2604,15489718126728),(2605,2272956331817464852147),(2606,59078317),(2607,8175373521340552),(2608,151309),(2609,246838502609915209079852036),(2610,16315023724741),(2611,57767572),(2612,34288006839),(2613,29577009812),(2614,9432437527678468),(2615,9059940173184187),(2616,17623922348689),(2617,34291150511),(2618,8351777895306911),(2619,3970500136135654074),(2620,30256767129),(2621,32002907853),(2622,14318521625233),(2623,31729223825),(2624,6133578140294794),(2625,53813902),(2626,3746602165178009931815),(2627,30254930577),(2628,53813896),(2629,3753832705847534212),(2631,27955368583),(2632,54600327),(2633,57775804),(2634,17626462253239),(2635,8422352666578575),(2636,31729202833),(2637,53838523),(2638,9023585283846357),(2639,27961668241),(2640,13288006053549),(2641,3681703153774919711),(2642,8177644761330321),(2643,2365785726078572653726),(2644,16317309628629),(2645,4295532332011312296),(2646,27564006052),(2647,25550747299),(2648,7508109950522502),(2649,31993716387),(2650,23129574037),(2651,16244286773928),(2653,6485766940725380),(2654,2310066204542032763051),(2655,16315023723140),(2656,6903811391202546714),(2657,6486523661076616),(2658,8988469490181282),(2659,28636689032),(2660,4620673727434933407),(2661,57775764),(2662,3500961728144150660),(2663,17626474054327),(2664,566856016033880803338175642),(2665,8319278154880165),(2666,3838469593898505),(2667,31733161677),(2669,1182624660796196881248904),(2670,13378873889702460),(2671,4617676165975398925),(2672,8530729728574626),(2673,8670293209736358),(2674,1163753533169938485026439),(2675,17620553760818),(2676,31859231381),(2677,31317904021),(2678,3718014944998923913),(2679,12942525943940),(2680,14596888930948),(2681,17556546614959),(2682,16455271533199),(2683,15145852572333),(2684,34555140804),(2685,1025688344169342310921),(2686,8812479994763946),(2687,17624190786245),(2688,13150294198927),(2689,31854512772),(2690,10492576661261834),(2691,17556667198643),(2693,6627532935079044),(2694,13012050987653),(2695,17626476174523),(2696,4006951487470918827),(2697,16452051345033),(2698,16317849112744),(2699,27298446990),(2700,4620674413153048202),(2701,17557083487415),(2702,17273598859435),(2703,24467505721),(2704,4042592845553278599),(2705,11840162643473),(2706,12664957903493),(2707,24742807600),(2708,10351221367918095),(2709,23905722380),(2710,16655527532197),(2711,15828877659787),(2712,2198916658883004014218),(2713,22722978446),(2714,30249678495),(2715,28639063705),(2716,34284612289),(2717,49361541),(2718,3320923559342923305),(2719,17273598334602),(2720,3752809667569668625),(2721,28504556129),(2722,3447377582350215823),(2724,54368941),(2725,19661703626254),(2726,6556273527832214),(2727,4616902108178044436),(2728,12942122764932),(2729,4187445528637297316),(2730,16105367754383),(2731,13285584614024),(2732,17475987358238),(2733,12942525406859),(2734,25949450885),(2735,14179604701327),(2736,8178677567555720),(2738,55918233),(2739,3771846210603000457),(2740,3537448199273871401),(2741,4041990578505023504),(2742,11565311006345),(2743,13766481745545),(2744,15418978271790),(2745,8316180115779621),(2746,12806297311403),(2747,23129574025),(2748,31317905061),(2749,16034633436815),(2750,8246431608559242),(2751,2001853407536631311),(2752,17557205645996),(2753,24607800986),(2754,8530935485400226),(2755,15761771681963),(2756,49901215),(2757,25146769049),(2758,11267803901881904),(2759,9023170140790415),(2760,59089049),(2761,595841864647464786880712854),(2762,16656067552917),(2763,17616925173888),(2765,6768549871301271),(2766,3465497535185498766),(2767,9776431899150),(2768,15833585258121),(2769,3320712742235566125),(2770,4439367835569164935),(2771,104124),(2772,18266202639),(2773,7261954095783558),(2774,34271477401),(2775,1792492405290978055300),(2776,21381067406),(2777,50410048),(2778,4257883250225338893),(2779,2310120247737564354731),(2780,12529940123279),(2781,6837817086647940),(2782,13837355266710),(2783,17484849676816),(2784,17548748608671),(2785,25549696675),(2786,25550747306),(2787,31729223868),(2788,53835437),(2789,7226149641728657),(2790,9018903611071012),(2791,1995749638349062213764),(2792,2180107296821870860808),(2793,12666569828485),(2794,34288004767),(2795,3970215149742133894),(2796,8988945827852948),(2798,16315157928101),(2799,2134605751262758644777),(2800,16313948932745),(2801,13219013929609),(2802,7221729578502),(2803,6520674013221508),(2804,28642200197),(2805,7224818159113),(2807,7223206759951),(2808,1201689696041675790048398),(2809,3699106086133257),(2811,11840168155167),(2812,34276208799),(2813,11840981850137),(2814,67224272),(2815,34418794512),(2817,8987709012274850),(2818,7331016101371945),(2819,8390129952855210),(2820,34418808876),(2821,34271477393),(2822,2153160793249573589142),(2823,8813154168345),(2824,7048441475699334),(2825,34410428063),(2826,53835935),(2827,12805892819605),(2828,16240652343828),(2829,3212551775088563213),(2830,3320922320510134285),(2831,8421870150696598),(2832,9020487391070857),(2833,4257884226795365421),(2834,31854774921),(2835,5992621180475945),(2836,22184008837),(2837,11842341905038),(2838,17622976252559),(2839,1737062235410834150415),(2840,4583551327048089663),(2841,62496963),(2842,1390574301208135869686314),(2843,29706755211),(2844,2198555242800705986090),(2845,3698763702738959),(2846,16241715601429),(2847,12530342776465),(2848,16241715587596),(2849,12667243750957),(2850,13285581990033),(2851,8315765904661028),(2852,615033284827930022701455912),(2853,16241730286125),(2854,2051487105161051336359),(2855,7931079813061265),(2856,30254913701),(2857,14112771100817),(2858,9021795343868553),(2859,9021793737734313),(2860,12942525928069),(2861,7327705597223432),(2862,17622976533165),(2863,9021511998382604),(2864,26745981390345),(2866,17548612031647),(2867,8988393650863758),(2868,9020141366966317),(2869,16311931985067),(2870,4223403268374352037),(2871,3321064861917848197),(2872,15829952974475),(2873,3699312246661129),(2874,1755761181202057027113),(2875,3717134510257938052),(2876,31870755464),(2877,13150835009173),(2878,16246439516873),(2879,17556010027170),(2880,17693021641864),(2881,3681987733367376004),(2882,1164148211437266816518),(2883,4440864526978569),(2884,51199633),(2885,4150641986356716174),(2886,1163670469095689225311364),(2887,4619998332787640845),(2888,6627328363884589),(2890,1182883747260702946863),(2891,66679931),(2892,13288141058207),(2893,12667513293465),(2894,2364179410627099641865),(2895,9055324938244141),(2896,17488499274923),(2899,34418798616),(2900,3681703160083152927),(2901,2310084218940549592243),(2902,8248286635449515),(2903,4041637635008001561),(2904,4583551327046533216),(2907,58798688)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34190,get4 s34190 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34190 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x688ffa241812e37491e630ba35aa24a0f25f7813a3889ada2d790221e492092d7e2062d79139479d756ab8412f37388463708db637483d204ba27a52e9ada479807e04680f692689aa0d6a4a60d98bc62f796860fca41e14c5687373884636d8c560f4a1e62e6826a60351e736d8dce3748e4e38891e6094536737388460f48e4237388461e186faa6251e72118c560f4913a9658156853835a844a1c644c83f213b8bde07ea1e6a724e4f37e826104bcdb63738dd20f48e4e3889ada479936601fa5a212f968630ba35a3f9872e04b83f200b85315a1cdcaab886461729b0a64da0826bf53673748dce36d9ada47983d240893663728c2e8d6872e0fca08a1e1472f37388463708dd2315872d4d9cdd23738db66b691e64088e4e2118dc231583d213b8dca30b92020fc872fb3fa1ae3908b321cb520382290651cbc72e65751e721183d2965a44a3394e4f373884636d8dd231583d237e8cc2136a762b3fa1e62cc9ada33988fa3728c2ea2b995d372d3664954ce707ca2d244e49073fe81a200289064798ce624f98c23888afe6b69d46358860a5f14ce747989063fe81a20028ce63758dca5b19b36388968601f98d27dfab42adf8b2627781a2002894624f974a2259ed69ad96d24808b9a393a8457b5c21e6c184826ae5203002a6b65b4821e2e6a82e48056875a1a35a9b189455a1d6860025b375b181a20028ffa4798dfa5f7a276adf930223e56c700281a23fe8906479a46a339cce638896c66b69ac6adf9122190902201f9f7e251a0420d682fe4b45ac73138c2e8d38b668718366303995d5a1d022adf4ce73398dfa5f7a276adf91225a188fa98e85ca64d823a6c057cb6cd9ac616d9ab95a1cdfa6b694da44e8156b09a8625a151e72418ffa0f481a28de8e224798afe251893e21186f21dba4a630da4e698688ea7b5a6226449fe25f1cc8a37951e700281a23fe89065f291e691a97c6adf646b187893d593ceda59345cb08285ca66b57cb00281a23fe97ca2415b3716fac5d5f2e37a38891e6adf96c65f1ec4240856c7881ac2644e9ad95a1d8e208e9805536c24608a9a55241cffa068800a4b7a27a30ba35a3f9a46a04e97de38894da24190226cd49071878792417890651d54db00292de0688ffa30b8fe691a97de3888af68d6a27a04ea0f23139ada3588a223798c8a327acda93c913a14e94da40881425b197ce5f297c6a12968593cd2de30ba846a3557df33997dd91acffa00281a26b692de30b8fe68d6a27a91a913a93c8e226cd902201f812e00c944a0d65b374b79b3649564f344e8dfa1369ffe92cd0224a2649f44e8d62a09abe191ae8ae4b75823182893d23ec8fa638822260863fb1398cfeaa957436f29aae9729c811a4c7e238a86915b4d7ca5d0a5ca5b4610f3588cfe84357578fe863e5d563fb49586425f663bf01fa68d774d8361cf5d137749d118dec4d625141a3068a3570028e7a79357db5d59475060cce2b42417b0238a65001c17a001818140ec1ea5f69039893cb7e2ff8ec11d6ce6a399a1ae928843e10d88d5068cffa3848cc206884d675141a30029ada38681a22b988462c28e123fe89461d6617734da156adf475b85d84da1d6617750fab8d1d6ccc230e83d200284c21d692de315a7623b0a8962e58b7e2e3a1e62838a66304a386023832e80aa6aa235612f8958129834c05a03960af69885ce66b609712e8945068c1a2384607f232a801812cb6e2dc9f8b342a375257c1562575f7faf38945068cffa4c081a17d4d5ea5785dd33b8a695744d5fa3b695f1068cffa06898c39e58359068cd323fe84d625181a207f8ffa13084d683c9dd274498c1774ce1a0688b2295d8ffa83c800a0f489164b7a7623b08b729339611744da366919efe9c09d12016a882a3081811d6c75a00241a33fe8cc20689d47a118359482d20a60198ea63098de2458a3a492520b7748916241a70275185fa475863e4825eeb68d9efa5329eed774d1d249284aa9c05d47744a70211f91d56c4d80608e800d068cffa06880096b6c5aa158818d068c4d61308cc234c8d2625181a1665c22a69741a383c8e1a0f499960fb818e1589a4624581a23099611665c3d26b641a3068a7064b78b264958d6635a8e423b099962e3aae21818aa56b6ce1aa5d85aa6b69b0f30ba35a0d6836693b9ae30cc82a1241c9067ba5adb068a7064b78d66147851635a8c56390908a0cba55a6a6c91e58458d38d6a27604e57e312c847e74e57db02d81e9448d122551575f38e8ec15d5cee252956cf62198ee61c85b619695873e88f9a3c1949b838a07d50be47e4d353673b8928d480da9a1ad9ae1417d05e63984aa7bd505f12c84ae630502308f9021405ec7217085be6c34ffb21380093fdc5fa24f4f433d0985612c9c813d0c49a12598e53a5c5fa6b64a930929f6d29cc4c62514a53173a5dd291c9ae2604a4326e8a91257c5fea4048fb09182166c0484f95485ae063475b39092dd1a8cce23d0a611108c3da80daa7d) (ReplayFast.packedGroup 6 0xf48e06136a672b198d828798ec286b89e625140478de90229448e8a23b8ebe6bc99d294c804608a988615296cd011d0223a2a37a944812ea1c8ebe6bca53240b8e1e23b921274b85f206388aa0118a856bcd8e688d9d427329ce6170921140bd7ca08492113afe37a408a51204ba87233283d2381ac665b18e42976921222a97ca07ca02e3af8c0685d50238de88eea1c9af207fa58a8b48e1e0938b1e2c4a0f296184668d5902274b866a5b38fa23c1a0827509dce7de85b640b50237399d72794989a7929022a7d658704ba2f33329d458b4daf204ba872332acf21369d45820d71ea225d2f8b486663e88f069f3854ab1a5af38dea8726bcac426bca37aadfa0028bc9122820822a74b5af3a1ca58698bab7e6bca237639a23661c822a739658704ba872381ab7e4c096c75b1989a67d822e791637b04ba87233283d24b78e8a96a8466961a37a95da5da387824e2c4a592060d9d294c818e364a2d21528d3a06065db1198e8a33283d2136912694c8d3a360818e8b499d215281837329dce0609885674da6266b99d2b43980594ce532739637b961a5aa4b78e8a04ba8729c18dca8de8e1e9768a8733283d23638d828799f8a3b08a8686b89962c965db04ba8724b7a70633283d2063a2d2ab8a9927fd637b11984da38196c694ca37996ad2de04ba87233283d29c1a59296a65b731895e196ae87293d812d964cd8250ce1e650c8ec18b4e2d2820854a964635767da35666b637708f98053afca963af899e8dd659373285ce773658b5f2862644855e35788aae58065875f28626ab85f8b8799f8994cdd72794ad0e62665132298621483d2063b8920d449e1e644962f318888a2251877a8fa612f01ea12d8b4dce675c85e67944d6f7918d6e74d56875a19ce694c9e49417c70a24f42fb02b82fa1dc830a9d550178bc9f7d3d0c62a74c440b3d0a7aaa6784093d0c6028b445ef40585ed12dd05e7929e1e12d9899129cf42704989a1299e49419d066221a51194fc4ca25164f36269ace790abe6792502379089ba79248fb23e902262664e713089e201fa78192cc212372646babd895233c83d686b8e42a2585fa99e54bb52e8c658e7ccfea97a39d912ce22a898e117f7c5ce7f7a88190bc4de25163dbabe893d449e7623b0421308491258d5e0ae7f79806a209a61800e3da62641830278181630d2de374aae1408d8c2791421340882126b34ceb17dabc9246c91a8d540ab02aa001279c9e6af38ce95f2d7ca90b63db08999f5639e71a120847e63960d3027a0d18e1c3fe82d8c8e8f662e32f9a2e18cccbea8cc637b66b987208b9d358d5c242ab55f538719f512bacc3a2ba62f3340ace214a62d333fa2f2116802e84498b9894e20a8715f539d798b957ad5ea7d45f5b37692dd74bd88674b98ed637e2527d689be63752270529225894c9b226d98e51e3c2fe1e362071be88d9853d2d61d9932d843c4561148c8a0068401820da6266b85e66746017114845600ba6897dfcec2a87aa396cde016a8e8ec91a4db363b2803e1a455eb57a8ede58d5f4fa1d84623018d023b05eeb8ce87857b5cb2604c80b2a075dbb991a64174bc5e661c45f374b85f275085de7735d2f76e9f4e1799d2d74ce24e315a8023b38b72a0a45f317c85ea7325b378e2aa7e3b25b13179aae1589eb7e5898ad25915aff0d38f2d6b6ccde3455ac7028abc96a3de1e24e8616af79ce5630c21a6b3412f04ba3555f7d9f6081c2066b3575700b801e04d574b83ca25283b54cb26e94c95b4c51a8ab56c75369b115a1d68611a848272056876f2849a74e559377085b674d54bb84491394d9c89244e520b14f852d3fee032ae34e4f8e1995d2d7df5a6bfa58e74c484f694820a6bf472f56493d9172e2ae81041a338a868504bc1a2002812e172884e6b68e4e1cb8db63748c3a24f8892b56472f2c28b123748b5e1cb818d393c3d230e8e222988cc23018a123934b5f0f48dce2118dc23748c5630e8b0a47983f2b3fa1ae2ccab92657472f372863aab845cb04b81a2002872e172490718eab7d1cbdada608872d172cc3aa6b9ada8438d621cb8f5237991225338b12482ab7e172823264d472f8bb92dd04bc1a20028906374812e1cb89469f49ada0d6913a62e825201082fe907472f04b81a22418dd23fe800a1cb9ada6b18b5e3308cce388a53e2e8920a251a1ea0d6955e0bfa4b1482e206b0991392d7cdd2373884636d83d2879a78e62e801e418472f36d8dd26b6872e32483f214ca08a14b803e1a2a6d91cbcdce2118dc236d8dd20f4a1e68d8a78e62e803e1a0a98904bc1a22418db63748ffa002812e2d7a27aab8920a06385aa1cba8e25f6863e4d9807e0d6ab6604d802e00caa1614e5367094a27a44ea1121e0905e5f64e4f37388463708db68799a8e390472f2d7800a0688ffa241812e89e8dd2ab8920a06385aa07f8dc20f48cc25f7872e26b8c368c28e4e047a63a4d99eea5f6847a66b9d3e5329d31393ce4e068520b18c97d92d7c00a)) (q (ReplayFast.packedGroup 6 0x5d83d204b804637c9a0e3328e423af8dd21838dce07c837e352974204b804605d8dce1838dd20f48df26838cca3908ebe06084d25368d4a87981f222a8ce6363936663095f62d78ab62b396013afc176011812e3328df2060807e1838dd20818ebe10085965f292113afc12e0118df20818176332818201f860e37484d2251902e83d418304b804637c8dea27981823af84ea564c60e4774ebf04b804637c81761838ebe27993670f48df26838cca3908dd237381f222a8dc9483d80e0d64ebf05d804604b8df2279860e3748ebe40b920e61c97c940bc5965f2920d3afc04604b83d205d8d4a37c9a0e332a1e61838dd29e3902e165a50d183d36605d80463738dd23af80a61839592a1c460f4d9860e589dab604b460f05d80463738dd204b8dea3af860e13aa87203d959344e815644c81f9183c60e04b9366048810a134a7e604b804653681763738df2363859663095f696d8b5d4d9c12e011902337c8261183c17604b804637c860d3afc12e0118e4f37c8259278c20627882112d7d5927914ae701f8261183c60ea1c893e4d982592b7cc563ae8e4d1f7c3da27fa2a65b488d9195c2761a0464b7da98e226e9f55079d886155985505dc65604b92de0118df20798176183c946134826105dc12e01192de192865605d8d8e37a84ea16884e6183913a05586f224fa5fa1f687de9c545f365f807669441e704b80464b7865637cab7e279ac4205d812e0118df24b7864aadf89e602985a2183913a05581e505dc656119812e1928d8e14f92de23b804637c8dea081ab7e2b78256048abc217c859613497ca4488ae619a8b5e3e88f9a3e7834e3ca81766c19aba6c08cde26c8d1905dc06a05d8a32770907274d4ae76b39e4a6a39d7117cc5f219a8b5e3e8a0aa01d9bca720976e6ab420708196262b941e7b0981e535bc07e418465704b864a362804637aa62e7519685192c12e195ac4a1924adf67d99ae2b79a59192c18e04b804637c9bea965825a4b78ebe04b804637a84e61bc877a0639bea965865637c8d4a1928c3235b95c214c8a5a25a86d135bc04606398226fa464b0638d92331864a2e88d6d3afc12e0118dea3af46574b7812e0118dea35290223328d9219584ee1bcabd283d58e71529a5543fddc61529a59195c12e0118d4a4088cca3648df237a96c6060a9121955023011812e37a84ea060a62d192d686639a5410d1c54276f42070d19935011c04604b8d56081864a9ea9a621658d8a6bc90228078846b1988a68df8e062dc968643fa70eb2b5af304b80463558206192a7aa6988d8a0f6895250c5a639ed88a614b464b011812e1928596081987333a893b007aa05192c206011812e19281564368d8a33a464b192846604b80460818d560f68952449893a362943124ec93a06357438f78d91449ccba449464b04b864a362820601190da25483da3559431436e706408cd560f6a1e693aaa1ea10464b04b80460818cea055864a5f69686381825933ae18a8e2a819192c18e04b97da372968619290223818ae76b3820e791493b95098e624e9ce67949ace0288ce924ec56e5d0434767d8222695420704b804624e82060d18e1e2c4a32d0d1c93a387804604b82061658cca3558d922b98a4e1658ccaa819912006801e862a81a43681ea0d18369436c62e1f683692a1e0022a1a375081c93a04b804635582063638e1e2c48b0661c84ea13992de1dea3da1b4c02e8ea420724e80460f6987213a84e6081a57603d90da4b742071b4853e24e987208184e95b3c0221a04207adf92de011812e24f96ce0818156181a01e223a861081c23208156cf4b788ee5b399f682b860644846d31b49871674dfda88258e767d99ae97299351b4c93a011812e3558d9232484e64b7877a1db893eabe801e00f815e1a2980e1b4587324e8ebf5a1a62d2b7d76e64d4a832a08a2124ec0462b78ebe04b9b7a1658d5638189e64b7ab7e8eb8156abe893a135a5493afc12e0118ade3558cba82f4adf4b78ebe90b8add17cdc1217c9ace790806601d87ee05d4d6fadf8d6e589c23a0829b0135bc5f25899e452b7c12e3818ebe2b78d8e953a62e4088d6eab48a3231896455b3d9f669899ae408aafe64d4adf4b78ebe90b812e38192de0118ade53996cd5f8c886225852d5b3cd568f64adf04b96ce4b78ebe0118c3a8648ade0d682fe2514adf355aada04eaafa8628ade971862d5b3c12e32ea0a601154db247a395408d9f666b846a65f4ebf04b8e062798262adf49e72798ebe79194da6384ebf08b823a6264a8708ca001279d9f65369805060d8e60609ce517cde4228c9e45060d8e6279404704ba872332a37a01189461349d45011e8720f4902204b8cca011a5768de8e8a17c8e1e2c48a8611984ee1bc82520608d827e280be9294a87961a871279d7e261c45f304b8e06098804704ba8728de902201185f2b108e1e01f8cca0f484023638d82279895a2a1a49221149e72548e428799f8a3b089c67b545f301fa24e3158cca) (ReplayFast.packedGroup 6 0x89c8ef23b5832a2138b0a2bd8e0a0ec8846395927649a92824a282ca209923e210ac1e368922a4a792110b2cb2a4318c2e31391feb28882e0b28559213c3b204b432b89c8e561ff90ea438919a4ce884e2aa8b0a2bd93424d18a3e2638a064b888264c5884236892fe4a7930e90587ae19c80ee3a490a60ca8d9e3668fca424903e1ea95b63e5a65d213e0864d2464b18481e5186d89608999f10b2ea221ef82c9184cb22098460f088823a5fa45f308b992917bcc722e49fad133c3b24d544b722caa3d102cc2e7fb8b7631c437f0e6932d0b5cc2e8a88c71079c1e60ec83a64b141e7466839e46f41832a88a9e2db80df2f88c71034c0de03480da4ce40df49a80de46641774b6948904be0864a2400b0028047011817604b81820b581e66ad837d0b5c04605d818262980ba102a63299282d61339d321c284b65f644cf0b592dd102c04605d818204b85fe3af42d7011817606081e725196d624f4183011817604b818212f84c6251837d060c04605d812e079837e0b581e6060804605d812ea1ca01e8f4895d0b5c1e60608176011812e0b5837fa1c8db236292de52e90d90b5e87202e8db2807815691081fa2bf82d6132876e3198e1d0b5e3a261641e7079860e2a18dc9079c046130812e332818205d80ba18392de9c181e63878b120b58d923268d4ea2584610b5c3d63328e423608956879837e9bca84d081d8de19241e7408812d060c17601185fe081804605d861218685fe0f5812e06082d613284ba4b7a7063b38dda2dc8b8e3318d8a27d818e079a4ba57942d705d8046186861206083d604b82d613c8cba381ac667d642d701183d604b8cca4b7a7063904183011818205d420712fa871060c61224f417706089e205d8046081a63a98d8cfe34182d6ab892de17ba24ea8caada212aadd0b5c04606089e2081a63a33fa63605da99e448a62eadf86425f7420706089e205d804604b84ce081895238782d6372aae24b785ee102a08a75d8955102c12e1338e1e13184be11980aeaa99f4e3358d027df853e3638b2626b89d25f7904a2138d1a4118f6217c8076417420705d812e37c82d60818dc90b5c18229c8045060c21205d89e20b58f420608046372921210285ed129cc8a43f42d706089e205d80460f5812e33fa656116803a37a82d637c88fa4778dca1298ccab0142d7adf8df223e4183278817601183d604b82120608952372ab7e484a99e9ea8c5617b8ff6a098d56405853a3878d8a363859600b803e390a1e613ca87611888aa1de86f22c98d060b5a11d060c21205d8dca08489e205d804604bab7e479818e4808181479cdce21183d63628e42b018892981a9893fdccf21308462a1c802ea144ceb7fb86a5278c0460f581762788dca33a85b208480ae9c192de6308c56a29a24e1178c8a3408e423b085fa3018c0ea1c81668ef807e014a7820ac8bc29d549e301189e233a8ff5417c20a6ab504b696820a6c149e333a89e205d80460f5812e084ab7e4778dd222984a62548cca3904ff75898ff5255cd8a360895533ac046278842e33a85b263092de41284c612f8e1e9c181760f5812ea1c8d5617ea4a28bd8d8a3618b2606381267faad21412c17692c49570f5875a2554ceb0118a7201181760f58cea3d0c212adf4ceb374a3b622989523b3a4ea2f9acae154cb72a4e434701e8359079c1e615489ba0d149e305d804604b8dea38189e237288fa999a07e4b749e304b8dea33a8cba0118cf205d8d363d089e2adf4f4391a88a63d04ceb05d804604b84ce33a8e0623e8dc940bd26a938927533ae53e01146930ee946505dc69205d804604b8cea4128e1e2c4902e41791e6a1ca08a80551e7332a10e3648d4ea254ceb1a4895205d80460f5812e40ba8a64178cea39085faa1c8402006807e117a3ae43fcc9a3644ceb3228cca117a87200b8ce9417c692011812e36289520f5a59240bd2de011817640b8946417ac7d412ccf2381ad1540bd02e05d804604ba4f63fd502f05d804604b902e3fdcff6a1c502f165a872b14aaa13afe2f2a1c469305d804604b8cfe37c825698e86026ada871079c1e660141771a481760114b5f5788ac62ac95d90d1dc7a0d19e411a4d1e60638b5e011812e2518ebe12f84ce6fa8e1e3558b1236492de1a4a08a511469310b85fa1a4950d3afc12e2d791e6063846607f82568eb8e062c784f283c8cca829a4f217b90fe3af902e245904a3478d1626e8cda63b4ebf3af9a51479cb5e95180460f5812e3628d8225194324b7502f7bf9a365c79da13afdf625c79dbd339c06287b4b5f393812d183e09601141838259be905dc4c6094404718381760118dce37481822d7a8729ae812e0118b5ea1c860e05d8df23748d4a0818ce614ba46e3724ce7011812e37a8b5e5a1a87237c820656483da18381766838d4a362a1e6372a8720f69a0e39084e6374a78e62e803e45ea9892d7c60e05d812e0118df26838dce37483d23328e423af81f222a8b5e37291e667d82367914b5f))) (q (q (ReplayFast.packedGroup 6 0x8ad96590b6c2da24b8886224802a589881e5cf46f71bd96690b6d35a1dc802a0b6934d4d6d62629e802aa01881e882866e4d6893e30d874a3b597424e59686508574359a82ae560535b5898eea4d687895cfca7a507966a1d2800a5518e7e1bdc6f656042db0b6a3e95c6c4561148c9e84d56875a193a900ac81e589802a5b4c50e222a4c6a35a9de02185a100ac02a19de1ce86f971900ac81e5b48886a57877200a87728fa402b9e8a62224fab8a30da20a146802a8958676014973b01e8086868571b58987895b5c3a2aac535b207a6da4d682860d656d39888c36589874a9f4957e29e96665068eda1bd95415acc3aa47756871d286f6506487f0ea94190abc2ae21fa3ce85e46f70ab86f685e567798d967559ecc3630556279df86f1576eba262655d315f9e4556fc032a28555b12897d9285d21628595d9377cac6959433f0cf8ddd29dd55a29d952556aceda574558b3b69589255c8a22554a7756a95d229d95bd516c07e325433f0ad8c5a0cfa2320e186860708c9e3899459578ea8a0945367a098c11417c89a9208772ae182b6749905e4d98de20c3808613ca24625055db0fc8cb5564e13e25aa685257e0f2b4148b323090ce257ab81133c8b213342fb1de82f92b7c60a2b75203119a14d320c5423204967152896539cc6024804a4312c8a41285ce72285556f2f0a94950cc0d650c555315f971954ee07ea8c54db180a39d52ec4be8ef548b2e2a1dd51ec0d60d6422f08ba67d516cb368d45447123a45950ce90eb2753b35fd9dc94e1c4666b253672269b8d06ec48e06e52f717096794b6c4829724f8711c8f85103c40e614524707888468c951e76faa81a95440470119e55469ced601151172b1924543fcd8ea4c41530ad815143acb1e425a915438c39e4ff500715f9005436c53e402a7ea431d45672dad1e684500b40299c6ae64d9f2108d9d42bc56e65450972c792f5417e18eb44a1f5412c3da8e9909521ac32621a4f47233a2810bbc2ee3d18c3d2b4cad22b395d52d6c0d61a9413f234a2e604f446f13e86329419d6e11b9cbd21ac86a2d6455337488a6a598eea374a3b6229a3ba3768be6154503f1529df9405da4e78e857e7d04fff41d81153fdc7867faa23d186da121869e893d2e50e6cd4ebf37ca50e156463b60a9819186ca3a79942d793b8ffd035c0d689e80d6aff80d693b80d68d68ebe0b5882a59094ea05a934a8f980d68d38b7689d8c2e07fa1ce00d9fee55782aa18e861a0ba97fd3d0caf6afe4ebf035a35a035a4ee58483b2035ad4d23ed3b223e4afb69b9f9e08e9e5d0b5e2ee035c0d69cb8af9035c0d60b58ef24cb40d70358b228218afb0b58ef258440d70b682d63bc80d62be8ebe4954b1b0cb90168104637326a4210cae25e0ca8c0a006a4750b5cee60b586369cb966518dcee60b586363fd4afb30b8f4118dcb2282196650b5c6360b5840b2c8ab22821840a50644b702b8135102c39e4d2432b8978c0a89b802691d42d718d80d60b5ab22093a3050b5ce8a035863610288322bea04e0cb8b1a30b8ef20338ed61ff84b6209835e2c8a8860a0807a8fd82a294da29a0b59ec60b08b722e781be54595c6397832a8168f4a6b58d7240f85a628890262b5503f1349bae1cf4f4b423909a8618f4a8aa8b621d882ed12dc636035840a0cb8c2e3bc882ea21a16612d87be1e1835e01e803a53a47b739787b5408c5129d150071629c15192d6b215596f518dc6361928ff518dcff68c18186ac88ed689c8b0a2bda72e18d95c6408929e55f87ae42b962e59590065905023550962e5958e9259046373fda72e3bc8ed6209a16618d874e55f4ff73fd81e5405c35e0b091153fdcc2e0358f4389c803500eeb4643740370cb803600eabad00dc32eaeb86d2006803602985c9102e83209384093b3c07a8fd4ebf0e693e53a4ce5eb4a4db38ab9fed368cda2ad4ab3d368c23e08782325fa4d9f21c886e4e34d9b5df967e08b96b1353c15617f97b529cca7208c823e6024a874d8947a5164a7367e82266274a3f186823208f980128ace5ea6049e3b5493d523ec8fa5cf956d263d25a133c4ce46a48fb5ce88f922ec8ba4b1495f96592a9255e4829b248fb98593a522ed35621c931522cc85a469484f0b3a73e07683850b2d0a642495b5035c2ca3bc884e4f9832e035932e9559611035c2ca3bc8ed63b9884e4f988ba57da272579961e39588b22c88af6382925658180d658488fa209959eb07956a4a7ab1254e883236848fb531aca235d97f262a48b33bc82ca22c48bb2c288b38219611213c2ca3bc884ead9932d213c2ca3bc96128218b2228a44cf21c922d0b2cee60b284ceac88b224a583a6509832e9559665133cee60b284ce18492950b2ced6395a2720b2ab222c28b222bd8846192832e8a0a306554a55620c82920a1915a590962e595a326368954118de28220c87fe20b88baac586362488fda86187ae55f464b9cb938685242cb18482c90cad33a4d192fe36893410b2c64a) (ReplayFast.packedGroup 6 0x22c832ad3a13223aa61a9f08846929a40e02282110bbc82a0b1802a24d88329e889463ba8ed606b80ce1bda9369dba6222078c3690382138c396665068e5630783a290596424278ac64cc41af03382c600aac8a046aaae20a89469b8a93ea998e0e38284ee9be80ba055a171033c6f60b1802a06b80ce20aa7a231fa6fe5e08936328aa8a578807a572886e507832608440cf1bd81ae0b1802a20a89469e88c7e9bf973e5e089363288ed6aa28282578807a20c825a0338aaa2c7867621b8136895a4ce2e7ad2e9018c1e4278b629058e361b282ed21be7a220a828621b4c970af9bfe1cc46f700aa81106bc2c600a8c9620aa7a25cf89361bda942aa295e2096807a2c7895e06ba6d659846f700a882a328907a2518ed61bd481f207930d325c2c600a8e32325882a9e8893641e8ea2a50aa8a4c6902141ec2c620aa13200a89369e8888e3f3ed1241e4ea300a882a24d88ea9888c363ec941938cc82a0b1802a328893638ca7a29b8829684ca31a4c488e938cc2c600a89362518ed6328aca691c88860afa7a29b8829684caa8a578825a87283022bf8e0a2f68bde1ca8fce50d873e38c96665719542595930a3a853130b1802a251a7a2a9da6e20a1a132b1fa9de146a1f60988e0e61794a14c3c02ab4c4c3330ca5092e9cba6958507b8c6a04e929a41e578a536aa2810e172502306b95e125bd676128404f008804e09c9dd121bc2c600a8936a99886e0944953071aced06bd75606b853a3558c8e35b85ad21be132a778512181860a254a1f51b2c766514463b4e693ca21b94250b1c02aa0486ca18ea1ce8faa1cea9b9419074e7be0b1896e41e81d2408507b25bad191b2d07a0e686ca18e934ea9b966141ed28e1b2c3a20ea863a466aa6e4a2463b00aa8121b242176b7863a085822a65246cb20a86ca30da19241e4ca300aa7e11b2cc961b2882a00a89362518ed641e888eb58928a5998ca24d29183b07957d41ec6ca8fa408b8f78d8e6dd835a84cab8e895808a80a46cb1b2907a325966200a882aaae907a46089463b5893620c887e0adab7a599930a8c4957d4c2d0b240a9642377962d460e3de3639b7684ca02aae385ae03fa0ed41ec82a9de4c9700a882a9f846cb41e882a00a893646088a6228930a29e95ca59a8c9650786ca560530b2518ed65d09659460c82a00a893641eaaba9f888ea8c1aab62179062323853aaa8507b932a1be3ded66221fc87e4a246f729e8c9650786f65514c971d495812eac0d62514a0380e8539217d50e61d86b9111cb06b3e431b280886621b95090abcb6e2e48319034cc1a590402b20a80d200aa4aa1bc402b20a80d2873802a1e2a86a8a0a44624b8c9657140d30ab84469e8882a84c802a41e80d21bc8c360d983221db98760a380420db82822ea8f7a084885e4eb421320291a64608212b579669460c80a0e8935603b930d3decf7a4f240d30348a79111c82a84ca7a200a877aa9d82860bf8446a778252098893e44eaab6382a576ad7853a4a88fcd41ec2ae20a8baa00a8eea41e877a002880a4f2880a3de507b20a8eea24fa1ea1e284479e8882a00a82fe57842af03482ae1db8a790abc2ae1bc877a11197b6a03941d111c4460ab86f21de882a00a97b6a0382120e6928d111c2ae1bcaa723ba8c361de882a00a9686111928e0e6934d111d18220291a65cea7910abc0d21e2a86a4dd96b252940d303484660ab8772111941a2ea96623ecc3a24d2444720aa6be84ca7a200a8c360db80420a38366a778bf63028c0e1118fce64588969f0893e2118e0aa454f7b59195c90abc0d2119878a20aa1329e8846600aaa760a182fea77825209895e2aadab7244e893e95d8e0ead790524a88539084d3124d4930a9fd91a63de40d35b3846620a802a0348ed624f82ae1e2a1ea22584663d5880a3b591a630b907a63481f20844f573b586bfaffab7d0abe86a4d640d30ab877220284668fa8f563bc98d203498f10abd77e39684661d2878aa1a95825079e060c982ae20286be3ec966a38c95463baa85d5dfcc5e4d6977e1dc97b7317a3e95dfc4661e297435d0977e0ea93ae509880a03b832285f94195dfcc5e3ba8c955d0e77a4a256cf5d0802a5b3574300a9742a1a93155dbce7e469574300a965a572573f363a96eae342ef3078ba60bb573b19c880a7b04c972028009111c28e1db943ea118c9650da4ce32382d22dc853a22584455b4ec9a414535b20291a5217c78a19c880a4d6892e9029eae43d885e925a99a4e656cf48f839a4f2568761da4121a0565b940923d591c3a24c556275b3a4894d6d1a67b098766e947a37b287a27764ca30ed93151b2ce361af4677022895d0b6c6760b686cab4e402ba02802919dc2da619846a61f42db62b86ca70b41afb2ca9dd00ac676589881e5b4833a20782da9e8a62200a88861dca20a24f82725ce980d00ad62600a82da207833a8f7a7d29888bda9e8a1321e2aa7691c82860bd82fe0c1825232881ae551966a39595825919632)) (q (ReplayFast.packedGroup 6 0xabe5333414948a629931b1298e111d4c75255a4b8b3298c9200a8d912e0c94e2e28b8202d834a81780514c4cd9e54f93e94c3e69a4d8496f119896d4b5d2d651d52e34b897c14c2c23a5c752ff4b997061ac978d4b9c6c25bf52e31b097314acc6c272a51eb70b86c278e50af42b9b51430d1ea5a950ab6d590c242a5167035966138ed0de42f86c61b09fda38e91666ca51ff47b99761a7997947bc6c21ac9a1536cc94e36c51eb15296f9430c6c61ad90c142aec3a6494f5b97bad5538edfda1a29b5a00886c29f99b2521ac6c21ac9d8d0b7c84620b9be9065c02a010892a4028926437855a4688196253892600a8042156892a38d889e22482de9d88dea3b08e3a1a190bd0b7eaa68fe84a62c48e1d065c0d620c802a010912247a934e1d582de5608886226941e572832621a8fd23d6837a061819642a825947ae47e1d583a2562889aaac51a3046a93e38184f1460d6ae5bc856e5d3516b6c99167152994d458d95a4cf515b96f85de1538566a9545dfb0d99c906edd7a1529e5a73c98aa79e85de08981b944fdd867779dd6735988e77b913e67941bb26e81b9452d14a96f513744d915a1ad9ea5456c6c644d514b1a791477849a2a1529d992dfcb7e540503f00a80420b8903d44fc23226e85c606e503f40f9a9144ddb861a79b993ffdc92518856e796438b208802a0cba83287386ae0e283563ff511f917a741442d77a5b051072f68bf60d7510354097265a950fb5c4971630450f76d0857e9d050f35bd97225a8458b43c856e16286b278450f366486b215c99ed43bea4eb25ac46ada86b265e50e7710869e71850d76879a3a1a69981434e9d2ae9a7e5430e51677f50bfb21a4f9427dcbe15f999d41edd7a676502376d9f421599a4d0e2d4b2856aa7e0e24ea3253a04e863a76539dc5a62114e3700991463a88e3639d83ba4394ea338d83ba456a7ae4394e770a5915938dce364594e531ad86b26d14e3703583df0f683d284c9bea211402700983d238d802a01083da0f7882293e867244f402738d8e52249802a01083da0f480260f7a4fa1a78039394d13638d80d6ae18772873916643983a243c4e370f683d238cc02a6fa8041045c94e118802e02e85c9030c02a14b8116aa68c9a03084610f1d4b2a8e83c614a4cb325383da8e94cab05590dd328e4f61584827209884531fc94e00a832a129486713ba9d613844fb253ac8a04682860a4a9990c8e2224298fca219802a010880619c8c7e1ea832213e94f931fc80603b494f458a6c245a894e9b590ee31f914a43091629c38b7630d8caa32c967a86c8e768e44c7f458894e9b0916a9b590bd305dd8a7a385ea79745ab16aacd12d8c83286e88352d4c61a590490b242890e2449ef9242de4e2429e3123ac9b263f45ab8d7a9be684456315885aa211485770286b66ca4853214938a54a885a5444853215885299448574f388564ed484723a884601094c60ef91fd010c04253c8b5223a9fa22d883b64b84b6347f884753aa72e2d894ea30d804288a8c7e5318c1653c8846873832e95e88aa937a3ee7409101211c32e01088469e1911d31fd4ea01088ea23b83ba92a92e643590d220b88c28904b638ff88e92c3c95209443c7956a41d0d8c3c60f386e9063c32e2c3884639440430d88b6231f94c60638b520cba19a01088223284b5323aabf62d8436323a8b620ed83a231f94c653a8c3606391a20cba19a3058b5247a404353a8c7e53180422d88c36063832e866a04e0d8ad129d98c16442ac1e4414c7f23a83ba2d8e51e4b8432b30e8b12a44a32a03ca1720ca48eb53a94ee2d894c623a94f2063882a4b88c7e4e0832e866aa6a328d4beb0794c131fcc7e53b882aa914c7f53b8b625318c2e87f91fd2d8d4ee2d88c7e47f8b22ac8abed31fc3a62d8d38220794ed2d4ec1e47b4a7730b80d687148eb53b8ee623a49d7035a2e923aec1253b486f813a4a520ac0d69de481f30b80d686446f730b80d651746cb27089d62e6448b1229ad919dc29691942ef859868d0b1ce4a32787421cf87baa0d42130afa04632541af1639e89033e032a3f40cb1599d89022e0322cf402b1bd82c600a808a20a89469e88ed63baa132032a486873881e211a31ab5840cb20a82c600aa132251a7a202280ce1bd80ca59880420a3916a929a49610ea6e9032c82a0b1802a24da1322518eea02280ce1bd80ca45a88ea986a4a659840cb02286f64aca621022c82a0b1802a9e8a1322518eea3b581ae0338c1e0bb808a921a6fe87390fa8138846929a30e032934a4608a75032c02a0b1808a20aa1329218846813a4a62518eea599408b0bb882a0b1802a24d883284c89463ba8ed69e881ae03386f602297820848e5619d939a43d941a0db80420a3959203294022d4940d19dc212395802a20a82c61bd80ce06ba7a224d89463b58eea0bb808a5e0883284c83a24d2836e010828e56490ee4bf93420328b524d1421320a802a06b89463ba82120e89425084c82a00a89463ba9355) (ReplayFast.packedGroup 6 0x52cc53e52c54ef14fa0913c0c53e3c054eb14f9fe1167c59e21143ef0fb8845539c53e83d459b1668845165c59621145931648845145c516211451f1478845144c51221143ff14f83fd100c53e100452b14f8529360cd822114d8f3638845364c53e364453714f853514cc53e14c45af16b88450fcc3f22114d8b3628845168c5a2211431f14f831d20bc53e20b450f1438845146c51a21154634699f01376c8a637644fb00a84f9169c77e09484d21695007232a1b93ffd4624018ffd2e4c4d613484ba14f877a1bc876e80c8f022e4892e20694e630da19214faca278194ea900a47953ac672591a479539de027ab9eb262c9cfe7ae94db33985c6b308fe92e4c53eb28800b20680092e3cb6e2e48b8eac9486b21a9be21a79be5531c02aa3a88a2b35549b8269499483c03e48351434699f85328e386328404300a80424479141454ce36454494f253a241074c94e074486f253886d285c94e28554c3253a7c5073c94e073495725389550cfc94e0cf50eb25390e9412c94e41241532538151154c94e154484f253884d449c94e44954bf2539f891f7c94e1f7475b253875952bc94e81244232538421172c94e17254a7253a2c9528c94ea64545f253ab5d509c94e73141db25381d9503c94ea625403253ab09390c94e3904ddb2538dd913fc94e13f52172539215097c94e09753eb253a4954f3c94eb0153cb253ab9d4ebc94eab3539b253ab954e2c94e8ab5383253ab754d6c94ea585357253a1214d1c94e8895343253a9b54c6c94ea705153253a021295c94e2955123253a9a1436c94e92650a7253a26d417c94ea08503f253a7ed3fec94e5554fd3253a27d3f2c94e9d84f4b253a765393c94e60d434b253834938ec94e9294e33253a22d27fc94e27f4cb7253a319325c94e8d84c7f253a1f530fc94e85c48af25388ad2f3c94e8794b57253a1ad219c94e81c47b7253a02918cc94e80d462f2538cb5014c94e014452f0d6a83e3fe44fb2068041034c7b61de80d10cac02a38e8041034c0d20ca8b55034c4fa03c8b56034802a09480ba2198a7913ec0d200a84fa43491a229e44fb2538b5638da1720a4863200a804213e852ea998156156862e644452f2d5828618c802a010a96a156852e329868e43b44fb38d80d213e8a792d5ec8a1edc0d229e4633208835a208832ba9d8936251802a4d0a7e67f8ad36158832aa99462f2538c92322811a8c78286a0d862e610a3429eea83aa9985620d5a06118bc94e8c78286046802a219aa66a66a45111bc02a52b432b055aaf90b8de7a792858e681427f17e8459034c94e00a827e1dc8466b4d846e875804218b89420b88e0a15684f62aa8ed61ffaa6ea268e360ca9842417941a45980d257196660c98e5e21c87b63f48fca40a90a62d58c3d0b8c27e1dc846600aad3611ba1d6325aa6e610905e010825a65a92ee50695c621c966509fc63200a804209f82e26fa48935629581218c4a6a8a48071288932387427f18c827e119802a2088ca118cc46600a82e218caa7682d46330b8862e09f8bce00a804218c893e6cbad3d18cc46600a892e2228892805802a010a552604a18a448815618c83e60968df2454462f119802ab4d93450b8c82209fce362f3846600a804231f880624989328a082e238caaea3af8862436894e24c802a24984660108f4a0b682fe03c810680a827e4318cb2393862d3d2c5fe536a9063d28cf24c64f4b99882513afc94e3908f4a3228c8e374a7b614d802e11748634d883e62189582b18867270e4863aac958a19c886270e4e330b88c7e201892600aa28238d8bce0108e324bb8ebe4d8ac6240faab13afc94e00a8042156893224984663908c8a32e8cc69b591663188ebe374a9553afc46600a8042b1f905261e82fe3afa3c63b2513f4d8ac4e448503f218958938cc2e231f880624c802a40280410b8cc7e201892600aa28224c8466010a03282d82e293d83fe8399626a5aac56abba6d6006a8fe322ac5a8ceabb2117a69e4ec85b238c8b5215f903d38cdd7a658913e4598a3a5934807119802a20182e232848072f3802a0108e3224f935a20188a64d5480746988064d8d5aa572535b00a98120104e3300a8042954802a3828e32539a8194d5d3569fa9be94d5c02a95480414d1c9464d0893531fd346119ac7e38d8c7e0c382520a482862544c7f119802a4d198264d5956eb4d8e36010a6629cb8c9e31f868643b5357253846638da66a99e801a00b8032ad75347253802a119ad3612893462f0a74a2ed8e3601093561568cba0ca8d914d5c466b4d84a22f0a74aaba853605582524d2c302546534700a8466b4d84a25ba8e36010a4724d1934a381855aaba90ed4d2c94e9d2802a010825a09881aa041ab5e14d8b360ac855a32eac194d1c02a119ad3638da74a14b889e32e8d369cb8c7d227c02a156804111bd3422f3802a0108886225aa6e4368896227888600a80424488632a93a28a1c6846e571534324a802a0109bea9548d5638294e6)))) (q (q (q (ReplayFast.packedGroup 6 0x33d925121fc87e45952a71f19725090d84e70f9c42711824287451536c886b66f05147a5195f1425d3aa0ee92a5408c6b27674f3b0359fe53a8c42e1894d5f38d8b362fe8c020598c3e5169519356c70a1894d4b8548cc63644cf70eb8ca20359ff1328c0d6b5b428b0a280512c6dbda1ac9d0d2b9e4fa1ad86b26ca4a6738d859a9ec9215288e3662994a1f2c68251283e72e21f49db9cb94190b2ceda0b2a221253c8c23ab936521ee81664f82026804807a658a651f0dd6a451856667b41b32c481b209641c33308e1506ccc3a07081b250f96e906cc1c206c80221f08b1253c8a5d1f0ccca1008d8d06cc1c206981b22c483d2014808e5ba953e29741c32018b120708e16136a911070cb1220180ce07094ce370802a50c8ef5070c8062c480ce0fb81c23889302a4441c30f48b121f081be0708de6069938a3ad9fed1f0c1a606c8d5e35687c1201cd8e2c48ae662847df3bd92de16a47c3316a44e0f480520238a59169c9ba51143f768c86b665943c76dc86b6786432b0359fea4b79021030c18e065832e9218c5a00a80d2208a57a87380c20d583c60fd85a61f0855a0ca8e0632e8262364807aa78a1510cac8220cba57a873a48606580d2316802a03083c606383f616987c2813855a12984621f789623878b1e0ca86f2249a5367fb838e4bb933221e432b00a832a15647df00a855a24c8e0238284e620147c300a8e3656480865dea78a38c45a7169855a53a97c653e45a7129a0550fdc0d2557abf1030e486065832e95e802a0d783f612980c237b8d4a90c8de5030c19600a8822873832e95e80c2169a2328138e360d785e2014909606383f6a3284a611887c2024810a2f780d61f788060938e0a810a83283a900a2dd892625ba62d201c02a387880624a8eeab2447df065802a208a1ce0cba57a03085a688ca04e38d835e1788052425818e0fda8ca12984621f08092042aa291f0c02a54f807e1bc826238184ed0fdc02a208a1ce0cba57a0308196169a2328138e360d785e20fd8051178c1a6b1b43f700a8822873832e95e80c2156807e17883f68138c8a1188cc2034818e55786cb6178a79178c02a208a1ce0cba57a030819615685a606383fe1bc90a9169cf021a18962156418f38d894e0cba55630d8196813a48631683720d78ea23d28b762e582ce0e089da169a55a1f085e21b2818e20b45e338d894e30d832e0d78ea20e0a04e3d28372921819688aa5562dd8b960b389da1698166316a55a2c7802a14487de16682523ab8eba94d8fca38445a72c78e363d2814230d81fe3018a222878a0e328802a094a5361198cf61698e7696884da6eb9fea17897b63ce9d6e67c9e320fe9e253cec65e3e68f9e3ce8f2a45457b76bb9af664c83fa6b051530668002028a14666a4ff73b592de90aaae133dc46600a80d637c8e0aa1388da18984c67fa92de7d19db69679e39328c08a2118559283cc362088826211808a3fd49db38d894e30d832e0d78ea20e08259211e95236446cb95681661f09685065c32e8138e363168b1230ea25e06591523d281a6284816695687d2a3b41970cba25e38d939a2c4a486316a41ea41826206f807a38c82a24e28b360658a5e8cf89da2838e163888eb63798c8a33d86ca26141970cba25e38d939a2c4826201e8e328fda90606fa41e0358d8e62897de328819620bacca54a92de211552b0358ef544fdbf6662854a7074ca3363832e8978b12098807a38d939a907a90606f97de38c8ca224a882e859877e7fa8039328c32e8978e364e68b120988d8ea4181be90780d62118ca220b91324b74ca338d832e8978b12098807a36398a24e6a41ea4181be5f7938a035a1b2208913e29e48472c497b654a900a56480cd169c5a6211453f14f8ca160ac53e975533314f93313afc53e3af48b314f88b10f1c53e0f1496314f896114bc53e14b42df14f82dd218c53e21850d314f90d1074c1d22114fcf3f38845479c53e4795827b378845033c53e033408b14f8089608e9ee211580b90d8845285ca16211402b00a8845257c95e21144a714f84a543fd0fe211403b14f80395f8c53e5f8506714f90651f7c7de2114e7314f8e71108c53e10857f314faca12d0cb4221157eb14f990d50cd43221157df14fa1895f2ecba21157c314faaed5edecaa211578f14fa6255e0c53e9b3577f14fab0d5dec53ea75574f14fac2d5d0c53e83f573f14fa9795cec53eabc572714faae921dc53e21d572314fab6d5c5c53e856571314f9bcd45bc53e45b570714fa819485d21621156ff14fa9695bcc53e83956eb84f88455b3c53eaee56c314fa0895acc53eabe56af14fab015a9c53ea9f568714faa3959eea92211567714fa7b5599ea8a21155c314f95c1596e95a211564fa358845591e8ba21155e39b7884556ac53e819559314fa83d562c53e9fa5583988884555bc53e9d6555714fa671551c53e965553f14fa4f554ac53e92b551314fa28941dc53e41d54fb14f991153cc53e82c503740d8845) (ReplayFast.packedGroup 6 0x9d5484b2be807a3828e06035812a98f82f20c089c693f92fe5f692de21286ee128abbe1174afb01e8f120bfa1811a6c0d61a682fe131862609386a51a6c46638d84e68dc875a23e88de52d90d608c971e7699bee1a69d911d6cbce1d68ec12b3c2325c7444b3808dea38d80d611291264b7444b03597d90b2c59e04382ca035802a3bd80d64b78c490b2c59e0438d8216c859a38d802a3a28dd286a92162b38afa30882ca119987a1128781308d98a6fd9c1e7289ca605292f50b2cc1a2f582c9306c6b26884bd701982321978fa282a9fd52beea4e21a90e647b8afa052806608ca0a21974afb124849a7ca4acf3748e360358e024498cf2312a8a61e0ac0a5f64ac32b093de4af83ba2b34ad34db8cf651b4acf03594152b0c0d633d93260e8960d2afd40a4db8cf69a64ab739187452abc8262a847af39487ae7144aa323e88de7268a9f1ac9ec929fc6d61ad9c39231db7e1ac9b39044dc9a1b59ba9024c0921678e36035802a36281123818e0a52888264a7868261d8656920a65a545a36a0788b261ec80d629f877e2314a7f1e184e5044cd8a024810e38d802a04494a2209832e4a7901261da29203592de6a09e760c4c2324a2411302480d600a8dee3bd88d2aea90ce62d4093043859e00a811202442a70a99c421ad9b3d044c0d63bd8dd2aea8e0aad687867fa9e9e1ac9c61024ca7e167802a2a78092044929e1e1a4fd044c1ca0758e360ad929e30fa2320c583120449245024c1ca0758e364a7a4fe1e1830a30f8bb62f0a232a3280924914a9f38d80d600a8d8a52892dd29fc02a89aa3061e1802aa0c88d20358ef600aa832234859e03589234b7a4fd231d2deacb47af1b59b890dedc1e1b09e29044c1121e042cb1ac9e090a9c6b21b59b81074cc1243e86b25e6410f16680d600a8aaa0a9810e07482ca0de87ae363933220995b2248963a2af8d82588884223181d6072964238d9359231c0d618aacce8c188c6592933eb079575248d3320358aaa80681e28c183b245847af0b2837a04380d636392710dec2ca0748cf604383be0de8d8e46c437b0de82ca074810e0a98aaa35c87fe00a883e3638d82210882648c8e5aa6e908e86183ba463ab5a4a7927a1eb921d20fcd8e49b8aba497437b0a98aaa0de81e22a7aa2e2a8437b0b281d233d810e36383be46c42cb0748cf604382a62aa8e3620f89222b382ca80fa34680681de2f88c0a0ee9172a1b835d0b2c9222ac8ace0748cf60438aaa35c87fe46d882629f83ba464ab5a4a7837a0b29221248c922035810e4a3492300a82a6035883e2ad81d233d859a2ab892238d9366b3381d6072935a4ea4aaf00a80d62ad81d235c87fe2ab93665978c220cb94aa423a1861ebab0655e4aaf20f81d233d80d6248e12a507483f0748cf604382a62aa859a035802a20f89222b28ab64fd962a209a42607895a657a963618aa3062319336b079571248c10e07480d620f8cf60a98aaa166802a46e92662ab88260cb927e48e8ea6078942218aa3063b788c62f5919520fccf62b38ab22b1926246b81e28c183ba46241d304380d600a883e074a6b22b39115074c83e00a80d60a9810e3628d822aa8d72210961600a8aaa2b38ab2493a03e061802a84a91aa38d87fe209922e396a9ba4238f4eaa5921a4a294a6074483f00a80d60438d8e57c924a2b48ac257ba12a0ea93d5043c0d600a883e043892236395f1248c83e0438aaa0358cf64048d8e4ff410f248883e0a98aaa1668afa0988e364048cf6035a60e04387b6505825a40fa2912becaaa00a883e2488cf640480d64fd8aae9f79365248c83e00a80d6585484338d80d63b58e1e4c692de398975d20fc83e2b18ab22aa9012035802a21089229f78b5e0e8a4724c849234f6907e4f448434048cf60ee825a09881c64fc811e4ae483f2aa901200a8d8e20f93d60ee92b691c825a4fb81c62ae93f920fcd8e00a8cf657d472f2f3a9e50a9cdd63748d962aa8d721ff802a36388260a9884220f8ace2ac924e58295a23b695b6404908e1cba5d120fc8422aa80d61ff9d1257b958e57e8ac2397924aa6e901242393d6861883e3a648432aa80d633d89222ac8ac2744884249e901250148431ff8e56a6e908e8618e9a4ee88424049231248c0d61ff8afa744963e56b8c1e2484afb33d8aaa1ff8ace3068ee20de8a7e248ce562484a7f4ef901248d437b4a1901250442a72098dd23638d9635c80d61ff802a37a8dee0de82a658095ba5978c229ff8ede248c84285894a90decaaa03587fe4cc9d1259295b257c9012395884249c8e9a2be90b6ac788c63f8acbe8c197d608e89210a9c0d637488263658aaa00a8ab628193c62d7959a49495a230890124f88326586825a0618a7e0de82a691c932929fcc4229f53c72098d7233d942239593c5508c0d650890124a453c733d80d61ff8ede56d908e8618e9a20c884248ea43e4f1540b035937233d94714eac0d65945367035940a33d96014ccc0d64ff8cf657c51bb03591ba)) (q (ReplayFast.packedGroup 6 0x52849a9698f5e838947e3db901a3638e36035802a5f6865293f8e0a37b8ef686a92163358d1a3a69ed21a79f2d3a6c23a2b191d539bd42a51f417f01d8b1a5d68e6e7c69f22632817e76a4e6f26e89b26334b1b7479ce2746810e66a407741090468268f6201da5a67f5849266c99da0008cde915449301da5a667f42d32d7801200a84920b48b1a11986c21ac9ea25e8979e32b4b1b1ac84920b48d8a1668e36035802a6899e0e76580660529fd63d7a0e251f9eda37b940e4b79edd115de2e7c79a4276b8076052810e3d79f2a8388df251f9f350b4ce3633c92162d78d8a360801200a8e9a11984561168e8213f80c60b4a1aa39b8e2e4bea0422388b1a1ce4e9b38d8cf24858b323808b5e3608012167802a112a4fe0de84ca32bccae2c6c3061e444932d78d82004859a167802a3a68ea637a8e023b784921128b193c4df260439a4d2c6c0d693f8b1a3108c220bf84de173944250e83ba4b244933b78e0237a8aaa2d78d82167802a119846a1249cfa33b8b193b7cede3b8c4663808dea2aa8b5e360859e00aaa4e33a8cef21080d64b7aa2a1e087928938cee0c19c953b7ce02360859e00a844a33a4ea73a986b27834edb00a8ed93a9cea61ac9d053b6c466af190513a9ce9a166846a3a9823a3b685b61978fa282aa5a53b6c6b2765410f08e8a3204380753a9c6b26894e9b1668eda3a99a0669e99b63828e9a3a89a893b6c01216680d600a8e0637a8e023b78ee27339d563b69d593b8ce023818d82167802a11a844a3124edf0359cea75f9e726c49e753a9c0121668d72035802a3a99e6a73b9d8237ca7520529e7e1798ce2351aa0a76e8f963a294e13b6c5c2ab84ea71668ea67549cd237c8e0a7579d621708ea13a9c59a11a8e9a3a88ea67f09df637c814a08ca59e7f34ea73828dee779a5ba7ef4ea300480d600aaae13a6c5b61739de637c9df1394c9b2534487b65c9bde0529c1a708997208da5b1194c65251c422308a816d083c22208397fd086c21a21e45f364f824617c4bef2fb919d2d7c82638d802a1678e5686a92163628d822f3940e54688563638012035a3c63b4a84e3b082a63808e52397870a3428b6e2678996830954a2acc0d62d78cf62ac937218f93952d7c0d62d796412acccf62ac936a18f93912accac62ac93f1394c59e215802a3958e363628d822f3a3c6a1382a6092940e3b0951a363859a035a232aea87861e082b639487b240b483f20f8ac62ac9261397c8d620d88c5395c0d64b78ef61eb4e5338295e209681a64fa4a7f2149312367883a33d939d215c8561b586b26d948c729f88c536fe52a5f942ef6f1a4820bb8689357c6fe5c64d5b02ea4bd299ca66a734ceb70b86b27864c4330886b27679a3262fa1067434c231ac9ee52fbccf64744bd758494f64594b5b08998ad2b4e5ee2b447131c2871233a4ad35ea8a671ac972d293c02a2d648df94a88e25f947ef13984a22b4469b97b92fd18ac29230fab4a4f24623389a835125de3675b85e6738443709886a5004cd8e004437b5eb86b25cc42cb293a075043c7ee001409303592dd004c01237c8dee3748dea04385b216780d600a92de7f09caa6a09e761268bd5004c0120b2859a0de809220998750dec6fe1be8621024c2ca0de8e2638a8012024802a1e0878612587ba10da84e271a93e21f449700a82ca0de8e2638a809216780d63b492de3bd811220988f910dc7ba237437b00482ca362859a38d802a4859bc636f8a6610d8781004c2ca043859e1258e0a37b862609c80121a39fda1ee8a65004c012166849637b859e0438e0a18982ca00aa6762098379189c6266cf86c671846271b586c26e5437b9838e3609c807a0de8051125c0120b28d8a360810e166859e38d80d600a81a24b7ab2e4b888ca09c807a37ca60e0148826a0d837b38a8b3261d9502056862a1c68625068ce3606840130b2866e360810e167802a1a68e0638080120de88ca11284aa1259c61232d2b27cc469b0b2866e043859e035802a13c869a38280123bd8dee38282ca3628d82024810e166859e38d802a3a2872e308837a1258ad2271a8e62328e2a29949c730d868261d8022635469b0b28d8a3608e361a681a33748bce1cba8a60688ec11a6c59e13c80d600a82ca4b7849e1a6809238dab2e09ca72e0a78b0e1a9469b00a80922b442cb0b2869a382859e1eb869a0b28e0a37c8d8a3608e362be8bce2714afb035802a4b749c78f18ec1212cd5a18a469b1a680921678e3621282960a1829227182fea93484b20982ca3828df23628d82024859a38d80d600a884a9838aa21a9824e18a86263a8875a2374aa301ea18294d484b0b28092035802a21286a51cac0d64b78aa11a6c02a167859a0248d8236282ca209869a38d872a0a582860a489c72c3887d1cace3603586a609481aa06d8729212ce360358b1e094aa4206a8c3e1cacf4a2b0469b0d48e0a3818df238da60e1a68afa2128b1e2bf824e94da56e18a8626357830230f81662fb872a) (ReplayFast.packedGroup 6 0x1e1843e1e442db0bd830684542bf0af80d600a92de0b1cd8a38d940d0afc1d216799721669bde05281da2d7801200a9c2a0af82c611984ca1319c226128cda016822605b9afe34542c75be96f632b42bf167aa4d076c1d2360859a167802a0768e0611282dab028ee200a80120768dea167859a0748b5e3808d8211282da0af84523818842b02846620980d618f864231892525668262a9ea56e0b19565114c0d6ab8444b3808dea112999a7019c2e2b39cb90b6c1da38181d216782da3b89c1d0b6c4660768e0237a8b5e0748d8e360859a167802a11482da66644533808dea3818ced0b6dc0672e82da08c814a51fa54e3e49c9e3cc806a05b41db16781da11484a1076c1d2076859e6639c2208c9bd21669bfa16d8ea25c79cb237b9cad114c59e3b68b5d113cbcea8742bf71c9bda6669c0670b9cba08c847a5c741db07686da34381d22d78d8a3608012166859e38d80d600a82be11482f60bf877641497da1138e0a37b8c1a3bd8bce2adabaa3ab844286a83520d582860a4a4b62a38d0a485445300a82be1e4846607686da074859a16780d6114a24a3bd92de11344931a9847754083560d48e36035812203d825a0568f4a97d8bc62a38b99114c02a3ce444f6f6999a7019c2e33785b608c952e10742bf0768d0e074859a16780d600a84a213997da0b482c60af92d50b1cb5e38d873e0b18e3e48542d300a9be671c9c0e65e8dee3bd814a71b8e8a4bd41db035802a1678b5e34381da07e84e65f681d23628d8e3608e36a93a4fe3828dee3bd90e62f3a1aa4858d0a269899e265a0da0b49fea7178e5265e42d32db82ae01e81323638d8a836801238d802a9338cb62ac41fb1e087860bf84e9076c466128878e41441d3167802a0b48d0e3a6849207484ea1e0859e0b48d0e12481d213a802a3a68792074847616782d2343849213a905207e8b5e38d80d600a97da076921686a8ef69d382960c441db16782d2343849207484ea035802a4148e9a5f68b5e0c1801207e8476194859a39281da33e899e3108ef689284432fb81f236841db3428dee37c8dc69d38c4a27e823220f41d307e8e9a0b48b5e004859a16780d600a87120bd830607481da114a60a11687161c28d064beaa363bd92de33a9022308849a17091c5076c1d23a68b5e1c483060bd8e3603181da1c5844e4be8e2e48541db00a8781074ce9a2d787120bd849207e80121678e36035802a1dd81d200680ba1108da24858dca86a8ef68a989fe2ab41d33a68b5e1c482f61dd80121188d020c18d064be8cfe119849207e82d23438d8e1678e36035802a20983520d582960a1829230fa41aab081da3828ef6315a4d292fab3a2358bfa07381d21ca89be1d68246366475b20f92651cad66e5a2810e59f41db0a482860bd83064be877638d80d63878ec22c9872a076a0111c4c1fa3a680d600a87121e1449307e8e9a2d7807a0bf97723a68b5e0bf807a07e82d2166847612686b21d684923378c5268b99ca3518c8282789ae8b5992d314ccde126802a80390563d78f6e826901a1e18d1a1b689ae5a6a2d66b944937429cc212499a51d6cd8a38d80d600a8dee503875a4b79d0d1d6cd8a38d940e37b8476166875a672a74e16d8ea11d6c2d2337849a3a6859a035802a8038f5e82687864b786da40885b610744930528e6e80344770b4859a12486b27379e1667b9d6a11d949a3d7a5a507ece9a2d7875a12481fa1198c52306c59a167802a3064c531d6849207e8e9a0b48d0e2d7859e00a8cea3878afe2c78afa315a24e11987921e082fe0c196d1124cd8a1678e36035802a37b940e4b78ce907ec75a16780d600a81fa3828cea4b782d21d68d8e3628b5e07e8b1e83684923db901a3828d8238d8bce3b08b563358d1507ec2d234381fa3874c1baf195e11d6cc520b4849a3a68d0e2d78d8a360859a1678e36035802a20981fa306826237c8afe2c78c423b7a74e4b78e421d688ce32d818e5574edf03597da1e487825b28ad20c1ac99310c0d631084ea5f64c1b3b781fa2d78c520b4849a3a68d0e3628d8e1668e36035802a0bf824e1e48e1e306a48e131940e83680764b799c269d89b25d64edf07e8b5e31482d212681fe3a6859a00a825209682fe37c8792131914e3a8865e67090225618c2107ec0d600a8ef61678b5e16695e2382825a0298e9a0bf8dee0b48d0e3628d8e0048e3600aa1aa48587921e1a2de923a24a2db899e836a4ce90781f9314c2d212681fe3a68b5e004859a1678e36035802a019a5a61a58f6a3cc816e050814a0f8891e4088e0a578825a01e82fe029805209a8f4a3bd87921e1a1aa923a24a4858bc6314a5f53a6c2d2166859ea9391ee21a849a019a5a60528f6a3cc90321678e36035802a3a68cd6485a1aa3a9cef62484e9b2d7859e0b48d0e3a684f201e84e6a9391ee126a5a63db901a035802a34689ae8be82f20c08ea693f82323724ea716792fe38d80d600aa6763bda11686a92153a6c59e00482d2a9391ee166886a))) (q (q (ReplayFast.packedGroup 6 0x12a81d254180d654692e60d4835643b82be42f82ea244805a0bd8a2605097226418822090891a3809c51050c7d25c1968605085b205c880219942f70d58352613874a0bd8d4a70f42f728c822e13c91d5080c6c261381d21d282f66a982be0808252613874aa93ac8e12a8e0613c91dd0bdc74a074823a055951a4b99506b259a3e5c187d20b28a82540423b1d290bd074c74a0af95060748e761b095060749c4a1d2aa4e08e9c4e0bd9c460c184423c28faa08c8315110cd3e5468d7a5548a2628d9c3e84990e50c5c66a198846611e85da6f0aaf66a943071d28912a9342f75bb901a3ea891212ba62908ec74a541aa4e1b081d2712830671184ae0bd823a37f90e508eca3608e80063cb8f360d38f0a9b442f71d2950607482f671243071d295061b081d27128df60bdce7a93f42d31b0869e5c042bf47b84c505fc6b25c2407754380124bf951aa9382be058817e5c280765438012a9382be05f997a32a9aaa08281624bf970a035951a208950253196869f6ad42258a9064a2a72e8fa42bf54390de004407701d882d05fc56e47b40771f49501004c0760748d8a3608012167802a05f82d220982be9cb830661d8776468887d0afc8260b4817e01d82be0748d8a3638d82004859a1678e3600a82f611980d6188a83638a84420c58df2382a84e29f92de7979dda7ea8ace69b4443a0d8e2a61d8356188a5ee11980d613984f21c9807a3b384422e88b3e8be8b6a07f847637c8e0aa138a7e4b79e5e7769faa5c79a6d0c5e83638a9876188a5ee03587021bf84ea3b383169338443114a0d90c5c0d62da84910c1ce360bdc2f63908dee2f3a7f10bdc0d629f92de3bd81110b4c07607488260bd417f209817d076cbcea378e4105fc0760748d8a3608e3605f8dee0b48bce0768ed10bddfee0b6c2ce19542d305f80d600a8ef505fc02a01d81d236280121678e36390817e03592de0b6844a1e4844e29e417f03598764b78782acb4077074802a01d86fa1e081d201d86fa1678d8e1ee802a271801204d82be13aa6ae04696124a283be328407700481d21ee81360af859e139807504dc71a981407707482f638d8d8a3608bce31587ba97b802a0af8d8e004859e035813612880765f6ab2e47a82720d5835261da00a421a84ea2588ca9c4824a0968bed04dc71a5c640770bd8eae37b802a01d94761d381368b6945104dccf64dd40770c1802a0af859e1fb80d6167859a3b582be0bd82d207487ba00a801204dab360c18eae37b8e0a363a2da0cbacf6189835e0c5830e1ec8be22dba2ba2a584562c6949e01d975a2ae8ac652341370c182f63ab8dee3828ed607487ba0af8d8e166859e035802a4b582d22afa2da1a08032008a97e1158b1a01d817e5d689ae04d43070bd8e0a07487ba3638e369cb8c3627188ce0c18bb2110abc25d5813a2d3a91e3d244439cb859a16795e229343070bd81d236387ba00a89c6233871e38d8d8a3608bce315a5ee0048722830a4ce83689c2098a23a11042f70af859e074802a00487ba23686fa1c682c713984a229e42bf074801200a82be0c182c61eea2050b1c30638d82f648582be3808dea38181d2004859a00a8092126864213287861668dea380802a00481d20af8e360bd92160c18092381849a19088260b144cb1c0867a13246437979f9e7ea9a6e4c29dd9126c466126877e1c086fe19e9d4a132dfee29f449b1198782113c6fe19e82c675243070748e360bd921638a8e262cc82be3808e06363801216780d600a92deacb91ea23292e209c88260d4950261d824a0c188e21c783860568d52213a4860a792890c1c1d21678e02acb802a004882661d82be0c1844b3788a7e72686c27c543071678e02acb802a1668d8e38188ca47a8d8a360846634c844a83686c23c442f70af8e020748012167802a3278d2620982db03592dea0d8686acb87921be81120b1e28229f42bf3808dea0748d8a3608e362f3844e3b081db2f98e2aa1e41d33628d8238d81da0c18bce0748dea3808cf22d58ec1074c0d6167859a07482da00a80120af83060b182f63b582d23a28e3621aa1aa1268cd648542d30b49c65126c49a1708d46369906a840947e05284c71a79975126c69e71342f7035886a93faae217082f671342c70b18305114c1221a9430700a80d616782da3a942f71a79c6d0b6c1da0748012166859e00a82f60b68c5a3158bf22fda6821fea52a5c342f70af81da0748b5e166859e38d8b320f8a79a59c96a2485822a33f8cf25ca96965c742db0768b5e0048e36035802a32b82f63bda1aa48582da10f87850bdc1da00a80122d78cae13184661678d823638d8a07482be0c1859a38d80d60bd92de390a1aa1c292160b687850c1ce360358dea37b8df233f940e4b78de66668c4a08e8306131a6390c1ca6e72c986601689be0c19c9e906a3c2836430728c87e90bddc06666986672e814a08aa59d0afc1d216780d600a82be70b8ef61678b5e074aa4e5be96f60768e3600aa1aa48582da) (ReplayFast.packedGroup 3 0xd5973d050c74aa9386c2050951a244815207492e65418e3620b82be42f83560a182321efaa228a0852231f8c3e46a80a661a42ab5518259054c74aa93814207482f60349506035874a546815224aa4fe09088aa24182a9054ce3605442f707481421d2951a01e8e360bd89420c189fe92080a632ca4f90c1d506035874a8fa90ee20890be5c1815654842f70749506035874a54692e624aa4fe0bda3ea0d590ee20890be562970605597229f6a906258ad410bdc8aa226942e1d58891054c0d20c08152090e72e21f420348092d5050c202098874a1b08202439984ea938246)) (ReplayFast.packedGroup 1 0x54c3520b3929e0e1a8264099501050c15205082027fa81d21b095061d2951a4b990beb238d5620b87be1f4a08e))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031855117),(2,34418554925),(4,62224940),(9,98979),(10,98860),(13,7754327135428745),(14,12667235364909),(16,9023442998339604),(17,17622300129328),(19,2272270620561327335050),(20,11152187264132),(29,8351364502591032),(34,15147331832365),(36,34141731457),(42,8670640303837831),(48,25953648273),(50,4617676172417849869),(51,16245354471981),(52,50672273),(53,115389),(55,30255718603),(67,1461597374112614925),(68,9020278005891134),(69,4149727192546885252),(75,30253588496),(77,13150431567015),(79,17626457521818),(80,15279657611826),(84,2051378278521505660565),(93,2346345298499802767881),(94,8318657665518213),(95,15349182394419),(96,16385489084046),(99,28638002833),(101,27564261009),(104,9024754188117679),(107,4619998334533261837),(108,27557969553),(110,292715718190990559978861123085),(112,16386970984613),(115,7294318956584580),(118,4602026427112060578),(121,21246320705),(126,4186108591215298709),(128,25813921849),(129,4186672297880359484),(131,9356724936200),(132,898968500044133193557129),(133,17611280678929),(134,14312714542601),(136,4829585860177957380),(139,2152725694008227011081),(142,12254926893613),(144,25408647824),(151,14246716715665),(159,8105553995845254),(162,3842777284912680068),(169,14317584984144),(170,16451917128237),(171,26757640840),(177,31186832548),(178,4511953607520000666),(180,29977299001),(181,67224080),(182,25011502743),(183,13219148679213),(184,8319479991787565),(187,16655529109151),(190,4006598474976801417),(196,28491932173),(198,2346778279450769391163),(199,4006951485453440045),(200,3482383758785279543),(202,620171680910566754062250029),(207,1021879191800046741170321),(209,49353349),(210,12872326122628),(216,21311373995555),(222,17622163343488),(223,13214557421073),(226,13288410011295),(241,17616115662896),(247,96419),(251,22726117932),(252,30780246572),(253,17616115662860),(255,30645766701),(256,15690632595501),(258,30240481857),(259,6485212725006887),(264,8847113520485421),(269,7895618810359944),(273,31731325641),(283,25953390757),(290,48345936423),(293,4293912474326949935),(297,31870261293),(301,7048441744134788),(307,3465319684067065360),(318,98877),(319,8706651596091042),(323,25144677932),(324,23533000236),(325,31587128876),(326,25143612972),(327,31590274604),(330,12805221454893),(331,27564001837),(332,16103756338221),(333,16105366950957),(335,12942659635757),(340,34281456303),(344,61962410),(354,16241730279973),(356,25412061740),(357,31854512684),(360,25277581356),(361,3699105951912452),(362,17617463607341),(363,31724750892),(370,11153933145220),(375,6274515185719850),(376,15209863127691),(379,8389371485068951),(380,14312714542089),(387,5005537569939976),(388,59056776),(390,9023443391519280),(392,33200629397),(393,14318390290512),(394,1163753641889576836737674),(395,16661580728482),(396,17279518602914),(397,4511742502628858003),(398,8949635728571934),(402,14521833904683),(405,25012299415),(413,15146922622617),(420,3609646659247558681),(422,28368793764),(424,2003333144297623049),(431,17626315162128),(434,15967658790024),(436,13764334261897),(445,59087505),(459,4602061611483356834),(468,13218583966249),(488,2364612251669363194427),(491,17616119867520),(493,21783972996),(496,8315766709968941),(503,8952249492526125),(513,16247378249876),(519,115359),(521,49641004),(522,59091609),(523,25819444269),(529,4277660737147869229),(530,8386618268144782),(532,4582425426067488314),(533,23933823024),(535,12944274451620),(536,8354735256064045),(537,15142346099844),(538,12668319123498),(539,14662524026513),(541,1182753896725522791618093),(542,4186248295473242148),(543,28503784592),(548,17484859638326),(551,31726064804),(555,2125489478873862980762),(556,17548748602925),(558,8949633579515416),(561,13080634402878),(567,2365766757990356565120),(570,2143249838917807275016),(574,8950049662385215),(578,16243077732417),(584,4620638267918869668),(590,31854512779),(595,622594126294212876132236954),(596,6168417304649348),(597,13286389661316),(599,7191382291712044),(600,32677140525),(601,3910694570039812),(603,2143720824015351793705),(611,2346201817045163605520),(629,115354),(630,41497118),(632,3681703573491587136),(633,14318919776273),(639,13078485605508),(640,2051559161377206383754),(643,21246582881),(645,2236206640614327272492),(647,7755151769150094),(648,8318657665518125),(650,6903987313062990874),(655,24731742225),(656,3912690120793609),(657,15695472822345),(659,13009227423788),(660,10351839843208710),(661,3970464950956934298),(665,17620553779328),(668,25537051665),(669,115387),(671,4582425633840774207),(673,2346201817734237421096),(676,4258729331405120017),(679,9020279879662629),(680,7365099078881926),(688,14594348498072),(691,7634449879053),(692,17620554827904),(695,4602095831370792619),(697,6274522593386541),(698,31729752721),(702,34140914220),(707,6168417304645764),(720,16386427818540),(724,4620004126201282608),(725,17557215627426),(726,9016562296037901),(728,2365785722366912445503),(735,8813096582347413),(736,2309812767516221054596),(738,32677140673),(739,2051378630227789438120),(740,3483406380980062765),(745,24206461149209),(746,34418819768),(755,17556679805090),(757,28504586896),(773,4620072978535702575),(780,28642216089),(783,11153129673862),(799,5710401992201353),(805,4620673869442018978),(808,49623648),(812,11770663865476),(813,11153936034449),(825,43514104329),(829,49578527),(850,2189946124224068662317),(851,14179207298191),(854,2051487103508289498255),(855,12737173868711),(859,30645766793),(864,62248492),(866,62245420),(867,62233132),(868,16317982808109),(871,6767377869733435),(872,37294097),(876,13078485603460),(879,4619545353092947072),(882,15418970407440),(886,9024753373634210),(887,24206461147721),(908,13078485607044),(909,163),(910,28637742214),(912,17626471431330),(915,12597447169156),(916,3699934620833805),(917,8950050063992980),(919,1774244525010064587924),(924,9024754844257837),(925,31720032300),(932,2310316863661569583),(933,16037322249895),(943,1211281208776567092757549),(947,14592593963657),(960,12806297307693),(974,25819430040),(976,67224271),(977,34273574553),(978,14659030946950),(981,34129117712),(982,4511883240116155571),(990,30120426640),(993,3909182069426697),(1004,28494053919),(1010,17557216383650),(1011,903709348771282143224364),(1012,5710402661453956),(1021,8319484846735918),(1022,1107140115143763243635844),(1023,16243340901421),(1025,17626477194927),(1026,17615046115373),(1029,9023441780895789),(1037,16654183241260),(1038,1163753641891088125992586),(1039,3843235300226965129),(1042,3428763190996569220),(1047,2272956225643853982346),(1049,8422353468739117),(1053,12529939848749),(1054,8317003665267242),(1061,4041639699939617822),(1063,5992765329789990),(1065,7332458671182470),(1066,12668319115309),(1067,5991519788485140),(1071,12668319123501),(1072,15346466838052),(1073,17623904485421),(1076,8351708905550381),(1078,11635375547017),(1080,4042413748612268569),(1082,13836145468561),(1083,16242539317293),(1084,16246159464996),(1085,4257178462331357204),(1087,27555340844),(1088,1182772126662049215568420),(1089,114324),(1090,16247775326253),(1095,8314801683188244),(1096,1107140656316173442172058),(1101,16242539309164),(1103,7330053738224164),(1104,9023447165360188),(1105,4042416092590669855),(1106,8316180132059181),(1108,6274247715474468),(1110,4257884227614565421),(1113,55671392),(1114,3068228160705546260),(1115,6697835512530989),(1120,15347303340586),(1129,30114120252),(1145,12944269186093),(1151,24742807564),(1154,16105367754285),(1155,12939971073668),(1157,16661983347756),(1161,2678969353655821),(1169,6168419049741956),(1193,13012455740973),(1206,14105726479),(1208,17622164916352),(1215,28368266404),(1219,3464686366435344424),(1220,4582424599261642299),(1222,16661581501090),(1228,7190831454273612),(1232,2309813790616224084616),(1233,13834399855249),(1234,7647677060821641),(1237,2355353168464321270404),(1240,17484860686906),(1248,12048901414532),(1249,16317702818857),(1250,11153935504516),(1254,14109277762193),(1259,7364687702598281),(1260,15965234418188),(1267,17554118897314),(1280,16661983369890),(1282,6768410012205096),(1283,17555604464802),(1289,1182670669746668278989956),(1291,17484851773976),(1297,3699312110342660),(1302,5922332856619654),(1303,3158230141151548548),(1304,9022617698727992),(1310,115348),(1314,15830354054807),(1321,8706235918282402),(1323,2365785302908874869922),(1324,27295045165),(1326,11498338459785),(1327,1211282075159989040270498),(1328,3897384050215954577),(1329,8351984460060319),(1330,1967268544827628041),(1334,3699109181804041),(1337,30644963373),(1338,31584496173),(1339,6733227524704813),(1340,26485017133),(1342,30644972077),(1348,13149490730541),(1354,34560639165),(1358,9024754713187978),(1359,31853726253),(1361,32122936877),(1365,31316054573),(1366,2143864305882848905345),(1371,6556066421213229),(1376,57767468),(1378,16311526184493),(1380,31852931629),(1386,2309849960699147400237),(1391,13766482534537),(1392,27291899437),(1396,3753617053101087245),(1398,4258022064104151560),(1400,9054087987662892),(1417,12806297309349),(1425,59078188),(1427,29576996908),(1430,27564001324),(1433,3447377581674143276),(1437,4295673070035487789),(1438,54368812),(1441,17273598858797),(1449,17273598055469),(1451,17557205645869),(1452,8246431608280109),(1456,9024747328853549),(1457,7331290837710865),(1459,16315157924397),(1461,17475987358233),(1466,27566088748),(1468,31316855341),(1471,22591908397),(1473,16311525381165),(1476,12804817755693),(1477,13150429453869),(1480,2310120247737564354093),(1486,31316593197),(1488,12805221468717),(1490,8317833299724965),(1491,12805890976301),(1499,58816641),(1502,31316060717),(1503,15761771681325),(1504,7332601490134573),(1507,8423386415453741),(1520,22591902253),(1522,17622976533036),(1526,15418976698920),(1527,16309914768429),(1528,8246431611442733),(1530,14872038672941),(1532,30254909997),(1538,6627467172322860),(1544,15145852572204),(1545,3321064861374679596),(1546,6662652217346605),(1593,3753615057549023787),(1637,4258020139959853577),(1652,4367273267508898965),(1702,28504556081),(1713,7221729578511),(1720,14589372738180),(1731,34418817156),(1978,8703758923540616),(2004,16453532212395),(2039,2001853406999486473),(2100,4758337235311401481),(2123,7470652195152009),(2195,34426707155),(2196,25550747314),(2232,33750620868),(2252,31730014875),(2322,9023448234663561),(2343,2347050045330734800043),(2361,8212343525023881)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66147c377098e679142a73188df20a9478f557a1ce1d047571d586b91d6d21248a92964a392823a792751d5eb2a543473f126863b22789323828eea24a802a1cf90de4bb826209680a6034882238d80d600a823a1d08c36a1e8962429835e22e903e22083a218e47435068fb2459473f090872b035a3e9009c0261c041cf92081ce27f40ff03f8c3d14acc2e14a89d5183d5c21838a211c8dffa1ab93891c5cc3a8f7852b871833614a471347c84011c2c07a1ed470330e84851bdccca02184011a8c58e5ff468b355867f3328d9119dd7f200a46532588689190d7620ff80223d9460f24e97dd06bc04606b9a1117cd5920d645ef381837d16be5ee2e645a705597dd167e572407410f15b810d166cb862e3404f00f804d0c6c7960c64587aa8849915cc062169455b2e48029148d0d2004421b38a8219141d7e200a44f360a8591138cc3619d44cb4198029131c55a39d44a35ac8029126dbea16844931c1a3e1041c10603c84871ed83650cfd34632da15e0ad9fee53086fa0d687ba0cf447338d90a110ac54e47e440b12085050dfe55216b41e7207840a079a1e2207882a4e8418338d832ead8a41e172412f06086f62c2812d060c81e2c2ab223d4837e06093e5108e5f2410437f2c2ab223d481fe079837d0fac5625649be90c1d6ea83b96590abcd8e29742473ed8bad086c7e2b50420f0298cb1071cdf631e417705d800e0c181c5037c0d630ba9262bd80de064c4a22a540df3138af603781920558c2e083964644e420f570831e2de9781071c20e60741930648b6e2bda299064caf62a68be20648c71070c3ee16b41932bd8bbe207825a07941830ec92c5036c0dab2d40df2bd8dd6037818105dc21a17c40df2bd85fe070ab22091912a03784661e4ac09037cdd607181c20378c2e0ab81de13c81920918af6814ab2207885fe181815603583da05d8d2634b84e210883ea2a38a9652c88ae1e143eb30b8c0a8e0417730b8af60f6a74a14d833a05da29e1248a5505dc17647741930358fe6380a55105dcaf6ac8a19e035819205d886294b885a51d42af2bd8dd603781560ab42472bd8dd6037815609182ad0d1d4662b29469091c34630b80de07081c607781563758a6e0358c5e13c842a11c856a15c846a12698ea7e08246027a8820fa805e3df8d3a3c7900e14d80e62b6833a26b89b6289929a7d7447310a83462bd84c637581de07181c203784f229b80d6121847262a8586626448779485867a1447311c85b21a88d3e2069e4d10acdd607781c607080de13c83462bdab2216c8a6e132984a70a809e3388f423bc8e027098d3e36a86a241b84661218f06703976610a44cb37581de07181c203784f20d1860616c8a6e03584ca6159c76722847ea2086a23e08d3e3f59c8636b8e023a39c8d13ccc2e2bdab2205580d6479a5520ce8e020da8aee8b144cb15e8af6035849a386a52e6188ef223c8246495449b2bd84c50d1c0de07085fe2bd80d60d1849a1329bca6ef857a1319bd5132caf603584ca73985861319cf1132caf6035856a15c9d3e131ce02afe449b73b9bd215a9d390d1caf637580de0558d0e0abce1629d9705037c50e07882ae03781c217f8606375a8f600aa19e23e84662bdab227fa878613884e67889c5a7c2a54e7c1810e68e42af03785163758af60f682ae1268e3e2bd84a22bd8dd60708a962f883462bd80d616b8e0231e43473758af62a58c060f680de0ab851612681c217f81de13a8e2e035867e0d18cb10abc99e0ab449b485862e34b8e150abcd268b740df07085fe1818dd60f680de12682ae2bd8d8a529802a1e48a6a17b8741126c0d616b449326794850abcaf6ac840df00a850e86781e223e81c217f86060718dd62bd87820ab8e164e180de124ab227fa9c5a68e98c67c39f0a9609f11124eb2204e40df2bd94de2ee80dd0abc0d616b802a3638e022bb8d8a2bd9ffe1e0897a34da56a2f88c6e2ef9fea04e8499070c1563758af603582ae1158e161288a962f88c0a070a6a210141c33758af686781de071860617f81e207082ae05584563868e163bc84921288a962f88ae214583daa2383ee1358d26136974a32c862e131867e1cc44c723e849aa3c9fe9126da3a631849a7c244a32dba299126e43a7c144932bd8dd605582ae1158e1a3bc8e16071955630b81561158ae2124956d115d70616542af2bd8dd6070815614385261158d921438af637581c203583da3868e163bc95561268be22faa56a9cd8a9622b8d361359a460ab9fe9126c50e3758af638595563868ef205581c61158476124c0d6023a4d6a2c928a59096c605a847a2b28816577447b69f857a68041c333281c111dd4e662881c1115c3da8a78c2a2b88a0a2de899e3328a5a108808e50944530278f72a20444f60b854a5fb43070c1a81600341f7250835e38281f5112d9ea1539a91110cb72a7143175af97765ee4307a05860d0bdc54e427907a67599e253697f906ec1ba76142bf1f0a51a68741d313497c1) (ReplayFast.packedGroup 6 0x7b8869e7d081d212e991a0439d65232d4561129a9234f857a699a36669d894a22e846622b94e63248cc2a969a8a68c8cda0f3a2bd22bc08622b48bb5d896fe22bea1a0fd48ab813a27a00a9fe5227cc3665741431b0869e050489bb2386b643d48831b1869e6d9487b1b186b6685486bb1e9b6d218c4d65bc46431bf84ba1904073152857e01c454315b85421b5995105ac85693e86b21ad916901cc0726d794fa32480d65bf816a96f869e766a8367f687ba775a16623f88227f9a20e584416b8d99dde074816a62340738d99dde1b186b676c9d9a074988e05a96f21909dee1b686fe01c9cd63fa8cde123a09a980416b11984d612e9dee73589ba337816a346485b05584c519bd0f2440464b0948da219b8cf619943e30f8864a150854a5a8485345193d5213c0d66c343df30b80d631395820d98c0230385a247c80d630b83660f787b62c8a921211c832a8d8835168c5a2645837d20ec8524c4883a367954d20ac82a0799611210c21a304483f56683aa4ed481712fa6611aec6ba68047fbb3f8e111c0ea761c047b31ec826a87647b339a88c28768b82a0c47a760086c65fb475f3238535091c1e609144cf1339242263472f0799255149e26283e43db0f685261cb47572f88be68558b564df8bce3b047532f8ac0d1b9c6e61d7874e51446e71d494751afcf5a21d467f7b886b66ed467776786b66d8466f03b9259199c0ee47045eb03580ee4a4455303b91e1140d6ae3b244e337496aea2a8781117cf8240689ba47d416b26e90464138fee3c794d605aa0d10dacbaa00a836a19d86f25bf94790dac36a035837d0dac12e00e43235128332275431789286a50bee14a466426f138928902acc0202a87b503bc0ee2088369072e14a0ee919903bc2fa1ff81260c5923e072832603b83a2852917d072c31648a923e049ac1e072a14a45c41cb48f8126072826e48f8126b07919909bc32220b41cb049923eb07919a00a923e049a22242c902a1ff80ee2f283160be8e363a282b68a0a30623681e207581ca30f87b24a0826e49a43170c5836b0da82fa0ee92550dad28a46682faab28a0d0c5e1ce4a2aa6e0be91be0e891990bec0d64a342a73588e11049ced63a286bd047c11e2caa30a8d98bfa2f79821047c11e049807e0a998a20748316140845e1b1969d0a9c11e26b8b322cd8bde154801216483e2593868e0a9836a0be85d728e9225154c11e2cb41272d98b7a27d812634c96f1140c3161b196e1117cd7215f83161b196d90dad69e1ad96b90bed6e21ad97a50a9d6de1ad9795049c3d22d98b7a27d89ee3308bde300811e0da80121648dfa348a691047c3d22ff8bfa2ca8b362de8bde2d980860a8811e27da3024d0411f2cd8b2a02182a23008bde049811e5bf836600a8b2a2f5410f089857100ec03a355802a04380d62089a3e1298962364958a5c18cca331977e00782fa249893245b83cab5085021eba2921bc82a61dc878d0a9c8c65c1802e355845eb1882a659d4503007815600f835681ba4ce0a8842394880d236892890f2c3da00a8552a2986f23af42fb00e810e208802a3558d925df8cca5c194b2562896201d92fe54682d2540a7dab50410f043803a355802a2588d92332875624d410f00e8d5600a810e1bc8c362e288462daa1c62ca802a5629722154ad41043c42224f835a00a89620f2a8360be803a3558d9232ea5423318dee382810d108c02a00e83ca5c183360be84210f2c02a0be833a0f2842324b89d65db98110f2c35a00a8962108833a0be803a3558d9232e83c9108e19287399d10f2c93e0d9a2522758e0a30d82727f6941a948a2161bf826245d42fb00e8d5619f802900ec03a00a83ea0d6803b00a8822258803a332a9d254f94e65b380221bc868e42a403b00a896200e82fa0f286d642b43cb208802a6c986b61b1883e6f842fb00e83e200a855625884a620883560d4a8368548d4a21aa4fa36489261ac8cba4bb9bde65b9bf26fe82320f29bba0be842217585d27009a9ea4b8c65108dbde00a88ee199a4623e88cda0d39c023478df226c913d0bec86a24983e211984b252298467fb82fa02ba5362e887410f2ccde17186e61208422345403b00a87a615287fa25888220f2a4faa0da07a1a386866ca802287386c620580390f2c02a1fe87a615296f60f2855619b8ae6a9383560d4892624ca15235292ee4028d927068cba2529c2221e913e37c9c2a3518cda17a8c8614047a71fe802a25888220359972210a83693e91fe24989324bb900a1e985ba4d8952615495c5210c02a258882265386b61b1a4fa20fd0de81e86860bb88171dca2921d047fb00a896220885421fe88031b599451fee8361aca4f9155d182430855615096b51fbd72e5cc8c111fac7ea715858215d9c0d1fad9f268d856a65e46bb791858270746ab1ae8272543410f00a86aa0f986ce1ac9eb66869e020439eb11aac02a1aa9c0a70d857665d46ab1aa9c8a71f9c7a65f806a28c8d11050dc325c081411f8c56a)) (q (ReplayFast.packedGroup 6 0x1ad85dd13cc4f245241bb06e9a09174d9ee1ad995513cd15a1a7a5bd138c11a5f0449f21e854e6d5446b1f184f1103d9ba69c8572605436b2a18cf609dd37a4d741631f194b21af40ff3bb8369019c0fe0508162004806639e9c69019c02a035816203faa4e47f8232372891e0048e764b7aae60198696119846a73e8cf2abd885aa418cbe57d8a3a174416303f805693f40ff09d83560d48826004802a0158e360359876188a83697b8e2a05892e203fa72e39d88ce0548f4a41786a69f29119058c01200a805603592de3159006304a82639d40ff2098276a0d8e2a97b862209c98760d5835200a805638d80d64b88c120a6a8260548162103849ea61940a44694760ee90ea03f92c1103ce363b3830218a429b0048e750a2c29a0a242bb09c87ba9c98ec509dc056acb802a09d8c56546801220981a21a6a8a60aea89639d889e0f6ea8645942bb09d805654681a2a2988260048e660f6a009068c82600480561a186823248ca600f81a20ae43db00f82bb14e8e7509dc0562beab2d015c276015840e38382624c0951a0f680561a380d638382624c0825a0298ef610382ba13882762168d22349a535216e1aa05f951a38d8b56226862d175c14a22b843701aa1fa05b440f0ae80561a38792137a2450aec3da0158012209868e03582ba3bd8e0e91ca93ea3e826209687829d2a3c64c0a8e6aaa8e750aec05609d840e10d82ba0d5a31e101951910dc0561038276383a93e09884064d242bb015840e38d83da00482ba1ed835e30f84364c0885a383825910de246015440f0a4aa490c5dfea0358a3e495919a0ee928d015c0569cb840e4a24057035868e01583163bd440f1a389190c5c0d60c58785015c4e209d8e3610d88ba86a85d6015892e18b8cf2349a796a9391fe73e8232852813a10391dd24bc3da1758df63158e8a138801209d8d3a399a74a226846613093021648a3ea7ea0da24b99aa6009a4ab4399cd24bc92e2349e327cf8ace76c492f7899daa2b39f21234ca3a1d4cd7a8328005015c27622ea1aa10d84e238d80561d4862d015c2760f6951a0b485926d5887a004913637d8cf2349840650f805622b8a3a0fe896642e47530f68276546859237d801222e937e1d4a995175c27686a8c560f6801238d89ae4c68d3239988d25469136164943e17548d30f682769e5889b00492fe39d8d6a54045d76d582d217588ad10dc8ba226868e035843522ec68e54a489b09d868e22693020c382769cb868e22693020218406130a6ee55f874e584489ba9391fe08c891249544e313883560d48cc20f680121a382760358e7622692fe47f817ea93823222e892e1a9919a03b92561d883ba24092927a588d2253492f22e84e233083da0048e762098c8e3838d2a34b8262096a53606daaa922ec4e233083da0048e360a188ba3838262096885a31f48bb9cb8276330889aa93831247f489b13883521a380d63bd8d2e1e087924218905138ccc232383da1a38276035951a3bd8d2e1e084e28f1a8e5138c01239d951a1e4a72e209aaaa8c1871d0f6c2760f688625de82d221e857e38091350f6ce0213183da09d858a22688550f6c27622e858a43c83560d4868e035882e3bd8e6a3158df656a83da34b84e122ec27643b468f09d802a24c8e0243b8e0224a893200a82764c0977a8d990aa11d838a9dd8e0e098887d09dc27600a89322088e021a384f2201d4b21d0e5ee1d0a83638a950219b86c24424743235986e1b190f66ca468f09d8e0224a882224c802a1318cc24c0973a5de8f02539830e29aa1ce5fa874111dcc3a201427754a82761a387c61ee8e0e37d8e028d2a7260088476131468f20b827510dc3167fa427710da72e24688ba10d952a2098df609d8e0e004892e1a3a20209682629d2911a4c08686a0d8e768f1a8e6aaa468f24b88ba10d952a2098df609da5ee315893a1a38e2627291191a3e5ee31586861a38e4627295bd24ee0260c3911aa0d492f10da72e383a93e4a248bb10da72e38388ba1e084de0988bd5246d6120ef9165241e72e1c748bb37d882654a86fa22e8e62a0da3c51c7c9da33d961110dcdf6209952a38d84361e487861be8fca22e443754a88260048e0e37d843609d8f3a0cb90867fb83861a19fea2348ca6aaaa2961319302098865728f928910dc0d661d83521959086131930210d465797b8c5609c83520d5a00a304a8aaa09427709d86561c7a00aa8d48ff1ed835d23ee51a69a854e67548f33268c9e8a18535235c6d64474493124a339233e06a39d48cb2388a7e5c386c25ec471f1c7865522eced2a8daa0d038c05a03848af6e486b67a642230168221220d1360b4857e21ec8826da42d321e992505fc2d205f9791174c6b27a6444b515810e1129a92232857a6a59a6655197366529a6e8d988ba22b85d269d94e63248cc2a969a8a68c869e69381d212e981aaf599c1043c57e15d854a7e19dfa0438086a86867d043c57e15d9f868d99fb61529dfa53997623248cc2a969fca) (ReplayFast.packedGroup 6 0x1f805624d87da00a94e6323920e128402703182fa01f802a015893607da72e03e80260d6848e35d96410bec05607d837d031c05607d837e031802a5bf80560d640c701580c615696921bc40c70fa805624d80c60be825209881561288c8e383802a13b87110bec2fa368805600a81f6115919a0c3977a118445769182ea11584c90bec02a0fa82fa5708462015893605595465c5888e383aa610bec05624d83ea1818da200a81f6691846233082fa115849e46644570ba84f6115857660544f715e86a10bec05624d802a0fa860636881f669182fa0ba84cb5769805127d4fa0c34463031805624d88320fa84f600a8ed613b985e11888a61818896228888a36891ce46791e2472880e0c98a2a888446300a805614f40c70fa805624d85fa00a87160fa805624d85fa00a852a0fa805624d849e368825200a85fa57084ca3b58eea14885421288c9a11880c62a98759150c02a00b801e1188c8a53945230fa805624d85fa00a88865d0449f00a97162219075123c02a5398c92206ab2a9bd445762a82ea78c43eb015856207dc05600e802a0d6a3de30e833a3008bf630397220fa415b75f855e68040c330e8366871833611540838c28b0283b4057056802a0158eea24c80c20348082a74808653e8c9220883560d4a87aa0e84f252c956e2b5808a9074083056802a01580820dc893207d844d030c0820568eea015837224c80c207d844e00a446b1279135113c46a22040c300aa9d203088225d384f1030c02a53e80860dc88220d5956ea0ea06e022887d015c0820dc80d6113a3ea030815a020837218e893200a80560aa88222c494b21d0848d0aac2aa385444f05680823ba844e0ea8ca1113c0d203bc0ee4a540c305680820dc863a00e9a3e03080d230e835e0a5887d030c15a020837218e9a3e00e8d7e3828eea00a882230e94b214d8a5a0d7802e055a41e25a825aaeb8da20be83a217a40830568822020815a24c892a00a83520d580c2a74974e53e84f20e294b23baa83a2b5808a50640c3056893224a802a030844e0e290bd113c0c2113848f056893200a803a43b444f056802a030893243b815a18e80c224c802a5c18eea055a906a9391fe08c8665030c0820d5815a24c802a01580d6a0d987697b8ca638aa1ce18e94b214d8162482874205586ee9e9803aa4192d22839371020c15a24c892a00a8082030838a11340c3020815a24c802a030888200a846b11a844f96f86c6b0c40c3020815a24c802a18e951a1f18805020c0820568932382848e24a802a54681f643786ae148408305689323ba8e0a123892a02080d21898416092a2821994083056808203081f70568932382848e00e873e68fa25d020c15a24c8eea382848e00e8056020862607d928a09284171b186c26ca41f7189a11a8be841604e87a608d85521d99199020c15a24c8e0a123892a00a801e546852200e844e0208c3a07d45231f19705123c03a00a8522628801e01f8262af4865611388225c1444f1b184161139831105d1560ba91990e3e6a64f6438301f98a10c5c26297d82590b4e5ee21041a703581a5097d6aa3a08251056c25e0568f39073c7c605f81cd0b0c542200429f16b8745073c7d21f195c254692fe54041a7214933233d83ba4ad415b097815a1e180d68928ef5056c0d63bd81a63168e360cb8c36063a24a8a5829e0e587b20b09fee0e38db20738b76056a55a3aa882e004825e0158e160c5848ea7642c33ad8e36069a29630d829e1ec882e892818e09780560b08b420b442c30698c36892818e09782c20b4c0360c542c3069a29638d8c360a787b220b80122ca8c5a0e5832e25384c63ad8056385a24a063825e0c5a5a22e841a706988c2097a1664aa90ce7fa8dee209954696f41a72f5882e0048c5a0978056035a486813a24a7fa859e06982c27fb8eb23ad8e162c7824e2f182d297b86862e68c9e26a42d301580127fb8eb63858b1e3ac8eaeb05a24a81381969218c5a38d83820b480522cda2322e6835618d89a90b4c59207f8012609943e0219b5644d85d60b44383b05832e31695e2546869a0d5894d0b0c1a6b05a24a813882e38d8b960b083820b6938a60985de0988dfe1058ed1177d45a01e9519167e0420948a1e0b68356546859201fa04238d938a06085e28ac441739a96ae409a3c6004808639d436326883490cfcdd6957425fad980560358ed63bd89068a082b63d1ab5a8768eb620ba72e32895c630780128a088321ff825e55f8e5a1d38672ac68fda3f78fae3f190920d886ea1ea8e8694e8d42457954210585e68af9e7d097ce162aaa3060618e3655086464a2833e097939a4d18b9e595964258ba562281859d174cd764ff448f2748b3d09ec27a14e445f1b6a36607486fa19085d2177868e1599d7a4279d82620848e117468f66893b268199fe5ff845f027845e8a345df15f82f5174e36606e80725fd88fa6799a8669c981666e85ba973454fb0c854e21a8072b20454fb0c85de159854e17445df))) (q (q (ReplayFast.packedGroup 6 0x2a7401f0cba282280878600b801e00f82ce412410f015804200a808a03592de13d806601d8b2a16488da23886fa0548e55019c0762ca808a0108592004802a0158066384810e2278c5a31588c9043c08a010801201585920198e1262e815e01d8c362ca802a0358bf20698922010801201585920198e1201d8c362ca808aa098ade010801201585920198e1244e807600a80d69cba8327f94077010859200a807604381a26a6aa4d068c07604380d6010802a4b7808a164801238d805605f802e05581a207587821e18fca8c18e12397a1c207e41d702280d6010802a01d92de05f815601581d5068c08a035804200a80764b7817e055810e01581a2075d51e05041a305f8156315a826010859200a80561e1a306a538b7e397417f315a826010801200a805662e853a384953a8938d661e087865408ec2137a339043c0d6010802a4b78c560228592004805697b81620698be6043817e00f98ba384953a068417f015a72645e8ec5043c042022a5ee035802a4b78c5605881a62f9859200480560198e1262e803e1a0a7263b1871a139955901dc08a0108592015817e01d8356043ab2d01dc16201580421648ad201d92e206941630578279043c0562f983560438ca6389853a00f868245e8ec68658111043c042164802a01586866f182ee1c18ec6043407701580421648ad2a09802a05881a62fc8075069e8260b48a023048e6240d41630159876a0d86fa38a816105fc05601085922b4808a00a87ae0de83520d58a02007815690781821c7416336f8c11044c042164802a01588e2043ca7e044408b043a72e02285b20108592004802a01580d61e4878610b86daa2992de058860a44e9b32010802a015a72e1e1a8a61e4817e010851200a8e36015864a22a90da3d2a29105fc04229341631198e12137816270b98ae73d8f867a34163058987e6f699c296b822a837416305f969a8268f9a1978162619822a666417f6a5991e027822a84e41633e1969a6068f763d8a5a5043c08a010802a04381435848cf6506410f010802a0cb810e899a3061e1410f3168042145801200a8e3601580d6181913a07585fe078a28238487921e18d2e34c8d2613f82ce2f189aa0a7408b0108592019804216480120158e1218082c501dc0561fb86d65b94043010810e20b4043010803a68f882230e970600f815601d835e0228422907408b010882200e94c65c18156035a72ea41a3e901dc042208acd600e8e360158d86376808a01088225c1801ea81821a0508075022c0422089706007aa0600e8c3a35580561a6887605f92a61418941010c8220158042249808a225860a4a990ee220977a384408b544974243b4043208805601083562508162869974253a94fa1bc853602283caa0ea06d058c05601089420e2882252c80d63ff90c6058858a19b96a65a1815606983760f281cfaac941d069daa2648857e6ac416320894b238d805603592a6a0d88f25df876e3258e2a98b83e619b4043015894220880428d9a1a611da7761bc4043441a3c6015804223586b643cac8e4a981621dc8c361e3410f1ef8e3607385928d9810e06980861c8844230c871d110c1ce16481a60438056a748c3a18385b238d87be02187225bf977a1f180d6110a08e7fa8ff640544438d984ba1e184429338ac1069c10e1f3a25d043c1ce164868a043844e07387be38d80d602187227f98e361ef81ce0218722241410f07385921a2a3661ef8e3604380861c8890601580d61e1a1124b7844a18681a5043c1ce16481d21a287c61ef8056035846e4b783f6073859207487c61ef805611b809204383c511bc0568449eea8b341cf015846e073a112024446f11ba166241846e8598f3911bc7be1f1805693f87868848905073c46e209805603592de8e281cd11bc82614a87c61ef805603592de140a38a39caae207e846d14ac52a20987d21f1805629987ae0de85425709501150c7869ca890514ac7be38d805603587824b78d2e390446f2318856171846d148ce3601587f913ec02a9cb878513dcc5a23744cb021a301129c0d60df97f212942a70a98561129c322035882a30b91f2123c35a6b883650c8c32200a802693b80d625186f20ff893e0df849a00e8d5688685065574323009848e51e80860c8448f1298e363228c9212344a700984a630b80d631e85ee33444a793b8c2e3f980d6a15897621344a3551ad0106bc44a06b449f1298d922d58db63b0448f500803911bd1521b586b26d24463015867d115c05638880d607f8b269368da10fad93a08c9ad10becd8639041f707d98fa7e389ba7e641f707d98f626f9f9107dc9b623a40c73bd8027009805607d846e0df4027031805607d8026134837d009c05624d83ea009860616c80c60be84be00a955611981f6015802a23b84560b8805613e9ce66b19acd115c45615f857a69699ae0c39935115c45608c857674f9f76b1d9b09115d94266e9a860c3c21eb1d402700a83ea00997420be402700983ea03182fa) (ReplayFast.packedGroup 6 0x438f2e3fc910e3cc8fa608a805a01581527aa891212a8669054c0561a786b67d19f266e7a9ea6298cce7ce8466054410f0528221008c1a2008a9d202281a200884caa74808600780560438cce50f846612e81a667a9a926a29a126708d421028cde26b842a289a0d9069c06e01581a60a0806601b801e01581fa76298ae7a29e8273d814a078805a05b8f2e3c184261b686720d041fb119806e007805607e989261f991a16da3ca44b41fb119801e015805a07e9dfa7f29d66052809e33785b6a3141fb016801e01581fa77d821a75841fb016846600780560549cda51189ae261a0da13e8a261b6827a00141530528d4205b8f2e3cd834e3c28d7a2898d1e26ba0d9043c1a200884caa74806e015810e07e81526429e667ec9fb608984b20c2971ea6a84ba7ee98a66c641fb00881a2a7484ca043806601b80566069a926a29a1212c823ea6a832a65284baa8087826299a6eac4a8020da415301b805605481a708c8b59054c022068a9d2132810e052806a05b8f2e3fc806e01581fa6468ce67f2410f01b801e0159dfa62499ea7788a3a08981a5008c1a21d2806601b801e01582d2004829e0cba2968c8a30a04382ee0b68b523249fee0e1815245e86faa808022589a302119832a77e989267a9de25329df50cac01201b80560c2832a60699c215c9a890cac01201b8056052806a05b8f2e3c581fa6469fca75989ba834430b6429d4e69d9fb6016821b44b814a524410f06882d20a7a2968c8a30a01583f60f18232004846201583c60fd801e19d821a28e810e1ad9ecd0b3dfee8a082ce1e142d3019882d0a7c0d62419fe5019c82606880660a6e9d20224067019882600780566d8aa9e6dc40670a6829e0a088260078056402806607580220ce835e8598c3a194429b0a0829a2088f390a7c29e0a0829a2088ac220982820a688220b1c01e015913285987860ca429f30d8282a33429b2088906209a2821ee806509ee8c210941e3052805a5248509019c01e0158065050c03aaf486f101bc14201b801e01599ea69381e201f930268481d66a284ae0049a9209e99c212f8a7909ecd4212b85b6337a90a4068489078c06e050805669386c266641430a6806e01581e209e829e044943e32483f61e4830a0bb8b4a050429f01b829a01599661b59999068c01e01581a109ec01e01582790a6c01e01582fe078879209ec02a0749009078c01e01584d2068d00a0a6417f029ab55053c01e39d406f01b801e0a6806e0078056402406f007805601f93020758012068906250f8c8a078814a01b81fe09e8d4203b88d20869fb228b824e6c6a58e0539d4e244890220596aa05f9f96185884909ec1fe0529e8a7f29fb696c806a7f1816e0938f263cc9b1e8388fa696385be51f9d661989fd25aa89021859fa507eca3a08640ef0158436799406f078814a01f81a250f81d6004930201580ee7a29fca7ed81fa01a8e5205b9fc63cb8f263fc827a26b806d09ee7822569d666c7848241c40ef07881a250f807e075801201580ee1869e6601aa1fa82e40ef068807e075823200a8e3603580ee4959ff60e5864d086cd421d441fb08c9e89053c14e16f8f89078c07e068943e0758012007805677e81e277881a6007805608c9d89069e1fa00141a301f81d64c0801e015846613484be05f81a277d9d8a0699cd9078c01e015807e075801277e8a2628d8a3a77aa5a277841a73378232244a0ce19a41a3134817e12f846601f81d6004930201581a67a09cf67a28cde35081a20788d7a416834e34541d76288089069c1d616d854a004814a134817e119930201580d607e9fca4158cde6c7829e51f9fd20698a260868a2e0938a8a2c989ae3469042406a09a3ea82790a7cf8e8388f063e6827b107874e19641a709e865a0698fa109ec74e95f8489086c0124c08056289a5a238841fb07585b615284d205f84be119930201581a244b8f8e3e5a0e23c18f0a3e6865a1d3841e078968d075c54a00484d205f84be11993020159d6635081a20788d7a3c28faa07541e335085662898a3683ca5a226b9fc2756840a79d41d708c891219a41a34c0805612f81a27999fb2753912e3e381a70d38489068c5663508ef905fc01e0159e3a76d854a0048e767d0807e4c09f3a05f906250f8c8a7c983fa16d85b298e9d2905fdf42350846612f9d2a337840a10a89ae289a0f2798415f01599661b19a4d054c05608c9a4e08f981a044c4d235b410f004801e0159bb66599bb26d88d4208c88d1032c6c678e408b007805601dc44a7a280ca684406719d83f615283c5010d13a0e4860ab0f401f01088260108592004802a38d805602280762ca8c36019810e315817e233801e3ae8e123f2a72e1e4401f0198076022810e05f815e30d835e0a5810e010802a019808a03580762ca8c36315801e7f9410f019807630d8b2a022804200a805603592de13d810e00781520d48111054c056010859204380d600a92de02280762ca8c3601984f60078a7e72681a6)) (q (ReplayFast.packedGroup 6 0xf68021034da9a0084037035802201c802a4b78dce0258036892832e015813e209806e38d8dca368aabe1a0a1aa50380e20fc86e628f403701c802a03580224b780960cb805604fa24a209806e4c08e223848dce00d82da1a0a042093aabd00dc06e01c809603280564c08e22968803638d80d6008802a4b7a24a01f832e04f8e123708116ab8882686a940e03883f203497d900dcc368a5818e0a58ba200d40d355faa7a57140cb035802201c802a4b78096892832e015813e209806e30e967a8c881960219876032818286a80d24c0817ea698521034c0d6008807200a92de01b8826025a24a8c89876032a1aa03880860cb805604f819659e8182aaf82a20ad8dca80980d283ba2e1038c0d6008807200a92de025a24a01b878213583f214840d301b802a38d80568bf8a3e3b086e60fc940d032c02201c80d600a80960658dca8c88c3a4b7a24a11182961e19fea00d8a3d025c07200a829d024c06e38d8fca9e5a3c5022c06e4c080563b0a8968bf84d61e04073024808a01c82c620b409301c829d022c0720a78072015806e02488623848e360cba282ad8a4da187808a02194fa53a83563228de61ec882d022c06e218801e153845e53b4073022809201b94fa32496fe1db9fda12e877a1bc892607488628d980220078056208a4ce2e88b722dd9fee0258ec68b8845601c8e7a06e407301ba36600780720bd840e6a14097008801e035942e22481ce4d896d619c82e60af408b024806e218801e153845e022409301b844e024805601b94fa324801e13cab2a250409303580224b7806e024844e5ab801e13c806e01582ba5d3409301b801e015809253e8c9213c974e8449fd9024c01e015846aa4a806e022c8223c0406f02480ca007806e0ce84c600482dea44803901bc06e022802200780d68978095024c0d2024806e8c8887d024c092034c08a008801e035809703492dd024ce36032806e024a2961ca409330d809625c8091025c3360d740932caa33a88796822ed8fd22e6406f025809200e80caa44806e024801e025801224992ee20880e202280220359362073887eadf88720ea839a0a59351038c06e038892602440e30258012022802200780d6ac4a48203888221a0a4fa4d8867222440e30b3806d032c09201b8e36032807a038892638c802a0bf808a008801e03592ee20881ce50b80ee4d840e301b8092249802a032807a0bf808a008801e38d80d620892ee50bab7e4d883b60e681ce87389560c640d300e84c5032c092208809203280d201b892600a808a008801e03580e24d8942e07392ee03bd6d621c9669038c06e024892600a801e7fb82da05a40cb01b809224980ca8a08241032c0d60228022adf806e024942e032878a04ea1ce831887d032c06e022802203586f28a5839a0734093019808b0248089025c01e1314093024882e015806e844878602588c2241409701b8092015882e84487868a08905024c01e131806e249805600e8e360be406f01b808b004814d01bc01e01b82de00790de1b090be15583e2131806e0088e36015803a30e8d86022835261da836250a1ce4f3889638a873630482ca284913e0c58c6217a8236092997101bc01e437806e208801e437802201580d608e92de1f282b9022c01e437806f10582c21b19169019c092008c1a2008802a038802200a808a5648066008802a015806e025854a0324067068802200a8066038c08a075814254f4067068802200a829a0574023019882e0084097015806e6dc854a057406f019801e0159db61b186c21a79b62701974e7674023008806601b801e01580e26249db667a86c61b0869e6d89c06767987609c94361b6a39a1199d8a0ba891203b80963c68fc21da40ef019862261d801e015871a1c9842e7769fee05440e30088012019806e01580e2636981a64686c61b0869e0528d4260f986662f943611998ae08c891296685b216e85b6640813661f40e300880ee004805604381e2052805a089816e3cb8f263c5a0e20698097089806697b81a201586c653f82ea038a1b6025809e6af97466d380860d58272219a39a85041e304380660159a4e0579a1267094fe61d823e244809e16d86da106410f015810e693869e68c410f0048056052805a089816e3cb8f263c5a0e204381a778e9d2a44b9f41043c22601594fe1a782ea743809e03840ef0048022019805604381a635080ee693815e684891212a869e0d5823e9709a32a1e994a61d94361888e2a8da842e3b1ab1229f9a6d069c02201980567d086c61a79bb67b8987609c9436188871a8e6842eac49fa6054cec629f410f0088066015ab2e93f98761c6ab120a740ef016814a06880ee525a65d03bc14a00880660078e3601585b2043978a5e19e3a08986c61a780ee6dc9e1a0d0808e50f8272a0d862204d843a10fa39a0148ca630595023b18a1a379410f16c8022019805604385c216f85ba3cb8fbe054a60604d86da7c5891212a82ea1da415301581526be869e6ba4153) (ReplayFast.packedGroup 6 0xe7881e467409b004800663a9e4e08f8016018c03a13584ba7dd9d3e173a88215ca09a7d78f9a0238cce539865d016c01200198ea7938016017802608f91427e1893e25180fe0499d2247840070049e4e00e805e00188ee00a95567dd805a6c2806252e830e74f406300480268d69141016c01200e800601f83d202987b62758026450400700485620049e4e005803a0169a5e0269d3e338806202b9b0aa94820a0518f763ca800502bc07e134805e256983a27789d20bf8b4a0c4409b004803a697807e793801601797ce5f484be02b94ba9e0a4e62f089ae7dda5ea4068faa5da9b0a32c82b20334063004805a6979e4e0268f763ca80626c2820a0518005018c0120169a5e026a09a3e69e4e1739efa00580628429f49018c012793805e018409b0049e4e1738ce27be801601786e29799f4a6c28063181890a08c9205016c01200e9e4e5559f76336805a13484be7be9d3e0189b0a5bb904282686e21b79f4a7af87d65c540635d48f8240696ed016d7c200e4007004803a05b800601a8a269689f5d005c012793803a00598ea0169efa12b8061016c01200e801663a8112004803a0329b0a7939a5e082801663a805a00a8562119805e3228cc27dda58e74f80ae09f9f4a2409255016c4665f0401700480ca6c29e4e697820a15885da119803a02684aa12c847e0169efa7dd9d3e3308cf23a58c460ff80126e89f4a119948a0329b0a697814600e83d2365805e00a80e2143851618b80161bf9625005c0127d2805e4329ebe0f382660058f3e066837286a84cd038c0123578526898839221184cd032c01211980e263a9e4e0328561038c03a004805e119807e60e80a604c8bc25f397d2793856232c82b20339d3e1208061033c5fe51340a301792560049e4e24289023a59f49027c82a04e409702885f606740634c09f75017c06202782560278062017809662980ce385409f004809e7d7806263a809607f8b222c780ee4509f7637f89ba7939f8212c948297a904e3c780261a480e9027c01202740cf0048562abd8255018c012025837e01f9762004805e02580ae0df807e018a7d61164063004805e0f580e20258b1e02b837eb0893ae03380620939b0a2c89142009856279385fa1449f4a24083764f78bb60a28b49038c0120388e164c0837d038c01201780ae025a60a1808561017c0120179f5e027c09650f837d018c012968837d017c01274f80620049f7601798ea79392da6c2824e69785620aa8e527db4063004837e0049d3e017930263a405f004805e11f9e4d017c01202580ce017809e26b80627d7a0f20df406300481fe15c89b67dd80ee7db405f0048062017810d027c012027809607f80e63c8901a0389f7615c975a043df5e50f9c85038c01207f810e0048df67e08452793409700480960df40d72409f49025c01207f809603598ea04d9f7603884ba0459d3d04dc01203598ea02585626979e4e11980ce07f8d32130a0f274f9f5e03b9f6e09589b6551a0d27e0a36e3c340ef0048b223839141038c01203598ea025856279380ce34384ee03b9b0a0958b222c7914283c84a203840ef55190765c48e168598afe35340d700480961589e4e07f84be13684d274f9f76035ac766c295460938e15035c012242409700485626979e4e00a809663a84be13684d274f9f764159b0a912890a035409700483f20709a5e793846603381fe04d866a3e8834e3c580ee7dd8d32130809683c9d3e4509f5e8348b2226d9f6d03bc0ee347413700481c279380ce07f81367be84d612e9f7674f85727d7a48e83c413700483f211989161d89f860259f7603bace5045c0127dd85728d99f5d043e27a45040ef00489ae26e89827d740e37d78a427e040d70049e4e07f846619a8fa20d381c2033a48e2579f5e0358e0e37f824e7dd9f8263a89ba97a40d70049a5e7db826228c84da57589b27dd40cf00480ce0df40d3004ac29033c0120f480ce5ba90fe0238cce4188c3a8f5a0d6034812203d8f4a0c140d30048a2607f80ce69781b204b9e4e0018f2e3c58aea5ba808e333906211985622c49f6e45098ea8eb80963539f7674f89be83440cb004847e12c9d3eabd9f75025c0121198df613584c27e09efa74f8efe173809e1d3a139024c01203f8eea450408b00488b101cc01294980121ae856a15d998901bce3618b4067004881a4694057ad99fe500ec0120df4037004950d008c01247c401f0d6801301b803600498a201f953e564802200780d601c806620b814200e90aa3c0a1cea44ab7e01b801254f98a2050807e015894236888969da4067208806601cc06e00d8012628807e54f8cca564801e38d8056390807220ba1121ee90aa503886212eaa1e52ba3361e1407301b8036332805638d8e42004959200789264f394ee42a403701b807200a80220078e3601580d64b780960cb813e892aae203280363848e1a330809285595ce1d5808a3b0835e1e19fea2dc80869338116034849500dc0720258036063802a)))) (q (q (ReplayFast.packedGroup 6 0x14c89920f186d10f5caf6096400f207800d002c00a27843cf002930d0e3c00a0e343cb00286e50f1c00a20a4397002883d0e4c00a214420300282010e2c00a3fd428b00282890e1c00a2d840cb00280c90dfc00a5f6418b00281890dec00a104437700288350dcc00a422436f002a0050dac00a4b74367002ab390d8c00a4f5435f00295f50d6c00a57c435700292550d4c00a581434f00295fd0d2c00a565434700296110d0c00a4c7432b002932d0c8c00a4c1431f002959d0c6c00a1e443130029fe50c3c00a54c430b00295350c1c00a4bc42ff00293e50b9c00a4f74247002938d050c00a4ab40df002961d027c00a585400f07181922bd8e1636e82e60f4800e0fc83ee0278a9a0d89121027c00a9c882e607181922bd8e1637183d20038a160fc8632375a19e04b8c0a05080de2d19611003c1c62bd800e2648bba50f89e9003c1c60648af6385800e37583dd003c00a05c8af604b805e027800eaa081e657d400f002805e2bd812e20a824600381e60d1409f002809d0b9c1c62bd81928678e163758dc6028a71e92741c72bd81c62bd8c722db82e507dc00a238883a07d4143002810e050867a23941932bdabfa37b8af609b81910bec00a1e142f730e82f630280990bdc2ee3638a610bbc09a2fa8c022fd8c0e0baa36602b833a5c842eb8d98039047cb2a047a0ed0a6c23a0a642470028245059c0520d2851a059427f27c817109dc00a7fd41bf5488039065c29a382801105cc17207996320ee933a9cb962d05cc00a57940273808e06009416f26e819501fc07e00e402b14480ad009c16e00989b600a40eb088802202b40e3008840501ac00a038877e002817203a80e206f93a601a956506fc0e203a817242580e205c839e5ef4173079800a55a41472c383dd03ace3681380e2007814694d80ea06fa65a43a40eb00280e2207827605c9562514820609f83ba03a950909fd2ea03ac63e03a42070029fe905cc00a09d88125584147094945200781be99281469e5985d051cbd20ae8261039c00a1e040e3007829655f406b0e89305011c00a03881fe15f858e00e8b1e2c8a0f2011816a383806a09f820657589ba045824e039814687e8171081cb1e2c880463838e360818276590420709f803a83c816a08196224ff89ba0e78116138933d081c3ba0eb89da4ad40e300e8a2628d820693080d703880d6000405700280550b9c26e2a542e32f98c0e052420728e858e15f8169002c32200240130048205030c01203042a700482a50b7c01212342db004836d0b4c01251842cf00485a10b2c0121aa42c700487e90b0c0121f042bf00484850aec01217b41c300481c10adc0126cb410700481050acc01289442ab00485f10a7c01214b429b00491850a2c0121f74283004853d09fc0120b8427b0048fcd09dc01221b426f004ab4d099c01247940470048045092c0122174243004980908ec01246942370049f5108cc012279422f00485a908ac01287142230048585087c01266f421b004a31507ec012ae341e3004a701075c0124d541d3004aa15073c01259941bb004a95d06cc0129ce41af0049e3d069c01295041a30048e39067c012420419b004980d065c012696418f0049a5105fc0127bb416f0049f6505ac012790415f0049c8d054c01271e414f0049855052c0120d9414300487f104fc0127bd4137004980504cc0127bc412700499f5045c012626410f00487f503fc0121f940ef004988503ac01278740e70049acd00ac0127dc402700498f1002c026004800a00a40e300480e25749a55038c58e11e40d779b857669f40cf00492ce01140cb2a1a5e209d40af0048499026c0128f740970048701024c01260440633558d91017c72ea039289016c0120d683662f7a1f1005c01206b40073938739000c0160798012005800601780024958ef23d59f85000c012017801620780027e080928678dd207c818a6c24017004914200980120009f8245080160169f4a3ad8ef5016c0122409e4d005c0060179255001c0127938016004800679380027e080a2a89999663a40170879b09001c01269782367db4003004805a00080067db801600e8d960178e16386955613098ea53c9a5ea7c822e7d7405b004801674f9e4e016806263a9fde0358012025800674f9e4e016801601898ea7f788ee0008d9601797ce5f4809a028c012158409b05586065c595c20c7aa623868c2e9c240970049d3e01680067db80166c280960519a5d018c006000803a3659556385405b0049e4e0018a91000c0120019f6e697823600480020169d3d000c012697801679385ce1978fa23e78f063ca8a52000a8d9016c01200a800636585620288e15001c012016800663a9e4e005805e08f809a01891d247683ae0ee919e09b9199018c012005800602b98ea793823e01840af00498ea793823e0179efa0ba919aa639289026c01200198ea793823e016805e0269efa0ba882a466409b004800663a9e4e08f805a005805e02691d220a919a) (ReplayFast.packedGroup 6 0x32c80c902cc706a2d40970b0815a15d8546677408b0298091010c08a01087e267f408b063815215b8169021c0fa025405b0798329010c5761609c19005c0a600540270078e3632d800a009a24ab05832e0528c3690782fa010808a87698264e240430cb89d6029814a30d8026892801e38d8cb608182fa041800a9238bc690780d225f8172921ac162f7a04e316824a0218e32060938a3568eb22e689aa34984ee03081322048345005c0921a28015009c32e0528c360d18e360078026098807a38c825a01080da859832e27580a6031805a06c404300282620cb89d61348161009c1ca007832e2758e3632d80c202c802685982fa0584027034832e275814a30d801e26b897e38d8cb60218026028a41e4e280a601080c606ca3023844027029881200940b3030832e0528c3600780d226b897e27580a600e8e0a02c40c30cb814a30d801e01e824e06040b305186ce00940a739f8239019cbc205c405b039811a0be40470ce810d00fc3d230e80220af402f030822d006c0b204f81f5004c03e004800200b805a019817200680a608e8016a3f8046383816e06340a700484a5019c03e0988b1e00f405b0ba801300482aa02b401b098803d004c06600f80120068b1e0168b2205c823a024a0f2009401b09595463874013019803e38280120bb8019019ecf200fc05e019823e00f805d019c232045813600b856e152800205380ee1a2805b2928e063828059018cb0605c405b2c1812e0a6817100fc226049402f045857e04d401b09581763318061002c01e38d8066002802e068a41d002c03e03a805a007801a38d800a02980e204e400b019801e006807a0028e36172831100fc00a01980f203180ea007801a01e826e08a81d230d803200f826a09ca25a84b8aa287682b20f0825a1818315019c0ea016801e006807a0028e360c080660318c5605781ae3ac8eb602a814a2f7862a04a88bea34851a0a083ca0b1412b006801e0bc800a01980c6016815e06b8eb20c08c5638d807a02a814a2f78b9a18a829603a8286083818204a96fe50d8512166836504ac1be4e840670078296019805a041c1b20d140f3019805a06c800a08082d20d18c3608a880a0c740b305f933d01ac51e1458189019c2e209b80660cb8c5a956800a007801a01e8e3603a818208380a64e0828609ca482073812a09e821a0da40670028ed6016801e006807a38d806a02987b60528c3603a820e0a1a25a2a880665f290620b2406b007801a07a800a0968b1e95b8afe0778ed6016807a0b88e3609b80ea02c84064449062384838a322836a0df8dd208d825ead08c562f78c3689680f20a183020598b9a72583860db83cab3a806902cc0ea07a800a0968b1e0778ed6016801e006807a0b88e3609b803a0ae8d5637c8d8a02c80f204182860c08c3e0598bde14483720df821225b40b337c8ed601e8aa212d80b24e194be98b41eb0028275077c00a019405b00682b60c6401b00680e603a805a032801eac4a16603840db00ea84202b405b00680ca0028e3600780da0a182920a580ea055805a5178f79016c0ca00782860a480ea32c80be07381de08a833a2f6805a124833e0ac41df09092a2aaa40db0c6801900dc0ca38d9246036401b00680ca00780ea00d80e1073c2821698039038d716073403703a801a1f581de0388035077c22a30d801a03a80ca002834605888b6adc86c9058c0c60da81b1006c01a032816202e83caa198201058c0ca03a81560068e360078c3e080401b0068e3604ec1a206b8345006ca3e01780ca007801a00ca04e04e81b607781d2088816206641df06ba98e0d1413b03280ba1cc813a01783ca28f413b03280ba1cc82b206b8032006800a38d89520dd813a057e72e0d1413b1cc82066319e22745847e0f38379036cb0e8fa40cb09480c9002c9d60028c2e0f18e36007807a1ed80a604e80d9051c15e2439c2d04ec3c689c8b2204e40db0968c722ee8139002c9d60cd881e00286120178da200381e9032cda2017400b38d89d60d5833200681460b78c020ce8c2e303881e0cd83c6007944a01780ae31382ce368860629c81de44e803a0d6903a3b48bba31a8d8e032817208c80da23d80090d6cb723828c71062c1fe0db81ae1cc818a0dd83e90b7c02241880220f18c2e3338c260b743570ce8336007826600886f6100875e02843432f380c50cfc70e03941970d0833d05fd0e20d6413f31783ba0e4413305f813226c813d009c02606543430d0839e0ee85d10d0cd7607d933d0cfcd760e4401327c801205c41f74ad83ae0d041cb2c78171020e08602041030408171071cbba05c405f0178356072928d064c51e1468ff9003c00e0648039003cc2e2bd8192071a89e0cf800e20781f685b80a67a480a107dc33e003881e2bd8192071a89e9da83c68b5812e83c817220781c62bda19e08a81f50cfc3d607181920cf83dd0f5c00e07181922bd81773859546028400f0f5805e00381c60648af63858dba37580a205d978e)) (ReplayFast.packedGroup 6 0x200283b60058006002c00e0028329003c00a004aaca0d1400b002800e4d38012ab2800e5984017003809d004c01200580020ef801200580029cb83a60039415005c00e02780020eaa72e0b94013000a3f2003c3c601680020f180e620780060bf400b0ef8001001c3b2000c00e00980020c4a72e59883ae5064003000801202b801e002815e001801602d81aa30da2560be82ca8ec810a0a84017004803a35c800e029815e0018015004c0220008012003815e0098006202802e00c82fa08181e2006402306a8c360d1401300b802200380a6057800635ca32e00480170278e5a2028026a6e908e4268fc640a801605083220c9a169005c02e0098ba60e88aaa0d88dde02140130b8801e011827201a4003004800e000802e029801608b40030578e360098002382800a01f80f61ed814a30d8fb9000c02e0578026002810a041881a0658002380838200f802e8e34007001802a002801e10b877603a82920a184ee017814638180c100ac006003802a00da8a601c4037003800603182e2a39402b007800e029800638d800a0b8a8e600d802a031804203d807a0148272067404301782baa2f403700182e2a398026003809e0078e3600d80ca051813e3d28fb20b9403700283f20088e364c080363928e3e485806e03182a5003c14e38d800a00789d601780661c2400738d80260018246002801e0128306013814e00389d601980421ed404f0e88309012e72e0c3400702380563918e360098062002804e028803a02f81c20018152058814e029809e377901e400803603281868b0838e9cb834d00dc01e03a80f613484be1ed8049001c05e059817e134815600d8005013c2e2007800a3918e363608d8aa13804e017806605980ea01e87b602084d212f804b0128199018c0763b9809e0188d76024406338280862b1806101dc02e3918e360b5808a5b080a601d8cca12740932068001021c18e002405702180260154087053800e30babfa05d8ed6037808606a408f00b835d021c02e0d78e920d440073918005013c1ae013407300b828a0318015018c02e02580728cb80d500bc06200b82f60ab40070018171011c04605c404f0138171020c796090406b074817100dc79662e402f00b803636381f900bc02e00e80a230e809a30283360ce817a55b402f04b8e0a029802e0244063026833630e822a0a78265010e69e01e80e100fc07201089b2069403700f80ee00d803e049803e04680820188e0a048803202180ae055816e02e8069021c0a6085406300f81220468032021806217f8069018c03200f8082029811a0188039021c03202b408300f816101ac4ea0024063382821500fc0363318a4a29182da04d403700c8039001c1d6146813a22d800500cccce023803e291943e043808200f83d20238cce262a30a00c8a46018943e01a81a2007810202a8146049803501ac086360808200fa32e8c28cce0238a4603e898a50f811e0f481a208a814a0408bf60cb806a03240ab03c810210c8191020c03e8c28cce0238a4602180fa26280823828c75021d43e02a80a202183d20238cce262803e8c2803229180b232c80f202e810e058819102cc086032403300c828e23f40ab021803e8c28cce0238a4603e806250f80aa00c80f2043812a03b8126007803706680ca0cb803502ac03e8c283d2068408700fa30a333808e291943e0f48102068406b02980ba05c988a0db834202c80fd019c0f6017403f00f8062007a2560458cce023813200f8032018806636380a2083967a04b819a034a332056803700d8169019cb3a363943e028967a04b803e00c80620238cce0f481d206680ca034817202a84da03d84be044862201a818a0d0a9fe18280cd018c08e33383d226280da36380661ed88fe955828604c806211c40670f4943e0368086333808e01981829cb8131060c062043818106bc8b605c41ab08a8171033c0a603381aa1e681ad03fc0fe08741af6c59a6d06adaea786820a68c40ff03f87a21e7879a76740bf0fc8039019c0662ed813102dc50e05c40b397b803202f80b61a080b2a16419304a827e13a80fa8c2418f041805d060c0f204a417f16584da385417730b81c631c40ff03f817305d831e05c81e60c741774c581760f195c905dd31631781760ef8396ab2834905dc0269cb93c20f195ca0eb8175051c14603241779cb8349004c81a00441730ee95c905bc1fe07b416b07f81f1017c2620174167096805d058c1ca0174107041805d056cb1201741532bf805d053cb22017410b042805d03dc0f6017414706d805d04fc1aa0174027009805d04ec7d606440ab2fd80a9033c0a6033404f06e81d9012c04a013413726b897904cc9ae261412b27e8171049caf205c41232738171046c9d205c411725a8171043cd3205c4107048817103ecbb205c40f3266817103bcb1605c40eb046805d039c3a60e68329038c25601740db8c2a0f20f4a731030c0a2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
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
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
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
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  intro h16 h26 h58 h62 h70 h78 h88 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u122 := (R u58 (m.sepC 57 (by decide)) 58)
  have u57 := (R u62 (R u58 (R u26 (zu 57 0 [56,61,25] (by decide)) 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 (zu 57 0 [59,61,25] (by decide)) 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 (zu 57 0 [61,49,25] (by decide)) 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 (zu 57 0 [61,41,25] (by decide)) 26) 58) 62)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34190 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z932,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z932,Z932⟩,⟨(R u26 Z1520 26),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z177,(zp true [21,22] [16] 1 0 (by decide)),Z177,Z177⟩,⟨Z1064,(zp true [22,26,38] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1633 16),(zp false [3,30,63] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z354,(zp true [7,22,26] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1187,(zp true [31,38,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1890,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),Z1890,Z1890⟩,⟨(R u120 Z2877 120),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z606,(zp true [11,22,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1389,(zp false [17,24] [46] 0 1 (by decide)),Z1389,Z1389⟩,⟨Z2086,(zp false [6,29,39] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z3320,(zp false [27,29,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z972,(zp true [19,22,47] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1576,(zp false [3,17,18] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z194,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z194,Z194⟩,⟨Z1096,(R (R (R (zp true [22,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1096,Z1096⟩,⟨(R (R Z1676 u80 80) u88 88),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,28,62] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1207,(R (R (R (zp true [37,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1207,Z1207⟩,⟨Z1972,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1411,(zp false [18,29] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨Z2203,(zp false [9,17,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3388,(zp false [27,53,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 8 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z996,(zp true [19,35,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1592,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,11,28] [] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1112,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1112,Z1112⟩,⟨Z1780,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1780,Z1780⟩,⟨(R u120 Z2764 120),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z459,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z459,Z459⟩,⟨(R Z1301 u90 90),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨(R u62 (R u58 Z3176 58) 62),(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),(R u62 (R u58 Z3176 58) 62),(R u62 (R u58 Z3176 58) 62)⟩⟩,⟨⟨Z767,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z767,Z767⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3506,(zp false [29,53,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1019,Z1019⟩,⟨Z1614,(zp false [3,27,29] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z335,(zp true [7,14,62] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1152,(zp true [28,38,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1867,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z1867,Z1867⟩,⟨(R u120 Z2818 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,14,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u58 (R u26 Z1322 26) 58),(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨Z2058,(zp false [6,20,27] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z3258,(zp false [24,29,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [14,28,41] [] 0 0 (by decide)) u42 42),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1496,(zp false [27,63] [46] 0 1 (by decide)),Z1496,Z1496⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3585,(zp false [39,51,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 44 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z941,(zp true [14,38,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2328 109),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z181,(zp true [21,37] [16] 1 0 (by decide)),Z181,Z181⟩,⟨Z1071,(zp true [22,28,31] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1642 16),(zp false [3,39,53] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R (R Z2649 u50 50) u56 56) u60 60),(zp false [18,27,29] [] 0 0 (by decide)),(R (R (R Z2649 u50 50) u56 56) u60 60),(R (R (R Z2649 u50 50) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1191,(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1191,Z1191⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,28,47] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1394,(zp false [17,39] [40] 1 0 (by decide)),Z1394,Z1394⟩,⟨(R u120 Z2091 120),(zp false [6,29,63] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3352,(zp false [27,30,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z983,Z983⟩,⟨Z1580,(zp false [3,17,27] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,24,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1100,(zp true [26,28,31] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [7,31,47] [] 0 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1218,(R (zp true [38,41,47] [] 0 0 (by decide)) u42 42),Z1218,Z1218⟩,⟨Z1986,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨Z3105,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z703 78),(zp true [11,47,62] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1415 26),(zp false [20,24] [40] 1 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3462,(zp false [29,30,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 61 1 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1000,(R (zp true [19,37,41] [] 0 0 (by decide)) u42 42),Z1000,Z1000⟩,⟨Z1602,(zp false [3,20,63] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z310,(zp true [7,11,38] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1126,(zp true [28,31,38] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2785 u126 126),(zp false [20,24,30] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,47,62] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1306,(zp false [3,39] [46] 0 1 (by decide)),Z1306,Z1306⟩,⟨Z2038,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨Z3232,(zp false [24,27,29] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R Z775 u80 80),(zp true [14,22,37] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [24,27] [46] 0 1 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,27,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3524,(zp false [30,33,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,(zp true [11,21] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z1029,(R (zp true [21,35,41] [] 0 0 (by decide)) u42 42),Z1029,Z1029⟩,⟨Z1618,(zp false [3,27,51] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R Z2574 u122 122),(zp false [18,20,51] [] 0 0 (by decide)),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z342,(zp true [7,19,31] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1156,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1156,Z1156⟩,⟨Z1876,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨(R u120 Z2822 120),(zp false [20,29,63] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,19,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u58 (R u26 Z1326 26) 58),(zp false [6,29] [40] 1 0 (by decide)),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨Z2067,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2067,Z2067⟩,⟨Z3263,(zp false [24,39,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,31,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1501,(zp false [29,53] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3595,(zp false [53,54,63] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z959,(zp true [14,47,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u78 Z1548 78),(zp false [3,6,29] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨Z186,(zp true [22,26] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1082,(zp true [22,28,47] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1647,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z1647,Z1647⟩,⟨(R u120 Z2660 120),(zp false [18,27,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,(zp true [7,26,38] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R Z1196 u88 88),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z618,(zp true [11,31,38] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1399,(zp false [17,53] [40] 1 0 (by decide)),Z1399,Z1399⟩,⟨(R u120 Z2095 120),(zp false [9,17,18] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3359,(zp false [27,33,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z988,(zp true [19,28,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1584,(zp false [3,17,53] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u16 Z2455 16),(zp false [17,27,39] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [41,59] [32] 0 1 (by decide)) u42 42) u60 60) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1104,(R (zp true [26,31,41] [] 0 0 (by decide)) u42 42),Z1104,Z1104⟩,⟨(R (R Z1755 u42 42) u50 50),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [7,35,38] [] 0 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1225 u56 56),(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z1993 u70 70),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [14,19,31] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1425 26),(zp false [20,39] [40] 1 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,20,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3489,(zp false [29,33,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 6 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1004,(R (R (R (zp true [19,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1004,Z1004⟩,⟨Z1606,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z1606,Z1606⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z324,(zp true [7,14,21] [] 0 0 (by decide)),Z324,Z324⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [28,31,62] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2807,(zp false [20,27,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z509 u90 90),(zp true [11,14,22] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2047,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2047,Z2047⟩,⟨Z3237,(zp false [24,27,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z784 16),(zp true [14,26,28] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1471,(zp false [24,51] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3547,(zp false [30,51,63] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,(R (R (zp true [11,59] [16] 0 0 (by decide)) u60 60) u124 124),Z162,Z162⟩,⟨(R Z1036 u88 88),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1622,(zp false [3,29,39] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z346,(zp true [7,19,62] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1160,(zp true [31,35,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1882,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z1882,Z1882⟩,⟨Z2833,(zp false [20,33,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1365,(zp false [9,53] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨Z2077,(zp false [6,24,29] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u62 Z3280 62),(zp false [24,53,63] [] 0 0 (by decide)),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z883,(zp true [14,31,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1510,(zp false [29,63] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z968,(zp true [19,22,26] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1572,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z1572,Z1572⟩,⟨bk109.2.1.2.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [22,59] [32] 0 1 (by decide)) u60 60) u124 124),Z190,Z190⟩,⟨Z1091,(R (zp true [22,31,41] [] 0 0 (by decide)) u42 42),Z1091,Z1091⟩,⟨Z1664,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1664,Z1664⟩,⟨(R u120 Z2673 120),(zp false [18,29,33] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,28,37] [] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1202,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1202,Z1202⟩,⟨Z1956,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨Z2999,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,35,41] [] 0 0 (by decide)) u42 42),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1407,(zp false [17,63] [46] 0 1 (by decide)),Z1407,Z1407⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,17,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3378,(zp false [27,39,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z992,(zp true [19,31,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1588,(zp false [3,18,29] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2483 u80 80),(zp false [17,27,63] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,11,14] [] 0 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1108,(zp true [26,35,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1775,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z1775,Z1775⟩,⟨Z2734,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,37,47] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1255 26),(zp false [3,17] [40] 1 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2006,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z724,(zp true [14,19,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1445,(zp false [20,63] [40] 1 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3498,(zp false [29,39,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1008,(zp true [21,22,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1610,(zp false [3,24,29] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zp true [7,14,37] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1148,(zp true [28,37,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1849,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),Z1849,Z1849⟩,⟨(R Z2812 u56 56),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,14,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨Z2051,(zp false [6,17,53] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z3244,(zp false [24,29,33] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R u16 Z794 16),(zp true [14,26,62] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1489,(zp false [27,30] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3574,(zp false [33,51,63] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,(R (R (zp true [14,59] [16] 1 0 (by decide)) u60 60) u124 124),Z172,Z172⟩,⟨(R Z1041 u88 88),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1627,(zp false [3,29,63] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z350,(zp true [7,21,35] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1166,(zp true [31,37,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1886,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),Z1886,Z1886⟩,⟨(R u120 Z2869 120),(zp false [20,51,54] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z593,(zp true [11,22,31] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1383,(zp false [17,20] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨(R u120 Z2081 120),(zp false [6,27,51] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z3310 120),(zp false [27,29,39] [] 0 0 (by decide)),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z922,(zp true [14,35,38] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1516,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1516,Z1516⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z933 u90 90),(zp true [14,37,62] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z178,(zp true [21,26] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1065,(R (zp true [22,26,41] [] 0 0 (by decide)) u42 42),Z1065,Z1065⟩,⟨Z1634,(zp false [3,33,39] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1188,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1188,Z1188⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2878 120),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z607,(zp true [11,26,31] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1390,(zp false [17,27] [40] 1 0 (by decide)),Z1390,Z1390⟩,⟨(R u120 Z2087 120),(zp false [6,29,51] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3322,(zp false [27,30,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z979,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z979,Z979⟩,⟨Z1577,(zp false [3,17,20] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,24,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [31,59] [16] 1 0 (by decide)) u60 60) u124 124),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1097,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1097,Z1097⟩,⟨(R (R Z1677 u80 80) u88 88),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk49.2.2.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z372,(zp true [7,31,35] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1209,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1209,Z1209⟩,⟨Z1975,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1412,(zp false [18,63] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨(R Z2204 u122 122),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3434,(zp false [27,54,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z997,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z997,Z997⟩,⟨Z1599,(zp false [3,20,29] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),(zp false [17,29,53] [] 0 0 (by decide)),(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩⟩,⟨⟨Z300,(zp true [7,11,31] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1113,(zp true [26,47,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1781,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z1781,Z1781⟩,⟨(R u120 Z2772 120),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,38,62] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1302 u90 90),(zp false [3,29] [40] 1 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2029,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨(R u62 Z3182 62),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [14,22,26] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3517,(zp false [29,53,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,59] [16] 1 0 (by decide)) u60 60) u124 124),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1023,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1023,Z1023⟩,⟨Z1615,(zp false [3,27,30] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.2.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z336,(zp true [7,19,22] [] 0 0 (by decide)),Z336,Z336⟩,⟨Z1153,(R (R (R (zp true [28,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1153,Z1153⟩,⟨Z1870,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),Z1870,Z1870⟩,⟨(R u120 Z2819 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u58 (R u26 Z1323 26) 58),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨Z2060,(zp false [6,20,29] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z3260,(zp false [24,30,54] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,28,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1497,(zp false [29,33] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨(R Z2294 u124 124),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3589,(zp false [39,53,63] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 44 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R (zp true [14,41,47] [] 0 0 (by decide)) u42 42),Z954,Z954⟩,⟨(R u62 Z1534 62),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨Z2329,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z182,(R (R (zp true [21,59] [16] 1 0 (by decide)) u60 60) u124 124),Z182,Z182⟩,⟨Z1072,(zp true [22,28,37] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1643,(zp false [3,39,54] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R (R (R Z2650 u50 50) u56 56) u60 60),(zp false [18,27,30] [] 0 0 (by decide)),(R (R (R Z2650 u50 50) u56 56) u60 60),(R (R (R Z2650 u50 50) u56 56) u60 60)⟩⟩,⟨⟨Z359,(zp true [7,22,62] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1192,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1192,Z1192⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1395,(zp false [17,39] [46] 0 1 (by decide)),Z1395,Z1395⟩,⟨(R u120 Z2092 120),(zp false [6,30,63] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3353,(zp false [27,30,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,(zb 53 0 (by decide)),Z35,Z35⟩,⟨Z984,(zp true [19,26,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1581,(zp false [3,17,29] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,27,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1101,(zp true [26,28,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.1.1,(zp false [18,39,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1222,(R (R (R (zp true [38,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1222,Z1222⟩,⟨Z1990,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1416 26),(zp false [20,27] [40] 1 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.1.1,(zp false [9,20,24] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3464,(zp false [29,33,39] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,(m.conC 7 (by decide)),Z88,Z88⟩,⟨Z1001,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1001,Z1001⟩,⟨Z1603,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Z1603,Z1603⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z320,(zp true [7,11,47] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1128,(R (zp true [28,31,41] [] 0 0 (by decide)) u42 42),Z1128,Z1128⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2787,(zp false [20,24,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1308 26),(zp false [3,51] [40] 1 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z3234,(zp false [24,27,30] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z776,(zp true [14,22,47] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1466,(zp false [24,33] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,27,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3525,(zp false [30,33,63] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,21] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1030,(zp true [21,35,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1619,(zp false [3,27,53] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2575,(zp false [18,20,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z343,(zp true [7,19,37] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1157,(zp true [31,35,37] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1878,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z1878,Z1878⟩,⟨(R u120 Z2823 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z559,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u124 124),Z559,Z559⟩,⟨(R u58 (R u26 Z1327 26) 58),(zp false [9,20] [40] 1 0 (by decide)),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R Z2072 u56 56),(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3264,(zp false [24,39,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,31,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1503,(zp false [29,63] [40] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 Z2312 45),(zp false [17,18,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z960,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z960,Z960⟩,⟨(R u78 Z1553 78),(zp false [3,6,39] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z187,(zp true [22,26] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1083,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1083,Z1083⟩,⟨Z1652,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),Z1652,Z1652⟩,⟨(R u120 Z2661 120),(zp false [18,27,54] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,26,47] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1197 u88 88),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,31,41] [] 0 0 (by decide)) u42 42),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1400,(zp false [17,53] [46] 0 1 (by decide)),Z1400,Z1400⟩,⟨Z2097,(zp false [9,17,20] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z3372,(zp false [27,33,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 54 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z989,(zp true [19,31,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1585,(zp false [3,17,63] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2456,(zp false [17,27,51] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [47,59] [16] 1 0 (by decide)) u60 60) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1105,(zp true [26,31,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R (R Z1756 u42 42) u50 50),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R (R Z1756 u42 42) u50 50),(R (R Z1756 u42 42) u50 50)⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,53,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,35,47] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1226 u56 56),(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z1994 u70 70),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [14,19,35] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1427 26),(zp false [20,51] [40] 1 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3491,(zp false [29,33,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1005,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1607,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z1607,Z1607⟩,⟨bk113.1.2.1.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z328,(zp true [7,14,28] [] 0 0 (by decide)),Z328,Z328⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [28,35,47] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2809 u56 56),(zp false [20,27,30] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14,26] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1313 26),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2048,(zp false [6,17,24] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z3238,(zp false [24,27,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u16 Z785 16),(zp true [14,26,31] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1477,(zp false [24,53] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,29,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3550,(zp false [30,53,63] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,(R (R (zp true [11,59] [16] 1 0 (by decide)) u60 60) u124 124),Z164,Z164⟩,⟨(R Z1037 u88 88),(zp true [21,38,47] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1623,(zp false [3,29,51] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z347,(zp true [7,21,22] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1161,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1161,Z1161⟩,⟨Z1883,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1883,Z1883⟩,⟨Z2839,(zp false [20,39,51] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,21,62] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1371,(zp false [9,63] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨(R u120 Z2078 120),(zp false [6,24,54] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z3298 120),(zp false [24,54,63] [] 0 0 (by decide)),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,(zp false [30,63] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 48 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z969,(zp true [19,22,28] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1573,(zp false [3,9,39] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,24,29] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z191,(R (R (zp true [26,59] [16] 1 0 (by decide)) u60 60) u124 124),Z191,Z191⟩,⟨Z1093,(zp true [22,31,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R (R Z1672 u80 80) u88 88),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R Z2678 u124 124),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,28,38] [] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1203,(zp true [35,47,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1959,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,35,47] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1408,(zp false [18,20] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3380,(zp false [27,51,54] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 54 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z993,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z993,Z993⟩,⟨Z1589,(zp false [3,18,39] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2484 u80 80),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,(zp true [7,11,19] [] 0 0 (by decide)),Z270,Z270⟩,⟨Z1109,(zp true [26,37,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1776,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1776,Z1776⟩,⟨(R u62 Z2754 62),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1292,(zp false [3,17] [46] 0 1 (by decide)),Z1292,Z1292⟩,⟨Z2017,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R Z3153 u126 126),(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1447,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Z1447,Z1447⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,24,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3500,(zp false [29,51,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1009,(zp true [21,22,38] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1611,(zp false [3,24,30] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u113 Z2521 113),(zp false [17,53,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,(zp true [7,14,38] [] 0 0 (by decide)),Z332,Z332⟩,⟨Z1149,(zp true [28,37,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1850,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z1850,Z1850⟩,⟨(R u120 Z2815 120),(zp false [20,27,63] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,14,37] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨Z2053,(zp false [6,18,27] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z3246,(zp false [24,29,39] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z795 16),(zp true [14,28,31] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1490,(zp false [27,51] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3575,(zp false [33,53,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),Z173,Z173⟩,⟨Z1042,(zp true [22,26,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u16 Z1628 16),(zp false [3,30,33] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z351,(zp true [7,21,37] [] 0 0 (by decide)),Z351,Z351⟩,⟨Z1167,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1167,Z1167⟩,⟨Z1887,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z1887,Z1887⟩,⟨(R u120 Z2871 120),(zp false [20,51,63] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z594,(zp true [11,22,37] [] 0 0 (by decide)),Z594,Z594⟩,⟨Z1385,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1385,Z1385⟩,⟨(R u120 Z2083 120),(zp false [6,27,53] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [27,29,51] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z925,(zp true [14,35,47] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1517,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1517,Z1517⟩,⟨bk109.2.1.1.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 39 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z934 u90 90),(zp true [14,38,47] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z179,(zp true [21,28] [16] 1 0 (by decide)),Z179,Z179⟩,⟨Z1067,(zp true [22,26,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u16 Z1637 16),(zp false [3,33,63] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2626,(zp false [18,24,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z356,(zp true [7,22,37] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1189,(zp true [31,38,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2880 120),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z611,(zp true [11,26,47] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1391,(zp false [17,27] [46] 0 1 (by decide)),Z1391,Z1391⟩,⟨(R u120 Z2089 120),(zp false [6,29,53] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3328,(zp false [27,30,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z980,(zp true [19,22,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1578,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [31,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1098,(zp true [22,47,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,31,37] [] 0 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1213,(zp true [37,47,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1981,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [11,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1413,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1413,Z1413⟩,⟨(R Z2205 u122 122),(zp false [9,18,24] [] 0 0 (by decide)),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3437,(zp false [29,30,53] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z998,(zp true [19,35,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1600,(zp false [3,20,39] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.1.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z308,(zp true [7,11,35] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1114,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1114,Z1114⟩,⟨Z1782,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z1782,Z1782⟩,⟨(R u120 Z2773 120),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z489,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z489,Z489⟩,⟨(R Z1304 u90 90),(zp false [3,33] [40] 1 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2032,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨Z3211,(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,22,28] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3519,(zp false [29,54,63] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,59] [32] 0 0 (by decide)) u60 60) u124 124),Z139,Z139⟩,⟨Z1024,(zp true [21,35,37] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1616,(zp false [3,27,33] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z340,(zp true [7,19,26] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1154,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1154,Z1154⟩,⟨Z1873,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z1873,Z1873⟩,⟨(R u120 Z2820 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,19,22] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1324 26),(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2062,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Z2062,Z2062⟩,⟨Z3261,(zp false [24,30,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1499,(zp false [29,51] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3591,(zp false [51,53,63] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z957,(R (R (R (zp true [14,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z957,Z957⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z184,(R (R (zp true [21,59] [32] 0 1 (by decide)) u60 60) u124 124),Z184,Z184⟩,⟨Z1076,(zp true [22,28,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u16 Z1644 16),(zp false [3,53,63] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2651 u50 50) u56 56),(zp false [18,27,33] [] 0 0 (by decide)),(R (R Z2651 u50 50) u56 56),(R (R Z2651 u50 50) u56 56)⟩⟩,⟨⟨Z360,(zp true [7,26,31] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1193,(zp true [31,47,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,31,35] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1397,(zp false [17,51] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨Z2093,(zp false [6,33,63] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z3355,(zp false [27,33,39] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 53 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z985,(zp true [19,28,31] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1582,(zp false [3,17,39] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,27,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [41,59] [16] 1 0 (by decide)) u42 42) u60 60) u124 124),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1102,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1102,Z1102⟩,⟨Z1731,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z1731,Z1731⟩,⟨bk113.2.2.2.1.1,(zp false [18,39,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [7,31,62] [] 0 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1223 u56 56),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1991 u70 70),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [14,19,22] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1419,(zp false [20,30] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3465,(zp false [29,33,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1002,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1002,Z1002⟩,⟨Z1604,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z321,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),Z321,Z321⟩,⟨Z1130,(zp true [28,31,47] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2801,(zp false [20,24,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z500,(zp true [11,14,19] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u26 Z1309 26),(zp false [3,51] [46] 0 1 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2044,(zp false [6,9,29] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z3235,(zp false [24,27,33] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1467,(zp false [24,39] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u107 Z2241 107),(zp false [9,27,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3545,(zp false [30,39,51] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,(zp true [11,22] [16] 1 0 (by decide)),Z160,Z160⟩,⟨Z1031,(zp true [21,37,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1620,(zp false [3,27,63] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(zp true [7,19,47] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1158,(zp true [31,35,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1879,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z1879,Z1879⟩,⟨Z2828,(zp false [20,30,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z565,(zp true [11,19,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1360,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1360,Z1360⟩,⟨(R Z2073 u56 56),(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u62 Z3267 62),(zp false [24,51,54] [] 0 0 (by decide)),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1506,(zp false [29,63] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z962,(zp true [19,21,37] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u78 Z1559 78),(zp false [3,6,63] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z188,(zp true [22,28] [16] 1 0 (by decide)),Z188,Z188⟩,⟨Z1089,(zp true [22,28,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1655,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z1655,Z1655⟩,⟨(R u120 Z2666 120),(zp false [18,27,63] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z365,Z365⟩,⟨(R Z1198 u88 88),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1953,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z1953,Z1953⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [11,31,47] [] 0 0 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1403,(zp false [17,54] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3373,(zp false [27,39,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 54 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z990,(zp true [19,31,37] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1586,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1586,Z1586⟩,⟨Z2478,(zp false [17,27,53] [] 0 0 (by decide)),Z2478,Z2478⟩⟩,⟨⟨Z263,(R (R (zp true [47,59] [32] 0 1 (by decide)) u60 60) u124 124),Z263,Z263⟩,⟨Z1106,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1106,Z1106⟩,⟨Z1768,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1768,Z1768⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1227 u56 56),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1995 u70 70),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨bk109.2.2.2.2.1,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [14,19,37] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1438 u60 60),(zp false [20,53] [40] 1 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3495,(zp false [29,39,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1006,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1006,Z1006⟩,⟨Z1608,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z329,(zp true [7,14,31] [] 0 0 (by decide)),Z329,Z329⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1833,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z1833,Z1833⟩,⟨(R Z2810 u56 56),(zp false [20,27,33] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,14,28] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u58 (R u26 Z1314 26) 58),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨Z2049,(zp false [6,17,27] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z3239,(zp false [24,27,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z786 16),(zp true [14,26,47] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1487,(zp false [24,63] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3551,(zp false [30,54,63] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z166,(R (R (zp true [11,59] [32] 0 0 (by decide)) u60 60) u124 124),Z166,Z166⟩,⟨(R Z1038 u88 88),(R (R (R (zp true [21,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1624,(zp false [3,29,53] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z348,(zp true [7,21,26] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1163,(zp true [31,35,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1884,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨(R u120 Z2867 120),(zp false [20,39,63] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,22,26] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1381,(zp false [17,18] [46] 0 1 (by decide)),Z1381,Z1381⟩,⟨Z2079,(zp false [6,24,63] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u120 Z3299 120),(zp false [27,29,30] [] 0 0 (by decide)),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z906 u50 50),(zp true [14,31,62] [] 0 0 (by decide)),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1514,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1514,Z1514⟩,⟨bk109.1.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 48 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z970,(zp true [19,22,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1574,(zp false [3,9,53] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,24,30] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z192,(R (R (zp true [26,59] [32] 0 1 (by decide)) u60 60) u124 124),Z192,Z192⟩,⟨Z1094,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1094,Z1094⟩,⟨(R Z1673 u88 88),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2681,(zp false [18,29,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z369,(zp true [7,28,47] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1204,(zp true [37,38,47] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1962,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨bk107.2.2.2.1.1,(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1409,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1409,Z1409⟩,⟨Z2196,(zp false [9,17,30] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z3382,(zp false [27,51,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 9 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z994,(zp true [19,31,62] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1590,(zp false [3,18,51] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2485 u80 80),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z271 u14 14),(zp true [7,11,21] [] 0 0 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1110,(zp true [26,38,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1778,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1778,Z1778⟩,⟨(R (R Z2757 u50 50) u56 56),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R (R Z2757 u50 50) u56 56),(R (R Z2757 u50 50) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,37,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1293,(zp false [3,20] [40] 1 0 (by decide)),Z1293,Z1293⟩,⟨Z2018,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R u62 (R u58 Z3169 58) 62),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R u62 (R u58 Z3169 58) 62),(R u62 (R u58 Z3169 58) 62)⟩⟩,⟨⟨Z750,(zp true [14,19,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1456,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z1456,Z1456⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3501,(zp false [29,51,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1017,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1017,Z1017⟩,⟨Z1612,(zp false [3,24,39] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.2.1.1,(zp false [17,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z333,(zp true [7,14,47] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1150,(zp true [28,38,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1853,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z1853,Z1853⟩,⟨(R u120 Z2816 120),(zp false [20,29,30] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,14,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u58 (R u26 Z1320 26) 58),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨Z2054,(zp false [6,18,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z3252,(zp false [24,29,51] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z796 16),(zp true [14,28,37] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1493,(zp false [27,53] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3578,(zp false [33,54,63] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z175,(R (R (zp true [19,59] [16] 1 0 (by decide)) u60 60) u124 124),Z175,Z175⟩,⟨Z1044,(zp true [22,26,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1630,(zp false [3,30,39] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.2.1,(zp false [18,24,27] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z352,(zp true [7,21,38] [] 0 0 (by decide)),Z352,Z352⟩,⟨Z1185,(zp true [31,37,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1888,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),Z1888,Z1888⟩,⟨(R u120 Z2872 120),(zp false [20,53,63] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z599,(R (zp true [11,22,41] [] 0 0 (by decide)) u42 42),Z599,Z599⟩,⟨Z1387,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1387,Z1387⟩,⟨Z2084,(zp false [6,27,63] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z3318,(zp false [27,29,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),(zp true [14,37,38] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1518,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 39 4 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z936,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z936,Z936⟩,⟨(R u62 Z1528 62),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z180,(zp true [21,37] [16] 0 0 (by decide)),Z180,Z180⟩,⟨Z1070,(zp true [22,26,62] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R u16 Z1639 16),(zp false [3,39,51] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2628,(zp false [18,24,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z357,(zp true [7,22,47] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1190,(R (zp true [31,41,47] [] 0 0 (by decide)) u42 42),Z1190,Z1190⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2883 120),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1393,(zp false [17,30] [46] 0 1 (by decide)),Z1393,Z1393⟩,⟨Z2090,(zp false [6,29,54] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z3351,(zp false [27,30,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z982,(zp true [19,26,28] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1579,(zp false [3,17,24] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,24,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1099,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,33,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z386,(zp true [7,31,38] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1215,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1215,Z1215⟩,⟨Z1983,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,⟨(R Z3047 u124 124),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1414 26),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2206 u122 122),(zp false [9,18,63] [] 0 0 (by decide)),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3460,(zp false [29,30,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z999,(zp true [19,37,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1601,(zp false [3,20,53] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z309,(zp true [7,11,37] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1115,(zp true [28,31,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2776 120),(zp false [20,24,27] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1305 u90 90),(zp false [3,39] [40] 1 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2035,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨Z3220,(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z774 u80 80),(zp true [14,22,31] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1464 u124 124),(zp false [24,27] [40] 1 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,27,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3521,(zp false [30,33,39] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),Z141,Z141⟩,⟨Z1025,(zp true [21,35,38] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1617,(zp false [3,27,39] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [7,19,28] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1155,(zp true [28,47,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1875,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z1875,Z1875⟩,⟨(R u120 Z2821 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,19,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u58 (R u26 Z1325 26) 58),(zp false [6,20] [40] 1 0 (by decide)),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨Z2064,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2064,Z2064⟩,⟨Z3262,(zp false [24,33,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1500,(zp false [29,53] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3593,(zp false [51,54,63] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z958,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z958,Z958⟩,⟨Z1547,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1547,Z1547⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩⟩,⟨⟨Z185,(zp true [21,62] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1077,(R (zp true [22,28,41] [] 0 0 (by decide)) u42 42),Z1077,Z1077⟩,⟨(R u16 Z1645 16),(zp false [3,54,63] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R (R (R Z2654 u50 50) u56 56) u60 60),(zp false [18,27,39] [] 0 0 (by decide)),(R (R (R Z2654 u50 50) u56 56) u60 60),(R (R (R Z2654 u50 50) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,26,37] [] 0 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1194,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1194,Z1194⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,31,37] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1398,(zp false [17,51] [46] 0 1 (by decide)),Z1398,Z1398⟩,⟨(R u120 Z2094 120),(zp false [6,53,63] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3357,(zp false [27,33,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z986,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z986,Z986⟩,⟨Z1583,(zp false [3,17,51] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2435,(zp false [17,27,33] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [41,59] [32] 0 0 (by decide)) u42 42) u60 60) u124 124),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1103,(zp true [26,28,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R Z1754 u50 50),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R Z1754 u50 50),(R Z1754 u50 50)⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,35,37] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1224 u56 56),(zp true [38,47,62] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1992 u70 70),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [14,19,28] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1424 26),(zp false [20,33] [40] 1 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.1.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3488,(zp false [29,33,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1003,(R (zp true [19,41,47] [] 0 0 (by decide)) u42 42),Z1003,Z1003⟩,⟨Z1605,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z323,(zp true [7,14,19] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1139,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1139,Z1139⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2804,(zp false [20,24,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z503 78),(zp true [11,14,21] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u58 (R u26 Z1311 26) 58),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2046,(zp false [6,17,20] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z3236,(zp false [24,27,39] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z783 16),(zp true [14,22,62] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,(zp false [24,51] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨Z2242,(zp false [9,27,63] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3546,(zp false [30,39,63] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,22] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1035,(zp true [21,37,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1621,(zp false [3,29,33] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z345,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u124 124),Z345,Z345⟩,⟨Z1159,(R (zp true [31,35,41] [] 0 0 (by decide)) u42 42),Z1159,Z1159⟩,⟨Z1881,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z1881,Z1881⟩,⟨Z2831,(zp false [20,33,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z571 16),(zp true [11,21,22] [] 0 0 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1362,(zp false [9,33] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨Z2076,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),Z2076,Z2076⟩,⟨(R u62 Z3268 62),(zp false [24,51,63] [] 0 0 (by decide)),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,31,41] [] 0 0 (by decide)) u42 42),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1507,(zp false [29,63] [46] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 10 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z967,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z967,Z967⟩,⟨(R (R Z1567 u90 90) u126 126),(zp false [3,9,20] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z189,(zp true [22,28] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1090,(zp true [22,31,38] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1658,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z1658,Z1658⟩,⟨(R u120 Z2667 120),(zp false [18,29,30] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,(zp true [7,28,31] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R Z1199 u88 88),(R (R (R (zp true [35,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1955,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R Z2942 u122 122),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1404,(zp false [17,63] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,17,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3375,(zp false [27,39,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 54 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z991,(R (zp true [19,31,41] [] 0 0 (by decide)) u42 42),Z991,Z991⟩,⟨Z1587,(zp false [3,18,27] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2482,(zp false [17,27,54] [] 0 0 (by decide)),Z2482,Z2482⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1107,(zp true [26,31,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1772,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1772,Z1772⟩,⟨Z2731,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,37,38] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1254,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1254,Z1254⟩,⟨Z1996,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [14,19,41] [] 0 0 (by decide)) u42 42),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1444,(zp false [20,54] [40] 1 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3496,(zp false [29,39,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1007,(zp true [21,22,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1609,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),Z1609,Z1609⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z330,(zp true [7,14,35] [] 0 0 (by decide)),Z330,Z330⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [28,37,38] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1837,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z1837,Z1837⟩,⟨(R Z2811 u56 56),(zp false [20,27,51] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,14,31] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1315 26),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2050,(zp false [6,17,29] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z3241,(zp false [24,29,30] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1488,(zp false [24,63] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,33,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3572,(zp false [33,39,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),Z167,Z167⟩,⟨(R Z1040 u88 88),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1625,(zp false [3,29,54] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z349,(zp true [7,21,28] [] 0 0 (by decide)),Z349,Z349⟩,⟨Z1164,(zp true [31,37,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1885,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z1885,Z1885⟩,⟨(R u120 Z2868 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z589,(zp true [11,22,28] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1382,(zp false [17,20] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨Z2080,(zp false [6,27,33] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z3300,(zp false [27,29,33] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z921,(zp true [14,35,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1515,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z1515,Z1515⟩,⟨bk109.2.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 48 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z971,(zp true [19,22,37] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1575,(zp false [3,9,63] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,24,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z193,(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124),Z193,Z193⟩,⟨Z1095,(zp true [22,31,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1206,(zp true [37,38,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1967,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,37,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1410,(zp false [18,27] [46] 0 1 (by decide)),Z1410,Z1410⟩,⟨(R Z2202 u122 122),(zp false [9,17,39] [] 0 0 (by decide)),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3384,(zp false [27,53,54] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z995,(R (zp true [19,35,41] [] 0 0 (by decide)) u42 42),Z995,Z995⟩,⟨Z1591,(zp false [3,18,63] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2486 u80 80),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z272 u14 14),(zp true [7,11,26] [] 0 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1111,(R (R (R (zp true [26,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1111,Z1111⟩,⟨Z1779,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1779,Z1779⟩,⟨(R u120 Z2763 120),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z455,(zp true [7,38,47] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1296,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1296,Z1296⟩,⟨Z2022,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨(R u62 (R u58 Z3171 58) 62),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R u62 (R u58 Z3171 58) 62),(R u62 (R u58 Z3171 58) 62)⟩⟩,⟨⟨Z764,(zp true [14,21,47] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R Z1460 u90 90),(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3505,(zp false [29,51,63] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1018,Z1018⟩,⟨Z1613,(zp false [3,24,63] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z334,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z334,Z334⟩,⟨Z1151,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1151,Z1151⟩,⟨Z1856,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),Z1856,Z1856⟩,⟨(R u120 Z2817 120),(zp false [20,29,33] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,14,41] [] 0 0 (by decide)) u42 42),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1321 26),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2056,(zp false [6,18,63] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z3255,(zp false [24,29,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z797 16),(zp true [14,28,38] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1494,(zp false [27,53] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3583,(zp false [39,51,54] [] 0 0 (by decide)),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [19,59] [32] 0 1 (by decide)) u60 60) u124 124),Z176,Z176⟩,⟨Z1063,(zp true [22,26,37] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u16 Z1631 16),(zp false [3,30,51] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z353,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z353,Z353⟩,⟨Z1186,(R (zp true [31,38,41] [] 0 0 (by decide)) u42 42),Z1186,Z1186⟩,⟨Z1889,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z1889,Z1889⟩,⟨(R u120 Z2874 120),(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z605,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z605,Z605⟩,⟨Z1388,(zp false [17,24] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨(R u120 Z2085 120),(zp false [6,29,33] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3319,(zp false [27,29,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R Z931 u90 90),(zp true [14,37,47] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1519,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1519,Z1519⟩,⟨bk109.1.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 37 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
