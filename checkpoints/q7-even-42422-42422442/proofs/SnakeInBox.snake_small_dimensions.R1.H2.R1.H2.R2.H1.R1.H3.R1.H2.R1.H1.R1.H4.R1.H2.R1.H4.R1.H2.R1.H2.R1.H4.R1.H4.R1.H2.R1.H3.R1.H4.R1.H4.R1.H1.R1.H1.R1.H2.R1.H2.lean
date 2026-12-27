import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s13934 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1153055653616320532) (lf 90119) (lf 90119)) (lf 66524816023577) (lf 132507192107217) (lf 13422395464)) (node (node (lf 927837191354310790) (lf 1153012772662378534) (lf 927837191354310790) (lf 927837191354310790)) (lf 96718788228421268288241712) (lf 70927023611969) (lf 86869740879902)) (node (node (lf 57727649128487) (lf 9445804919216218685488) (lf 57727649128487) (lf 57727649128487)) (lf 132505178595529) (lf 3391821) (lf 1080969471739166784)) (node (lf 8781505959783715618958) (lf 15906676901) (lf 10201169944) (lf 1071931485487333384))) (node (node (node (lf 2483101701) (lf 792723698397610020) (lf 2483101701) (lf 2483101701)) (lf 12752216242) (lf 9445818464107210014928) (lf 131955220676686)) (node (node (lf 12282224791) (lf 9002803834970951778346) (lf 12282224791) (lf 12282224791)) (lf 109964384813188) (lf 3219847) (lf 6443073576)) (node (node (lf 1053944579064422562) (lf 9445795916415010439224) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 2023575) (lf 3228003) (lf 8456700000)) (node (lf 131954281685166) (lf 108807751488355205487820840) (lf 10603888670) (lf 9003074032256896827400))) (node (node (node (lf 11208302727) (lf 1153011673150750756) (lf 11208302727) (lf 11208302727)) (lf 34638576148527) (lf 8121147447) (lf 1032312)) (node (node (lf 12751986838) (lf 8560145027595900534826) (lf 12751986838) (lf 12751986838)) (lf 128107132035209) (lf 3326245) (lf 95665565466670)) (node (node (lf 26941189349391) (lf 1099008059235991612) (lf 26941189349391) (lf 26941189349391)) (lf 1040479) (lf 3252619) (lf 9445471630853560107016)) (node (lf 12349489316) (lf 8389533805) (lf 100067235512366) (lf 8707628892800135020558))) (node (node (node (lf 1171595) (lf 8560054953404329705510) (lf 1171595) (lf 1171595)) (lf 106115691307167) (lf 14020102025499227619388) (lf 1080947480969609240)) (node (node (lf 125355399856260) (lf 8707691961886615994416) (lf 125355399856260) (lf 125355399856260)) (lf 130855844044998) (lf 3424567) (lf 100063880609846)) (node (node (lf 105015240155303) (lf 9445804950002544263272) (lf 105015240155303) (lf 105015240155303)) (lf 1876069) (lf 3473791) (lf 792708305234821128)) (node (lf 101717107859607) (lf 1080995317913796782) (lf 12214845494) (lf 90163980304404)))) (node (node (node (node (lf 1106053) (lf 7674593222366639472676) (lf 1106053) (lf 1106053)) (lf 12953526455) (lf 141303419363537) (lf 13422755912)) (node (node (lf 10182981044251920580612) (lf 9445669805729839185958) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 141300197695665) (lf 70926889525345) (lf 95665967710248)) (node (node (lf 26940786647049) (lf 936849882932019256) (lf 26940786647049) (lf 26940786647049)) (lf 696403) (lf 3391829) (lf 105561572999232)) (node (lf 7583703087) (lf 9003074085041038983332) (lf 131951596797976) (lf 8707718961494147710984))) (node (node (node (lf 4630814725) (lf 9002803831672416895012) (lf 4630814725) (lf 4630814725)) (lf 68723839311931) (lf 9445818464106941382832) (lf 786516)) (node (node (lf 3825410057) (lf 8560118005998136262698) (lf 3825410057) (lf 3825410057)) (lf 1630279) (lf 3449251) (lf 8053850152)) (node (node (lf 3288686629) (lf 1098982770468175932) (lf 3288686629) (lf 3288686629)) (lf 8120901717) (lf 3309929) (lf 8456732792)) (node (lf 11289668611578869858322) (lf 132506789388489) (lf 10604216350) (lf 792711602964168718))) (node (node (node (lf 1122313) (lf 8560226089090658467876) (lf 1122313) (lf 1122313)) (lf 69823216705583) (lf 70926621122617) (lf 711652309645639704)) (node (node (lf 6510092319) (lf 9445615764733333897258) (lf 6510092319) (lf 6510092319)) (lf 8560262138234951729288) (lf 3260711) (lf 95665968316462)) (node (node (lf 25841409253391) (lf 8707908142365311565886) (lf 25841409253391) (lf 25841409253391)) (lf 876647) (lf 3449251) (lf 8560036922513145774088)) (node (lf 16376070308) (lf 131957302051044) (lf 11677630510) (lf 7231916388498450808846))) (node (node (node (lf 1171471) (lf 792724797909237798) (lf 1171471) (lf 1171471)) (lf 105015642808479) (lf 115457138711704186634616894) (lf 837756396002148382)) (node (node (lf 88859811120682653817520134) (lf 1062946276330930224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 130855776862350) (lf 3391803) (lf 900822186498523194)) (node (lf 131404458762415) (lf 7047258149) (lf 1335380) (lf 8707655911099364409352)) (node (lf 9076653869361651925158) (lf 62129856946257) (lf 131953878499386) (lf 1153014971685486612)))) (node (node (node (node (lf 1138823) (lf 6494019616045590200356) (lf 1138823) (lf 1138823)) (lf 1531963) (lf 132507057856721) (lf 688204)) (node (node (lf 3691192343) (lf 9445795906519405789222) (lf 3691192343) (lf 3691192343)) (lf 140750441873584) (lf 70926620958785) (lf 100063880069160)) (node (node (lf 57727112224777) (lf 1098979471933276216) (lf 57727112224777) (lf 57727112224777)) (lf 729159) (lf 3318163) (lf 131948912312404)) (node (lf 7583703081) (lf 7449927719) (lf 10603528222) (lf 8560226073697495678984))) (node (node (node (lf 1613957) (lf 8707691955289546227748) (lf 1613957) (lf 1613957)) (lf 35738356244535) (lf 2007157) (lf 1032276)) (node (node (lf 118757524684936) (lf 9445561721537805353002) (lf 118757524684936) (lf 118757524684936)) (lf 57729796874309) (lf 3293455) (lf 8456732712)) (node (node (lf 7315218469) (lf 1153029265336860732) (lf 7315218469) (lf 7315218469)) (lf 6510288921) (lf 3244399) (lf 936823494652624904)) (node (lf 12282388627) (lf 7449976939) (lf 13422362664) (lf 8707601871202370748430))) (node (node (node (lf 9740205152082650513412) (lf 9445777891021384646692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 69823216672799) (lf 113643749955258445145505848) (lf 864774695634141208)) (node (node (lf 352291) (lf 8781695107665167712298) (lf 352291) (lf 352291)) (lf 59928820162629) (lf 3244331) (lf 864791192469504054)) (node (node (lf 61027123585063) (lf 9445795923012080205892) (lf 61027123585063) (lf 61027123585063)) (lf 1892581) (lf 3375485) (lf 6789167505832317108232)) (node (lf 31339772698647) (lf 15906717924) (lf 11677974574) (lf 882783596854083598))) (node (node (node (lf 113810124955787) (lf 828753594928267302) (lf 113810124955787) (lf 113810124955787)) (lf 35738356260921) (lf 70927023841401) (lf 7084369466302363254814)) (node (node (lf 1035923583015338118) (lf 8707718983484380266544) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 62127843434573) (lf 3522881) (lf 105559559340096)) (node (lf 105015105904783) (lf 7852564517) (lf 1335422) (lf 7674674271766769500168)) (node (lf 35737953558569) (lf 62129856913457) (lf 12885524544) (lf 1062950674377408532)))) (node (node (node (node (lf 1204363) (lf 7674611236765148987428) (lf 1204363) (lf 1204363)) (lf 34638576115755) (lf 141303419314385) (lf 1015884)) (node (node (lf 12282175639) (lf 7010555475006696325162) (lf 12282175639) (lf 12282175639)) (lf 46734412161093) (lf 17248944320) (lf 105561169854504)) (node (node (lf 3959808043) (lf 8707908139066776682552) (lf 3959808043) (lf 3959808043)) (lf 1777863) (lf 3473761) (lf 131949449314400)) (node (lf 132504104607919) (lf 1908841) (lf 105563719991326) (lf 9445669789237164769288))) (node (node (node (lf 2617319431) (lf 936838887815741476) (lf 2617319431) (lf 2617319431)) (lf 35738356211743) (lf 13724936101522781798484) (lf 1032288)) (node (node (lf 3959676955) (lf 1044928579018129450) (lf 3959676955) (lf 3959676955)) (lf 57729796874249) (lf 3293461) (lf 837765194645454894)) (node (node (lf 7315365937) (lf 1062977062656868412) (lf 7315365937) (lf 7315365937)) (lf 1007691) (lf 3178869) (lf 738665109706276872)) (node (lf 12416606373) (lf 15906726059) (lf 16107044904) (lf 8707610878401625505806))) (node (node (node (lf 109960357789828) (lf 9445831934216913190948) (lf 109960357789828) (lf 109960357789828)) (lf 106115691405487) (lf 70926889558077) (lf 7084369463003828371480)) (node (node (lf 1400995) (lf 9445795908718429044778) (lf 1400995) (lf 1400995)) (lf 61028331806735) (lf 3162419) (lf 1080963973644025910)) (node (node (lf 97318524510375) (lf 9445804936808404729936) (lf 97318524510375) (lf 97318524510375)) (lf 1925351) (lf 3359103) (lf 8560054936911655288840)) (node (lf 93696104730989123407757334) (lf 69826438094895) (lf 12214599734) (lf 9445669792535699652622))) (node (node (node (lf 783713206178758790) (lf 1044926379994873894) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362592305) (lf 70927023808609) (lf 837756400565698590)) (node (node (lf 31338833174565) (lf 9445777897618454413360) (lf 31338833174565) (lf 31338833174565)) (lf 62127843418185) (lf 3227973) (lf 1080969471202164800)) (node (lf 131404458746023) (lf 15638241477) (lf 100065759117336) (lf 882780298319200264)) (node (lf 66524279136297) (lf 62129722695729) (lf 131954281152576) (lf 140746078781460))))) (node (node (node (node (node (lf 155655) (lf 6272640672762163413028) (lf 155655) (lf 155655)) (lf 66524279021593) (lf 132507192107185) (lf 13422461000)) (node (node (lf 3422724115) (lf 8707718977986822127654) (lf 3422724115) (lf 3422724115)) (lf 106115691389105) (lf 70926889590897) (lf 86869875097630)) (node (node (lf 31338833174537) (lf 1153019369732145202) (lf 31338833174537) (lf 31338833174537)) (lf 14027440328) (lf 3440975) (lf 1080969472141819968)) (node (lf 8781505959233624260750) (lf 16443547845) (lf 113259898847256) (lf 1098953083654209544))) (node (node (node (lf 4630585349) (lf 7010555471708161441828) (lf 4630585349) (lf 4630585349)) (lf 12752216234) (lf 9445818464107210014896) (lf 13825409102)) (node (node (lf 1253401) (lf 9445525692740786323498) (lf 1253401) (lf 1253401)) (lf 1026930679425286276) (lf 3285391) (lf 113258019799080)) (node (node (lf 1053937981793255562) (lf 882809985133166652) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 135254427353238) (lf 3178857) (lf 8456732768)) (node (lf 131954281685166) (lf 108807456308923179341512744) (lf 10603986974) (lf 9445795890026731372552))) (node (node (node (lf 11208351879) (lf 8707718976887310499876) (lf 11208351879) (lf 11208351879)) (lf 34638576148511) (lf 8523800631) (lf 1032316)) (node (node (lf 12751986830) (lf 8707718980185845383210) (lf 12751986830) (lf 12751986830)) (lf 8560262142083443769540) (lf 3162407) (lf 95665833902126)) (node (node (lf 26941189316623) (lf 1153051255569743932) (lf 26941189316623) (lf 26941189316623)) (lf 778271) (lf 3375481) (lf 6494001586253917896712)) (node (lf 134152768077988) (lf 7584194637) (lf 102266258800686) (lf 9002776797980024717326))) (node (node (node (lf 1400971) (lf 8707628905994274553894) (lf 1400971) (lf 1400971)) (lf 105015911309487) (lf 14020102025499227553852) (lf 83570937561112)) (node (node (lf 30239724216359) (lf 855780690384879664) (lf 30239724216359) (lf 30239724216359)) (lf 114363102445710) (lf 3522871) (lf 100064014827574)) (node (node (lf 97318524477583) (lf 9445804952201567518828) (lf 97318524477583) (lf 97318524477583)) (lf 7315726437) (lf 3506559) (lf 7010555456314998652936)) (node (lf 135802102669479) (lf 1974385) (lf 105565599039546) (lf 1153011673150554132)))) (node (node (node (node (lf 1138821) (lf 8560036937906308562980) (lf 1138821) (lf 1138821)) (lf 12416639129) (lf 141303419363505) (lf 13422788680)) (node (node (lf 1243039678052057092) (lf 8707908129171172032550) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 106115624272048) (lf 70926889394241) (lf 837769590141796392)) (node (node (lf 57727649128485) (lf 1044936275599523896) (lf 57727649128485) (lf 57727649128485)) (lf 64327135043605) (lf 3359063) (lf 1080973869248675912)) (node (lf 35737416622121) (lf 1892455) (lf 10201530392) (lf 7674728314962298044424))) (node (node (node (lf 1122437) (lf 9445525689442251440164) (lf 1122437) (lf 1122437)) (lf 8389107771) (lf 8255348851) (lf 16107044948)) (node (node (lf 101715094462601) (lf 8707691958588081111082) (lf 101715094462601) (lf 101715094462601)) (lf 13893181639) (lf 3178761) (lf 8322285608)) (node (node (lf 4094042155) (lf 1153025966801928252) (lf 4094042155) (lf 4094042155)) (lf 5973385241) (lf 3342697) (lf 936823494854443016)) (node (lf 11289920815357227327522) (lf 131957033582820) (lf 10604232734) (lf 78069352267790))) (node (node (node (lf 40134926082057) (lf 8707800041680603316260) (lf 40134926082057) (lf 40134926082057)) (lf 69823216705567) (lf 66528306077753) (lf 711652310450946072)) (node (node (lf 6510092313) (lf 8707800044979138199594) (lf 6510092313) (lf 6510092313)) (lf 8560262142083443753096) (lf 3309863) (lf 95665968349230)) (node (node (lf 61026049810471) (lf 9003074061943710777406) (lf 61026049810471) (lf 61026049810471)) (lf 942183) (lf 3506553) (lf 8707610875103090622472)) (node (lf 1499191) (lf 131957302051044) (lf 11677728814) (lf 8707655914397899292686))) (node (node (node (lf 43433863667727) (lf 8560081975002093977638) (lf 43433863667727) (lf 43433863667727)) (lf 864796144299327662) (lf 115457138711704186097745982) (lf 86867861372958)) (node (node (lf 88859811120685952352403462) (lf 1098975073886765104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1712209) (lf 3244351) (lf 102263037886522)) (node (lf 131403519221903) (lf 7315693637) (lf 1597524) (lf 9445525674049088651272)) (node (lf 9076653869361651925142) (lf 62129856946225) (lf 12483264570) (lf 96761050169364)))) (node (node (node (node (lf 1204359) (lf 6789167521225479897124) (lf 1204359) (lf 1204359)) (lf 34638710399027) (lf 132507057856689) (lf 786508)) (node (node (lf 3691241495) (lf 6567833617236861780010) (lf 3691241495) (lf 3691241495)) (lf 565315) (lf 70926084087873) (lf 100064014286888)) (node (node (lf 57728186064937) (lf 1153022668267028536) (lf 57728186064937) (lf 57728186064937)) (lf 974937) (lf 3375457) (lf 8053850196)) (node (lf 7583834161) (lf 15638257831) (lf 95668115193886) (lf 8707800026287440527368))) (node (node (node (lf 13221798021) (lf 8781478931584518651940) (lf 13221798021) (lf 13221798021)) (lf 35738356244527) (lf 68727597867123) (lf 16107044960)) (node (node (lf 118759605084310) (lf 855777391849996330) (lf 118759605084310) (lf 118759605084310)) (lf 44535120437257) (lf 3178773) (lf 6863008546213539004462)) (node (node (lf 7315365931) (lf 1044949469739221052) (lf 7315365931) (lf 7315365931)) (lf 8120901705) (lf 3285391) (lf 6125057697579801018376)) (node (lf 12550824083) (lf 7315742763) (lf 13825065000) (lf 9445471634152094990350))) (node (node (node (lf 110511187370117) (lf 9003074047650059616292) (lf 110511187370117) (lf 110511187370117)) (lf 69823216607263) (lf 8523849851) (lf 83570937102360)) (node (node (lf 417827) (lf 9003056036550084984874) (lf 417827) (lf 417827)) (lf 1495239061920104516) (lf 3260715) (lf 100063880249398)) (node (node (lf 61026049777679) (lf 9445804930211334963268) (lf 61026049777679) (lf 61026049777679)) (lf 1925349) (lf 3391869) (lf 765686707470549000)) (node (lf 65424767508519) (lf 16108069092) (lf 102266795671606) (lf 1062927584633257998))) (node (node (node (lf 96217938911367) (lf 8707691956389057855526) (lf 96217938911367) (lf 96217938911367)) (lf 4362592317) (lf 70927023841377) (lf 819741999237611550)) (node (node (lf 1035927981061849222) (lf 9002866888664269963312) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53331750412361) (lf 3547567) (lf 105561169952832)) (node (lf 131404458746027) (lf 6778560549) (lf 86871619387416) (lf 8707691939896383438856)) (node (lf 35737953558553) (lf 70926084202545) (lf 113262583201856) (lf 104457765879828)))) (node (node (node (node (lf 1597579) (lf 8707628904894762926116) (lf 1597579) (lf 1597579)) (lf 94905178124558541550600218) (lf 141303419314353) (lf 1032268)) (node (node (lf 10671546515) (lf 8560081977201117233194) (lf 10671546515) (lf 10671546515)) (lf 97926681079912863791333380) (lf 17248944320) (lf 105561572507688)) (node (node (lf 90068884532267569981440010) (lf 9445777902016500924472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 2023641) (lf 3490145) (lf 131949717749856)) (node (lf 12886352046) (lf 66528037642281) (lf 109961766567966) (lf 8707908112678497615880))) (node (node (node (lf 2617368583) (lf 1044925280483246116) (lf 2617368583) (lf 2617368583)) (lf 69823350956087) (lf 13724936103172250566740) (lf 16107143280)) (node (node (lf 1302559) (lf 1062942977796046890) (lf 1302559) (lf 1302559)) (lf 114912455614601) (lf 3178789) (lf 837765196256067630)) (node (node (lf 7315365925) (lf 1099005860212703292) (lf 7315365925) (lf 7315365925)) (lf 12765696389844098957338) (lf 3195253) (lf 7674584199774221926408)) (node (lf 16443187379) (lf 16040943787) (lf 983080) (lf 6494019603950962294798))) (node (node (node (lf 109961364447366) (lf 6494019617145101828134) (lf 109961364447366) (lf 109961364447366)) (lf 106115691405471) (lf 70926889492541) (lf 819738703118647320)) (node (node (lf 1466531) (lf 9003083058147849257002) (lf 1466531) (lf 1466531)) (lf 100949364644900102929465414) (lf 3195187) (lf 100063611977782)) (node (node (lf 105015240155307) (lf 8781713156148537688168) (lf 105015240155307) (lf 105015240155307)) (lf 1990887) (lf 3383707) (lf 8707628889501600137224)) (node (lf 105015777091763) (lf 110620845065368920025317422) (lf 131953610063926) (lf 9445795893325266255886))) (node (node (node (lf 927828394254614662) (lf 1062940778772791334) (lf 927828394254614662) (lf 927828394254614662)) (lf 4362575929) (lf 70927023808577) (lf 864777998329970718)) (node (node (lf 22542605918217) (lf 8781713125362212110384) (lf 22542605918217) (lf 22542605918217)) (lf 62128917192781) (lf 3260741) (lf 105561170116672)) (node (lf 131404458745999) (lf 15638241445) (lf 102264782405656) (lf 936823494652952584)) (node (lf 66524279136281) (lf 70926084186161) (lf 12885884992) (lf 1153029265336860692))))) (node (node (node (node (node (lf 548883) (lf 6494001601647080685604) (lf 548883) (lf 548883)) (lf 11511308769138242404392) (lf 141303419363561) (lf 13422559304)) (node (node (lf 12013723795) (lf 9445588740936546369574) (lf 12013723795) (lf 12013723795)) (lf 141300197744825) (lf 70926889590881) (lf 819750793317302312)) (node (node (lf 57728185999399) (lf 855785088431390776) (lf 57728185999399) (lf 57728185999399)) (lf 16107839694) (lf 3457359) (lf 105561438748736)) (node (lf 3288719401) (lf 16443547813) (lf 10201235480) (lf 1152996279987961864))) (node (node (node (lf 2483200005) (lf 8560081973902582349860) (lf 2483200005) (lf 2483200005)) (lf 12550815914) (lf 8892402629997261095088) (lf 13825441870)) (node (node (lf 1677893641) (lf 828755793951522858) (lf 1677893641) (lf 1677893641)) (lf 1026930679425286276) (lf 3318163) (lf 6443139112)) (node (node (lf 1053944578863022218) (lf 1044939574134423612) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1777753) (lf 3211625) (lf 131949717815408)) (node (lf 16107700401) (lf 108807751456828358694338600) (lf 131951999451166) (lf 9445831918823750402056))) (node (node (node (lf 11208417415) (lf 9445588739837034741796) (lf 11208417415) (lf 11208417415)) (lf 69823216705591) (lf 16577781943) (lf 711652306692849688)) (node (node (lf 4362330137) (lf 9002866885365735079978) (lf 4362330137) (lf 4362330137)) (lf 7969930299079227113608) (lf 3211559) (lf 95665968119854)) (node (node (lf 61026184060967) (lf 1153052355081388092) (lf 61026184060967) (lf 61026184060967)) (lf 8657838161) (lf 3408249) (lf 747672308961034248)) (node (lf 16376070322) (lf 8389501005) (lf 105564793733166) (lf 9445498655749859262478))) (node (node (node (lf 11476787339) (lf 9002776811174164250662) (lf 11476787339) (lf 11476787339)) (lf 105015911309471) (lf 70927023726655) (lf 783713199668396062)) (node (node (lf 88859811120685952419553314) (lf 882802288551755824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 130855844044942) (lf 3211577) (lf 100064014860342)) (node (node (lf 131403519221927) (lf 9445831973799331790956) (lf 131403519221927) (lf 131403519221927)) (lf 7852597349) (lf 3539327) (lf 7674638242969750470664)) (node (lf 105015642841255) (lf 62129856946281) (lf 12482936890) (lf 792726996127137812)))) (node (node (node (node (lf 1204357) (lf 8707610890496253411364) (lf 1204357) (lf 1204357)) (lf 12953526425) (lf 132507191877809) (lf 13422805064)) (node (node (lf 1243039678253408260) (lf 8781713119864653971494) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 140750441922744) (lf 70926621089889) (lf 864791188308672552)) (node (node (lf 31338833158153) (lf 1062950674377441336) (lf 31338833158153) (lf 31338833158153)) (lf 12544308436063486623812) (lf 3424599) (lf 109959485259848)) (node (lf 62126769446959) (lf 7449944167) (lf 10201563160) (lf 8707745983091911983112))) (node (node (node (lf 11074084997) (lf 828752495416639524) (lf 11074084997) (lf 11074084997)) (lf 8389140541) (lf 7852679219) (lf 983124)) (node (node (lf 119309428007049) (lf 8781478934883053535274) (lf 119309428007049) (lf 119309428007049)) (lf 1646665) (lf 3293449) (lf 8456503336)) (node (node (lf 7315267627) (lf 1044942872669356092) (lf 7315267627) (lf 7315267627)) (lf 6510288969) (lf 3309933) (lf 936823495659749384)) (node (lf 11289920815357025861650) (lf 128108541542600) (lf 11677319208) (lf 6272631653468280750094))) (node (node (node (lf 9740061028098481635332) (lf 9445669804630327558180) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 34638307647519) (lf 70926621024313) (lf 711652312329994264)) (node (node (lf 303139) (lf 9445669807928862441514) (lf 303139) (lf 303139)) (lf 5302231115) (lf 3326247) (lf 7084387493895012302902)) (node (node (lf 61027123585067) (lf 9445795919713545322558) (lf 61027123585067) (lf 61027123585067)) (lf 942187) (lf 3187075) (lf 9445480638052814864392)) (node (lf 31339772796967) (lf 131957302051044) (lf 11677925422) (lf 9002803819577788989454))) (node (node (node (lf 9961448981879698046982) (lf 8707655927592038826022) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 864796144299327646) (lf 115457138711701987074490430) (lf 86869874638878)) (node (node (lf 819750800901554310) (lf 1153018270220517424) (lf 819750800901554310) (lf 819750800901554310)) (lf 44535523156041) (lf 3350935) (lf 7600959383852160712768)) (node (lf 105015105904807) (lf 7315693605) (lf 1335416) (lf 7674647250169005228040)) (node (lf 9076653869361651826838) (lf 70926084202601) (lf 12483280954) (lf 855780690384781332)))) (node (node (node (node (lf 1335431) (lf 765702100633337892) (lf 1335431) (lf 1335431)) (lf 34638710399019) (lf 141303419347121) (lf 16107044940)) (node (node (lf 10268893331) (lf 6789194546121779052586) (lf 10268893331) (lf 10268893331)) (lf 1614019) (lf 2105584) (lf 102261024309288)) (node (node (lf 57727649128457) (lf 8707718987882426777656) (lf 57727649128457) (lf 57727649128457)) (lf 974919) (lf 3408225) (lf 8456503380)) (node (lf 62126769446953) (lf 16577781927) (lf 100066161770526) (lf 8781587002582412951560))) (node (node (node (lf 1105927) (lf 9445561718239270469668) (lf 1105927) (lf 1105927)) (lf 35738356244511) (lf 68727597867093) (lf 983136)) (node (node (lf 972878684850667656) (lf 882798990016872490) (lf 972878684850667656) (lf 972878684850667656)) (lf 57730333745221) (lf 3195157) (lf 819750796135940142)) (node (node (lf 4094042149) (lf 1062963868517138492) (lf 4094042149) (lf 4094042149)) (lf 8120901657) (lf 3342703) (lf 6272631650169745866760)) (node (lf 16308986035) (lf 7449960491) (lf 688168) (lf 6272640660667535507470))) (node (node (node (lf 83572078723204) (lf 9445795905419894161444) (lf 83572078723204) (lf 83572078723204)) (lf 96111964126363120197550110) (lf 8389615675) (lf 6862972505321892069400)) (node (node (lf 1351843) (lf 9445777894319919530026) (lf 1351843) (lf 1351843)) (lf 1495254455284244554) (lf 3457327) (lf 100062001266742)) (node (node (lf 91277957943850287122169870) (lf 9445777915210640457808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1990885) (lf 3416479) (lf 7231889363602151653384)) (node (lf 34638307680295) (lf 1957999) (lf 105565330604086) (lf 1098956382189092878))) (node (node (node (lf 113810124955783) (lf 9445561719338782097446) (lf 113810124955783) (lf 113810124955783)) (lf 70922862583869) (lf 70927023841345) (lf 819742002056183838)) (node (node (lf 8486322024707295297670) (lf 8707908134668730171440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192783) (lf 3178821) (lf 105561572606016)) (node (lf 131403384971407) (lf 15906709733) (lf 10200875032) (lf 9445561702846107680776)) (node (lf 66524816023607) (lf 62129856716849) (lf 12885590080) (lf 127550328635412)))) (node (node (node (node (lf 7158066364012550996100) (lf 9002776810074652622884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015911276715) (lf 132506789224625) (lf 13825114190)) (node (node (lf 12282159251) (lf 8707655929791062081578) (lf 12282159251) (lf 12282159251)) (lf 97926681115941660810297348) (lf 3162371) (lf 109956263641128)) (node (node (lf 129205167055019) (lf 8781713129760258621496) (lf 129205167055019) (lf 129205167055019)) (lf 1777815) (lf 3514795) (lf 131949851967584)) (node (lf 131954281685166) (lf 66527500509225) (lf 10603823134) (lf 9445777875628221857800))) (node (node (node (lf 9597689991) (lf 1062939679261163556) (lf 9597689991) (lf 9597689991)) (lf 69823350956079) (lf 16443654372) (lf 16107159664)) (node (node (lf 4228112399) (lf 1098971775351881770) (lf 4228112399) (lf 4228112399)) (lf 128107132035269) (lf 3195173) (lf 900815591039369262)) (node (node (lf 1433647) (lf 1153049056546455612) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3277173) (lf 8560027915313891016712)) (node (lf 16443138213) (lf 1941613) (lf 1015848) (lf 765690006005432334))) (node (node (node (lf 109961364447364) (lf 6789167522324991524902) (lf 109961364447364) (lf 109961364447364)) (lf 106115691372719) (lf 68727329366077) (lf 83569326850072)) (node (node (lf 1351717) (lf 9445831937515448074282) (lf 1351717) (lf 1351717)) (lf 100948774286038799349235726) (lf 3227955) (lf 100063880413238)) (node (node (lf 97318524510351) (lf 9003074085033454960744) (lf 97318524510351) (lf 97318524510351)) (lf 1990891) (lf 3408255) (lf 9002776794681489833992)) (node (lf 101717107957927) (lf 110621361574202983892762670) (lf 12214796342) (lf 765702099425329172))) (node (node (node (lf 927837190347636870) (lf 1071947978161750054) (lf 927837190347636870) (lf 927837190347636870)) (lf 4362575921) (lf 70927023743073) (lf 7600959365160463040542)) (node (node (lf 57727112241189) (lf 9003074054247129382960) (lf 57727112241189) (lf 57727112241189)) (lf 62128917192777) (lf 3293509) (lf 105561438552128)) (node (lf 8781442908838841073806) (lf 16443613413) (lf 105563317338136) (lf 1044909887320457224)) (node (lf 35737953443865) (lf 70926084153393) (lf 12885917760) (lf 1153051255569743892))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 747687702123823140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11511308769138242404376) (lf 132507192074417) (lf 131954818023496)) (node (node (lf 11946606739) (lf 8560226090190170095654) (lf 11946606739) (lf 11946606739)) (lf 141300197744817) (lf 70926889590849) (lf 837765192095219752)) (node (node (lf 57727112241161) (lf 882806686598266936) (lf 57727112241161) (lf 57727112241161)) (lf 16107839688) (lf 3342673) (lf 105561572966464)) (node (lf 4362477615) (lf 15369543845) (lf 10201333784) (lf 7674701293364533772296))) (node (node (node (lf 4630683653) (lf 8707655926492527198244) (lf 4630683653) (lf 4630683653)) (lf 4362575931) (lf 9445818464107209818288) (lf 13825458254)) (node (node (lf 3825410069) (lf 7010591503803715354666) (lf 3825410069) (lf 3825410069)) (lf 125357547602052) (lf 3326211) (lf 131948912312360)) (node (node (lf 8633913991695749628042) (lf 1062953972912341052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6510288981) (lf 3228009) (lf 131949852033136)) (node (lf 1466419) (lf 132506789404873) (lf 10604183582) (lf 765690004797292558))) (node (node (node (lf 13356032135) (lf 9445615761434799013924) (lf 13356032135) (lf 13356032135)) (lf 34638576082975) (lf 70926621122665) (lf 7379409281792660979736)) (node (node (lf 6509813785) (lf 9445588743135569625130) (lf 6509813785) (lf 6509813785)) (lf 8560226109437932765320) (lf 3227943) (lf 95665834098734)) (node (node (lf 34637770743847) (lf 1153055653616320572) (lf 34637770743847) (lf 34637770743847)) (lf 12987084341976450662480) (lf 3424633) (lf 7674593206973476683784)) (node (lf 16376021156) (lf 110016824881924623630630988) (lf 109962840309806) (lf 792711603769704462))) (node (node (node (lf 1130628) (lf 9445498668943998795814) (lf 1130628) (lf 1130628)) (lf 105015911243935) (lf 115457138711704186634747998) (lf 819741997224230942)) (node (node (lf 88859811084653856798556166) (lf 1044931877553012784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1071971074416623758) (lf 3309881) (lf 864793391492759610)) (node (node (lf 105015240155279) (lf 9445831974898843418734) (lf 105015240155279) (lf 105015240155279)) (lf 7047258181) (lf 12886237248) (lf 8560081958509419560968)) (node (lf 7010591510958326464662) (lf 70926084202605) (lf 12483035194) (lf 93462515236884)))) (node (node (node (node (lf 1597573) (lf 9445480653445977653284) (lf 1597573) (lf 1597573)) (lf 105565532897432) (lf 141303419347177) (lf 13825065036)) (node (node (lf 2080579607) (lf 9003074048749571244070) (lf 2080579607) (lf 2080579607)) (lf 140750441922736) (lf 70926621089857) (lf 100063611633704)) (node (node (lf 57728185999397) (lf 1071957873766400056) (lf 57728185999397) (lf 57728185999397)) (lf 12544308436063486623764) (lf 3391835) (lf 8053850188)) (node (lf 4362477609) (lf 7047274535) (lf 10201579544) (lf 8781532959386884407304))) (node (node (node (lf 1351813) (lf 7010591500505180471332) (lf 1351813) (lf 1351813)) (lf 1564735) (lf 16443662515) (lf 1015892)) (node (node (lf 101165338640520) (lf 9002839863767970807850) (lf 101165338640520) (lf 101165338640520)) (lf 57729259987013) (lf 3326217) (lf 8322482216)) (node (node (lf 4093992997) (lf 1062957271447273532) (lf 4093992997) (lf 4093992997)) (lf 8120967257) (lf 3162479) (lf 7674485120582419595272)) (node (lf 12550856883) (lf 1925227) (lf 12885426216) (lf 738668408241160206))) (node (node (node (lf 9740205143286557491204) (lf 8707908128071660404772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 69823216672815) (lf 113643749955258445950812216) (lf 819738698689347608)) (node (node (lf 319523) (lf 8707908131370195288106) (lf 319523) (lf 319523)) (lf 59928551710789) (lf 3195179) (lf 837769592691966006)) (node (node (lf 61026049810447) (lf 9445669822222513602628) (lf 61026049810447) (lf 61026049810447)) (lf 106994141370981130044981282) (lf 3219847) (lf 6494019600652427411464)) (node (lf 34638441930791) (lf 16108069098) (lf 11677958190) (lf 9445561706144642564110))) (node (node (node (lf 96217938911371) (lf 9445525690541763067942) (lf 96217938911371) (lf 96217938911371)) (lf 1581121) (lf 2105473) (lf 6863008537417445982238)) (node (node (lf 1035927981531652258) (lf 7231979457584931782704) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 53331750412365) (lf 3375425) (lf 900825485033406528)) (node (lf 96218744414351) (lf 7852564549) (lf 1335420) (lf 828737102253850632)) (node (lf 1515577) (lf 62129856913489) (lf 109964048269376) (lf 101159096746004)))) (node (node (node (node (lf 1597575) (lf 7010528450110397169700) (lf 1597575) (lf 1597575)) (lf 33539064487979) (lf 132507057660081) (lf 983116)) (node (node (lf 10671562903) (lf 792726996932493354) (lf 10671562903) (lf 10671562903)) (lf 1613893) (lf 2105536) (lf 102263037575208)) (node (node (lf 57728185999369) (lf 9445615772429915291704) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038938879508502) (lf 3440993) (lf 8322482260)) (node (lf 11216124835161333678120) (lf 15503777959) (lf 102265185058846) (lf 9002947931467330224136))) (node (node (node (lf 1006706695) (lf 855774093315112996) (lf 1006706695) (lf 1006706695)) (lf 69823350956091) (lf 13724918087124272316500) (lf 1015904)) (node (node (lf 118759605084296) (lf 936842186350624810) (lf 118759605084296) (lf 118759605084296)) (lf 57729259970569) (lf 3277077) (lf 819750797746552878)) (node (node (lf 7315267621) (lf 1153035862406725692) (lf 7315267621) (lf 7315267621)) (lf 14564270233) (lf 3482023) (lf 6493992579054663139336)) (node (lf 8929061901273685835922) (lf 16040960235) (lf 786472) (lf 747675607495917582))) (node (node (node (lf 900803497552822404) (lf 9445804912619148918820) (lf 900803497552822404) (lf 900803497552822404)) (lf 106115691405495) (lf 8523833403) (lf 783709904489005080)) (node (node (lf 1368227) (lf 9003074050948594499626) (lf 1368227) (lf 1368227)) (lf 1695823) (lf 3178801) (lf 100064014532662)) (node (node (lf 91277957943850287122137102) (lf 9445795929609149972560) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1876131) (lf 3506557) (lf 7674611221371986198536)) (node (lf 93696104730989123407855638) (lf 69826572574767) (lf 12214501430) (lf 1152999578522845198))) (node (node (node (lf 113811198828687) (lf 855775192826740774) (lf 113811198828687) (lf 113811198828687)) (lf 4362592313) (lf 70927023808625) (lf 7084387480700872769566)) (node (node (lf 26940786663461) (lf 8781695110963702595632) (lf 26940786663461) (lf 26940786663461)) (lf 53331750395977) (lf 3195205) (lf 927847082797678656)) (node (lf 105015105872015) (lf 16443580645) (lf 95667712540696) (lf 855758700152324104)) (node (lf 31339772715033) (lf 70926084186217) (lf 12885688384) (lf 129749620326420)))) (node (node (node (node (lf 1089541) (lf 9445498667844487168036) (lf 1089541) (lf 1089541)) (lf 104466155454634) (lf 141303419117745) (lf 13825212494)) (node (node (lf 10671546503) (lf 8781442906086034505770) (lf 10671546503) (lf 10671546503)) (lf 97926681115943859833552900) (lf 3187075) (lf 109959484866600)) (node (node (lf 837765199679471754) (lf 9003074058645175894072) (lf 837765199679471754) (lf 837765199679471754)) (lf 1630359) (lf 3162467) (lf 8322482272)) (node (lf 16107577518) (lf 108807751488355205487820872) (lf 113260301500446) (lf 8781713103371979554824))) (node (node (node (lf 10134560903) (lf 1098968476816998436) (lf 10134560903) (lf 10134560903)) (lf 69823350956063) (lf 8523817079) (lf 1015928)) (node (node (lf 10671538318) (lf 1153014971685634090) (lf 10671538318) (lf 10671538318)) (lf 119311039013001) (lf 3309861) (lf 95663954755630)) (node (node (lf 26941189349415) (lf 1071986461069115452) (lf 26941189349415) (lf 26941189349415)) (lf 778319) (lf 3309941) (lf 8707601867903835865096)) (node (lf 16443187365) (lf 68727060930637) (lf 1032232) (lf 7231889366900686536718))) (node (node (node (lf 2885804043) (lf 765703200144965670) (lf 2885804043) (lf 2885804043)) (lf 106115691372703) (lf 14020102025499227619436) (lf 83570937462808)) (node (node (lf 10773348921001831055364) (lf 828759092486406192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 131405666967695) (lf 3277107) (lf 100064014630966)) (node (node (lf 131403519221931) (lf 9445795942803289505896) (lf 131403519221931) (lf 131403519221931)) (lf 8929278100447367282850) (lf 3441023) (lf 9445498652451324379144)) (node (lf 105015777091751) (lf 132507191861423) (lf 12214829110) (lf 792723697592205332))) (node (node (node (lf 927837191354310794) (lf 1098969576328626214) (lf 927837191354310794) (lf 927837191354310794)) (lf 4362543153) (lf 70927023743041) (lf 86867861733406)) (node (node (lf 26940786663433) (lf 9445795912016963928112) (lf 26940786663433) (lf 26940786663433)) (lf 12396716465226540220488) (lf 3342661) (lf 105561572769856)) (node (lf 8781505959783715651726) (lf 15906676933) (lf 109961363914776) (lf 1062924286098374664)) (node (lf 66524816023593) (lf 141303419363565) (lf 12885934144) (lf 1153052355081388052))))))
set_option maxRecDepth 524288 in
private def p13934 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x150426e8521035a0014157834e800303ac3ab82a70eda03a43cb842d00061cec2328787027a03340ea81ab09be14cc26484d304aa1cbc0b58795076a0e44000425580be00ec21d811a81d70a9c3b680e90f2e10b4001873b08ca1e1c09e80cd02ba05640af872f0e8e1e540ea803b072206ac27c80ea81d3000c39d825501d20d841b683690f261e4420983dd07720f3212ac2550f2a057c1ee4255854e1db42328787042604f4001873b019a081c3a38349054e1db4232878703aa0ed43ab815d0e5e00ec07584c50a9e136c1a681aa840f05640b282070ead03a62328787054e1db4001873b01d209540ea874702b205943ab8795055f0e343c8849f02621e4a12ac38b04aa1e540b28747071e1e441bb8407075509561a584650f0e04f4153876d00061cec06683910e8e05640b187570e5e086402f811b09a2150426e81aa81d303a412a87928427084c3bd4255800610dc39d40e9855e09543c880e90ef5037e06680de81d311943c382a70eda000c39d80cd025e1d5c0ae81590e5e1d1c01d81d501fa03a421580de84ab11943c3813d054e1db4001873b019a104c3bd8213025e1d5c0ae81590e5e1d1c01d81d501d6131c2a084eb04aa0692000c0eb0002046a232c77b094a11943ab44a580061cec0ad8297852e1d92251c06312e90ad606d82b489430024033425584de095224fc41306ea0e4c1d5449d82c60e4c06941a388160a1c0d143a580ca0e92232c003025e1cea21dc34901d5095605e8254854f000c39d82a70f2610de09d877a87c3144427e43a582ba048a153c0db07ba0ee4153806302450a9e1d2877b0772087415380030e76033409e815902be05743a387950e5e0e4401d83e1079a0d841bf83750f161e4401480fd01be039c215c03509750f863ca878700061cec209841503321e443cc80fd04ea119434d43dd80061cec3ab812f0ef50f2e07e8746875f119438443a581b6000c39d877b025e04ec3ab87930743018c1dc8124853b0a4c185829c81eb036c1ac835d01ea004c0db42dd83ba036c07942b58022006407a835b036d0abe001873b004a1cc2153c76500061cec14bc1350ef5011e02380f284e315042934207876a1e52102c35d07c1065e0b7804302460d6407a401f803e065a0d4c29306de0c2c14f400381aa193c001876507021e4c09c877a833b129429f4161852a0a9a069c04301e100d62a684c2803f130c2a684d68007000c102878702c203543278731070a1e5c00183d306f60b1c0ce801f0ee21e44225836106a203843ab80d30f16009c14980d501de03c401a80430e5e017c0d482970f0e07943b68083085a001c21b8271093906a60e58731070a1e5c00183d306f60b1c0ce801f0ee21e44225836101a608143c381e50351038606a8159054a03841a883530965034e06a80d101a61d5c3b68159054a03841a8835301de06bc10342a58012002c078835902450a5e10a877a840f0564090420587a61e2c0e88797003e1dc406a802f01c20dec1c087910f26112c10282070ef506a63b6842d035210dc26c82718a9a14e2103c73106160dbc3b8827108ba10ec29d84a109ca25a4103420587021e4c1a8800301aa072c07781590eae04cc3bd41a9810606a20e9c0d501c1000e001879703a30e14072c0d50c9d000e3a380d5000603944bb879081cb007c3b881cf0f0e1dec067838f020a039422e84590f261e641c08287082a0f2c1d783b707721e543ab814b03a21cbc02f8081098a1284267822b023507460b381a081cb007c3b88105071e112c1b2873101ca0e94156819d087614e424f84c3003e1dc422583650e6204141c780e5074a0ab40ce843b0a7a128c27d83a103a607440e780330f161cc4156819d003e1dc408283650e5a1cac1498297004e0ad4157829f062e143425485030abe08141e18792840b14bc28f83e3071e0d94067872d07020f341d783b707720d3c3ca87570e7a10ac1f6808108d20f7416682dc833b0c2c3c58033852a00cc1c382a481cb007c3b8844b06ca1cc429284a10a7610ec18583d30f15000e3a38731003e1dc41e9878b05260dbc013830b12f21e44225838f020a25ec21d80030986127c27a8523053e0e841f183bf079e1e4a001c771020a0e3c067873101ca03a409e8003033a0f8c1d08525094212d44b48088833b1cc43b8819d04de08144b484e70112129625284b892f704141c780cf0a7214ec24f84a10986139429280e5040a0e8409e826f07c606724bcc0d512ef0dec327c02f01c113e6262854f09b512ce07880110245085e18e81ec8117150427c401f81aa0f4c3c5864f0016007c39881b9037e1db43cb877b01a6020c216830b011612cc24f84d9035a084410b82130eae1e1c4bac15b023d193e1e9878b01aa03840dc81bf06a60d841c087310eda1e5c3bd879301060c2c069842d08ba10e429c849f09b206b4108821704261d5c3c3815b02410f4e06a8033070e03821e7c3cf06a60f4a040c0d100760524073407f80fe0044040420183fe07d4100864e8cb307e410186588f1f00e41c780e68e7b1cf40a5879505621e3a39ec75705621d52165c10101ee1cf2074c38f01d10b1e1658319058d25ce28a85098aaa14224b8c2ab05cd02de1dd8126815f02dc18e80ae92df0e341da83da92db0cd40fd844e92d717ec31a80c90b4d25a639880a70ee1) (q (ReplayFast.packedGroup 6 0x82414b40d981b2128a1cbc097072d130e22b823708d310fc23444b3886a12cc18640eb887e130c075401b83920704217843c801f003c00d806690171574109845e8ecf09740c0473b887e1cea3a4c33700b10b2e39987670596202c08487488ecf1ccc3b3882501f621aa4d3c259051d2696031812484cb11d4132417580ca0eec0ba42af80c60abc12c83a093470024008806682c300c41bf8160934308ac3c5499f818e163a4cec24b04a2174a121c5ed048617822e1c2150b85266e239872688d7018c15740cf819e11aa34fc22d0d3d1e3e017878e9333018c0928997805e26561a981d29327018c08f499183be0e4c077498f86f6263601681d293171064162498980820152373c39301e519ee373867a8d9b092c3664987808603b2357c4710d811aae02080f08d531aac23984710d511aae35784790d55261601b80508ccf199c336824d0d25199e129824f0ccd10ae215897a8cdf08fc11d82370cdd19de12882450ced039e01c80e68dcf090c37347238922121c391498386b20eaa4c0c3f112ff0e341d1497d843a09b24bdc03b02a6039a4bbc6870d12092c33240e78722039a03dc06100f525d6073897387461414266496d807a01ea4b4c20d016520162c887e58b6e031c2ba451f80ca05bc09142a187720a820bac1750245119e02884ff095d10de1ec8466862311c428f42db8ac2158c21b805d05b60c441a34799865a0bf4271477182be048a3a1c1b7038d1cce3a1810b0202045439947438ee2044407e87428ee31dc439b4797877614ea3cac8d5025e21423c9c7930f2a210c09c88368f2b04d409b89268f27208c478813b11c51e3e1c081d28f17179c3c3c57b018e165a0d5c1ab08a11dc608388048edb162417d85808a2310fc288476585f60d1a293c2f7068d01d603a80710039113e2938514867f11c4229844f08ca0cfa3abc74f014a1f923a3c45508c11cf6030807c8e77115c27142c9863a0c7c164473181360302397c09b072d1cb6256852885bf0b7c182472b88ee18e2290c09f0a411c4e03b80c28daf04a409b81351175197e097813111d119661978329066a19722adc55b05c5193e32f83310e25156e0bd82e08ab304bc09a88a289c7138c1a34555887e11042f0455388a613e4234454f887e110436b454d889e06ae0d583468a9310fc22086de8a8f162c2d380c70c690d261a48564861f0ca421a830e872b0e542af44e389c6144a2a0c435089d14fe0058056800f13fc003419780ca065a29ec457049211a229dc063024514e61c2843c852f0c7418d8257052d0a5615582e080e700c414a406f80de01cc00e451d8886147229bc097017d146621b8518861f12cc1874535814e113a151c031054514be030806686030c0429742d585aa0ce422f41b184aa11941ef409d813a06c2299c457087e11e423444dd83f61372297c2ab05c514ae4b9830c8a4f140416a45218136007228fc43f0a3b114c23441b18362021a28dc09b010d144622b84688a1f0de4151450d859a0b6a0f3c1af03cd135622184d4832f03640cb41a382d2068a285c1ff0cb10b2e07f82ca88d7041c3c742a581b20a92073c0cf01cd046e068811a85370a4c14d429f85260a7a187c309061d0c36184830c868f0cf41a34469868211a2233c34108d50cfe1a0846685b70cfc16d44f78a9e13da25ec54f0979141e2a485468677155419d45018aaa1402276c4ed0a691416276852a8a0713b428344ff89da13fa258c511096112b628884ac896f14cc25b434f8a9a0d3a253c54d0a5d0d3e28f834e8677143c19d4007894e001a236c34108d90f7e220896c874b0c041ef41a9804e06a2150c0d90749034e06b80d2816f036405b40f381ae03ca08fc0d9023d03c606b80f081df035c07740ed81ae03b214ac29505410a8e14a82a2824f0364093412181b20482092c0d90249048e06c81228007000c39d41b781b606da1d0c0d90741127606b849c89fb099c06144f988ca113a279c02b00a913c61bb843d06b60eaa26dc453087e136a275c321016513a6083880689b70cbc24284da89cf07e4220844e89b7130c23043df87be136a272c4510a86138e2ad83410ab211a2270c45706820914221846889bf07e426ec44108a1136e03b897089b3045c3a044d7863e02c2157c0d9055d135612784d381c60762267c30112e113262b084c78a6e1352261c44f03d307a42a944b38966113a0f4c5550a89079e0f3832103d112ee1848435061d12e604c820b016512d60d7820b038912ce28485448957155427444a988a60952252c2d108bd127e22781d70862069c10681c488cb0a9c2a143178ab6142c18b443b89e613c221bc5370a09101e10680ae87bb095c145439784b603021cac1d707171524270405d8a3a146a02dc05b001201721b8c1af043d0d3622a822908c10d2e12f81d4869313cc27142af8772048a153c55b0ab10a5e0d781ea84cb0d04221823b08d109561a0844304a211a2109c5550aa5081e13281d5814203020b5c34108a611d40b584690aa615542ae41ad812e02ca0d5c51b0a3a152a0b5c47501d7114c23040e9812e0302066c4c30a9a12aa023c397072a0c8a002c0d7072e011a000c0030e760a5c2328787054e1db410982a70eda03a43cb842d00061cec1b8813d019a03ac3ab80010e8e05940b182070f2a1cbc02f811b09a2) (ReplayFast.packedGroup 6 0x1332039c0730d41139621f84e4897b12f406f453d81fe039a269c093049a134a284c22b08c51406054875289f30ca42a04333866621aa264c0c9097701cc309411b829e046a14cc62f0c160a6430c4465805e018c4ca8122869b10d41a64193831e064c2dc4079808601e2230c32f0a990efe12886cc872b063c2db407380e617dc31b863909f218a20aac4c902a90d0e1bf837505850c361ea8294859f04a442041ed83920df400d41a7886a1182053c04701e501ce31b80a7041a07b413781a700e60f3c1df82cf124210c422581c912f2257a167c3bf041a0a3411782ce834f029c0f6820d0522101c0158339051a08bc0cc80670022018402c8337097213c41868225034e0e5421a834308ca07e445887cf0b96052443a446589761ab21a1c4bb0dbd0ba6174840905c507b60f68636867b01842bf41ed814e08340f68494861b00ac18685d303a2074c28081c4861b00ac00980950e9202ca0f6c0a703da14f4117833d078a0b3e0d8863883db0cf405384eb080e00ac1a181c5039207b411781a7061a0e541948545059e1bac36786950622119427343958a921c5435286d5062207e40498394861b08bc05384b9064a0cdc31485910a120b3c18682990dd116462ae83110c7107b6145819900ce074c008801906a20d5407881b7013207b21a1c591014d0b3e1a180b908aa0b3a2a2c22f0a8a157418886df09ce1ab22c8c40700560744033801b0382004400c835500b217a40db457f807a01e229ec0af0a96088a28bc3531305143e0308078814f029c31b44f181da03bc022804688db250447e813510a5117e09a8854857b0af42874243933a090a1e4c03d00a906c6229853c81770d4c1ae843c814f09bc05d81b1077e117c05383c9067a11b41e7896488db0cf41e48289079e23f40c887e487930f2427884950a2e257a053c26f017606c41df845f08da15fc1e789210ffa259405384350cb915fe1df83c912421ff405385868a9700ac19c43c98792145229ec80b06210f261aa835d079114d63f880a50ee5145e1cd87e488db125422fc26f01760f8c0d843df8f4a029440042db859a0bbc1ec82db08d904861dc8120867f0bbc1a3433980c6019a0d8c339067e06c4340864b0d0619fc21a83df0a8a084c22f41b1867e0ce42c386370c72114c0d8451586fa10f20ebc1d70862069c0e24513917e228c09a881e83630cf40d8433f8672168c19c8637067e176225dc45306220f14405433f867e18e422a80b90686092c188855d059e18a219fc6610f150cf621a862886730cf419f84bb065e0ce432382f7068e193428b85070a26139c3224513886a1922280c355036d0ce61978339068e0bdc2cd43398a2e141c26e859b073a1642169c5150672140416944bb818e0cbc25d83470a26163225dc2f70afd0cfe19e84bb0ae616a419f84350b410cfe0fd832f07be152c02e834705d60bbc2cf82950b560f5419f44bb8976031c2c644bb818e14d419784bb0a86139c3f24535886a1612289c51309770a9c254899e867b0cf403942178636085a19ec33d05a911a63f988ce867b0cf42d080c70b090cf61048661065e0cf42d585730b2e10fc234855d0abe142428385a9086a14d425d446988ae10fc29e433d867a031c3c3899f049602e422b84690aba0b3c2c6453d8a7a11a4117828b0332164a288c24b0a2119be177861c8cc3082412b81af043e070431ec063005e019a22fc43508bd0b562ca80c70af101ce03982d50bf2181e04b80bf041a101c0d6803d00561d2216ac0730bf20d2c16a86070cc21b64385833503f60d2c36c84410e3621ac38846078c560cbc303863d0a550b5616a86610e220d2c36c871b086a0f7c2a282130e361c7422fc453078a117a16ac62b05aa18f621a863a85ab18ec19782d5068e0bbc175832f06961db42ed862103f60a541ea833f0c790b561a585150a2e141c2ed83df0eda0b522d2c45309c501ce2fc863b0b1201cc2d245e9866e12e219dc337094901ce10680af09d60cec04c84b9064a0cdc14b8073094a08bc24a83070bd21c44385866f0532253a2f4c5e90c7a181c22a843f1245129601581ed0082016219dc20d092a0a34117833b0db21c7425487110abe0ca421a850709ce1a9a19dc32f0bb618f42aa84530952138c315855d086a142410984a506190b3e1098509065210d418682cf067514ae17b82990a560d1a4d7c2e505d20aac18342cf859e117a16ac2130a020f1416a492385ee138a33cc2f70c0d16262c485a48437046410d45898c66031c2c4466f85ee18ca11ac66f046a19e2479c1e908bd23be413865f1139239646b8941025e214a3d8c7d30f6204bc3e047f39156112c46b40878366021a1d6c35306b20eb2043c095010d13ae18d84ea8ceb19d413c82730fdb2394475830b0fd519d633a827d11e61fb418588ee8ceb1fcc491830b1251135e18c84d6846b08d433a49ad805601624d5c637019216a230fc5a1019218a2178c2fb05e2187a19dc3090675174e0e481c1085e06da11cc2350472174a133c267018113e621a8329087e08fc4d4831104f613e24d4c43f086a05aa435c299096509a60508269018119d611882370ce91dc62b980c90b0d0cfe21f833e8cef08ec33b409b813602fa32fc1290cbd193e32c864e89bb0cd426e44c388f6130a132c45304c9128e1dd8770852f))) (q (ReplayFast.packedGroup 6 0x1214365430d8d9211cc36342f388e207aa16dc24f05b50ad603b826a8543025c133429f80ee13f20fbc09103ed0a7605a8744810321a43e38149112d01b60cc89a68077052401d808100da12c4265429786f20a8a125c32303c6029a027c03700460dac159804f05fd0226185836b010602241e2829e848f129c1ed40cf820e033a11ac02b0a5d033e1c782b700460dac25e80cf078625ca0d4c027053901560d480270616023201fc03f01560152118c0fd071e00ec4ba421b856a14920ffc35d07a1023625b808c80f3058c03c40578056015a0f5c435087e154a0d6c481047a0b6a0c9c193048e092433641938cd2094c34b4191832220240838540832303740888540831b190423986348317064c2d781910bf1013e27f84af009d055e0ab86d70cbe225a0abc821107a04b440a411f8132083425c840706360cea05cc0b9089a112449d40b9928e112c49e40b5821a040c40340938c5e02e40ab85f5012618c431680b50b0a095c2eb809104b6168412c85c9074e157c1c581fe812718c431681570bea024c14685b5023e172410485d70316168411a838b0abe0e9c317418b8b6a175c2e480e3012618b4060831d0c62093c0c684710c5d047e0ab85f5012602e4147811f0b42030c0ae8222823f18b40ab85f501260a342da828f033218ac1cd82090bae02d42c2862f0c5a120c26e8543054e12a431840b582ae17d4049820d051a16d40ab85f501720e5c2d0862d045e096412b85c90bae18c411a838b0abe0c4431740938c52062c316832f016a175c0ab85f50172047c1cb85a10126110423786310c5e0944254855f0a0e0e2c24f418b8c5a02d42eb81f90b69047e31680b50bae16140fd80b902ae17d42b585690316168412d80c30e5e0304030862f0c220c7c04f8223003a18a4017802b032e05d41e28495023e0a2c1508534823f18b405a85d7088211bc0ab85f5051216d439982cb023e1064170866e8317062c2c240b582ae17d405c825704120a5c0d781e7043e06b404c81eb088a0a2c0ac80b483b3038414541ad8b0a06b431441d784ae06bc10f820903ce056414540b98c5202e43184195841a0a3205cc0b908f218b205cc0b90c5617940ca85d709c2158c02e86110eca0cbc31640b98bca06542eb84e10abe0e2c2838443048a055c2fa80b903de08342da85850c5a193c26f8091018e07dc0ec85a10b92041c07e810104c206644118763018600b41e440b982ae17d405c85c9033217940ca85d709c2157c1c585070886091410d85a1012618b419785b503f2075c273421b84c20a2a05cc5e5032a175c270855f0716091405c8585012207fe0fb85b4832b055c2fa81950132055c2fa82090bca0d2c20384b90b4213ac19b824b094a02e412e85c8832b06542c241ad82ae17d40cac0c7069616820c5c0c70c5102e60ab85f50bca18bc22a820d0c5a02e42d0834b035a18a419283370c2218c42a789230c0502e62f280b90c5a18bc0c584ab0aba1444318418d89e222120c5c4550456086a0abc62f031a17943148631091608a40ab85c9047a18b426185650876062c14081ff0b690636318861f040e06320abc61f0c5218bc0658585012e09a413385e502ae18a42eb823108aa0844137861f0196161404b80e9016602fc19283370c060654135418b831616d20cac0770c621874179823882af18a411481ef0bae16d42458231061a0a040ca862b02ae18c2186c4ef054e1384318418d8c5e063431581578c52187c0658585012e02fc03480e90bae08ec240851d0ac2131c229826f0c5a125c19781f504721394175839907ae1724308866f02ae0bdc30141578b6a062c071830d02ad0f5e0b3817b0851063631783d70bae08ec0c643d78c5218bc22980cb0b0a1244316843f08fa17a4301418d8c52175c240851d0ac2131c2ae82130c3e032c2c28097017e01a428482670b920f5c0c6815701c616d2284c5090bc91246117823f092119164a188410b9704c445f449181d21682247c12304b2049223bc16f0726034a1f4c5850b6a012c30142ff85a20acc14d41ab87d20b6417f40458356123c248848d08ee1bfa002c00501e60114191442b8856037a2cfc48508c1132624384c88017004400580588b3b167423c84850c85167631c84710c6d166e008800b00a910e601480250ff510b61308712833b0c7c18c89688113020c185842d0112067421c429f811212dc14f45398be21674064861289ab03ec084886e89a71dc42be44938f0a0adc498447f805213dc1e1829a87e30fc41fc8962835706ac269847f09261c82269c71909021c9a248c48f0e0611e437c448f88f6123c248871c8357166c37d411f865e06aa032c065023d12f61b380cf053613dc26242b586e612f211cc4430902138a11ac44103f2134a05bc21d016d079629c81c4816b1aac05a416d89aa122c2cf4127847208d207ac1e502da087415a80f5024d11f623e87988b3f1c14240872888c7114c231459b8e0e11f438044d58e0e11cc38241f783ee1352244c59b0912266a2cdc72508fa1ca22c8c917056e246a1d4c6e703010d7e1d4835e874f094c188435f874e0d7a29cc539038115fe4a088bd025a23aa27dc2f30be512de25b84fa8a1311541e085088a9b244c4908133116115261d1829b0a8b13dc29245418f22212407d888689db082c05744cd89da) (q (ReplayFast.packedGroup 6 0x20dc098892681db03bc07683510012074a0f1c7af02621ef20eec8b7026220e20d5c2b7046106361f6848708f6190a0b2c58f0b1a11cc2c3414f8a4202fa003c0f1000d05060a087bd027e1eda0a0c1410481045e0168988810b02140db40f18b3a063431f40e1861a1b1435786c281bf00bc29740b1825a2292055c6330c761214244408d826e24e2012c04100560092041c0830e72045441d4083821604243be403386e600a414d854507ed008e15b80228017057c3cb4007800e00cc00584a11081002e05880330056019c1f8893d00c20ce445f808d0016100c1e7400b86d224dc3eb8011128a0fbc16c814f12de14c4138800b021e03f402c859b1226220419b80ab0105002e1c683a3055a002a046c08d01631e3c019802b06720b3a019c78f006624f423e80df126e1e1407080b080670fc401940df8066023620b83ce80671e3c019402380460d9c4c2872d130100ce019808d01be03860b082c681bf24f44768785126e210408480b1857216c2046c375059e00d61dc83d080671e14476884102120084019893d06d200d415680df06d2042401084bf098212b4282898513021f5c16f8944806b21041b4878511da042401083070802251415184931302148c2948035095a261416787d706ca0cec440403386ea10441e64007800e00ac01981d100ce0f4c4a3800b0b3624c415680a30ff20c2c0d48027011900ce01988408107082c053403783c60c8a019c94300560ce42e54025807e016415d82bf0495001e3c28025005e06ac4bc893d0066041c08b81d107a6074c4408913128e24c41a880e103720a4c0118335117e240c3fc87d701a2017c0418325006e001a019c785128600cc1568979127a00bc19c8067117e01843eb80b11102052406783d3126102c601780670022250c4bc893d06c607441e981d3128e24c41a880f102ca2514253852509ee06a43fc4033806624c44bc893d06c600bc19c8067117e01841d987d7006e0774058893683bb0c1c18183e3081a129416b89450a460e340a78246835700940178339071502c601982971262008c23382bc80a302c430a402592862104012813711d900964208785128604c445f802508fa03ec086888112260e4c0ac8991132603bc0ee8220804b250c4208131117e018c251894506da1e1425482ad00a224dc19c80310ff224c40d5893d004a129a0d5c339006224c415680630946251420e830505ae067c1d8813d02ba05643eb8881072225ec1b584c480a30ab409888bf00c6128c4a2802105d612c43eb8971006e0b6402884af0a0606ac1e286a28963018c251815d052a0c42254c94306da12a449b8339060e00c43fc8931004a1292254c4a9126212ae018833889530a5c4a182d10d39129e1f2897e894b0f8c20e840d127a251415b897e89430e044c642df88020b7a17ec2fd05f619e217ec61505fa1802151c37f05450a5e15c82b3127a0a5c49843cd879a0ee416742f985f218ca227c02b07910be630982f9089d127e2e3804b0b5901ce03985ba846f08dc2cb449181fe203a0ffc35503fd123e2d7804b0bdd0ea6142828711bd0d360c385ac8113009c04442ff8896239a10dc1f50435039e13780e685e70ca417942bd80460bfa11ec0310579086e243834c804b009410d4233847a08ca01dc05f007508c61b48230832301240c841b38366146a189c41b075106b61ec8313035908f611e82370d710ea620283a885b7110c16d448b935e0c12241c4e90e7111f63c28841022224f2171c761025e1d3a170c7eb02521f9a167c51305c20b3c47642e18ab204ac415415782ae0b84171812b0272206a171c82702662042170c1570dae04ec477417585c205d4171435b80c6123a120c14310bd011e02386aa840b0d6c1024193832625da11cc2390d0a1a1c1228688847308e412482410d2508e6345824f0d2d0806333847d0d0907f611d823881cf033410080e683e722bc45884471151039e0fe81f10cb5031626980e7019603142d140e78bee031c2cc40cd819a19441008652819b033434681fb0d3103360f982010d1d013602680cd01cd0cae3278659064e0cac33142199256240c10c88be88ff05c4032447d8d120944332417783be05dc4c343f786d203f41c783a28677051429e416d86760fdc0b686fa88eb03ec21542c1858226b21edc44b0b750e4607d839112f613341ed433b86760fdc23c84710df9115617b8634889f180417d860487ef0cec240847b08ea1c7a1f6c63f08ea19021f3c3e711ee0fdc47d43e787ce0fb447a43f188260f3a1b5c37308fd0bfe1b582fe86df0ff41f841a986de06a205bc173016d034e0b780d306b2147a222c329096506c623881b0877f08fc1df442992be215408887a28297052c0a888a681630bbc3104053866e014c05843d78d5216fa1a3c967068e254a1d3c1ef01650d1e18587fe862b113c19f431385de0c4c18a83470a3214321cbc30b0fed0d361a681e909f10e2e45f88ed025a250a1bcc3270a550d961dc851e84671b1411986ea86770cec0b6872086771c8c38484850dfd0cd60b180d2864b0d9415b81a886230184250873c83d7181c13081eb0aee09842e88261061a173c13085cd04be09841178311087e157c2e0850703f60c6e27c809283d7097c130822f0d6a1b1436086570d860cd40fd847103d61afa186c30d08f2) (ReplayFast.packedGroup 6 0x4142dd85ad028e074a0e7c3d306e624cc4968365127624e445c814705a216b42e683d3125a080c02a87f481bb26341a886ab070a0d4c06e823106e60d9410a81cf028e16b40ec820304461acc10b865483b31aec0ec86b6846304cc11881331106223c44682150896053411186ba846304142dd85ad0896051c4a540dd931a0d44355838501ba233c43187f3020a16ea06ec98d06a21aac1c2835301ba0dcc1b288d111a605440f1c45d0b9d037606e8865118a236c08281510b590376225845d0c7d000e1e980dd058e078c00182bf04620c343ad8755056207443ae844b08ba1c32186c3d302661e243cf878d029a0ac40e886bd08961e82118c1e307a60b1c3bb87530f0208c40a686bd089607443c142bf86e21dba0f1c79b0efa04cc3ac4027804e0d9a0e9c92907de24120e2c3c3033d0146175805112e20afa05ec547017a080c2b9410d826204340af813b121d0436098815f106502161e0858880270714042801282070fc40e940f98f62078c09d830c816b04c405a80f907f604340818133101907760ee8401026604ec40c4401919604bc42543fb8e6a04cc39f430d861a1ec21e1c19909290f061e183c10c310fde47281330276207215bc1ff0a2902e615b80b91216111c48840198032003403343f187e204cc097884287e3205c09d88c285f300ac057412182420be20d6c48103590fbe225892487b3268c279436787de0d9a19dc47906750e2e23985a4849706fc1c540d781ae0f620b1c16304950dee1c0837b084101ae31185a700d617321d3c22f074d0dc63b981330ea1098e247857c826304c41318813027622aa131c12f026620c2113c2630bfa089c2f54263845a08ac2f140e784c60dc2066c0e701990e9e1d382f287db17ec15e85fe876b06bc107411b876a0fb408d873687db04dc09c8738876b1da439f81350efd046e09d876080bf0ed402f811a87b30184021801c879b05b424b87e285f70bdc177867c82ff178c2ff82490b8905f60be817e85030a042fb42778bee0bec2fc41df82ba056c06140338ebe219c46a8033119105f60ef817c82d710fc0b5827709b50e361dd812485ff0e3417f88f10256230a17fc13905fd0e3649388b3025a238a0d9c1b3013a09aa1b3c36705620e342a443cb855a244a1dfc02b0efe02943fb43b1855a22fa138c7ed04e204b41cb892e87470a742dd4393921a112c49c42ff826622620f3c2ff03ce23d217fc12b0272233a13ec27d072604cc2bf82ff11bd0e4e45088950896226a1c8c1330e9d0e2e1c2898d015d085e10b84b886e7252446081331249079e099889a83b3095c104837103b2079a03ac2ad1285003e0078074829f003c0a7436d801e14821afc00f06bd0076007801c846308c43bd436b825611a213ec8f504fa2382086c7351006040c40940f9827604343b980f90e95043608680fb10e50d9643c888b026614ec43041c3843a070a187c30f06ca043c088877486cb136441a408d86ca20ec04688e686cb0d9409a813b11e90d96427813910490aee095873483cb079415d4363907e214c09c882885eb23743f4830b11910bc62ed83c307821b4a028c05105e20d8c17a861286c70bc43074219855a08621a6c795127909fe156892a84fb112c47e427b84f609f413f890c84f723a413d88e0865b0cb42934349827620aa192c3250716228c09988fe86770cbc39d4335935209ec179406f8e6201bc0614329827204b445c88bd08962292192c38b025604e446c43238c8a0c8c42a8133103d0c8e097813b11b10ae61f983fb12b506460c885410796000a0a0c2b902810c3609987ac85fb05740cf42f99326055a15fc2fd05f1093615f824c836310d40d842bf861a164c12782be849b17842d5824d0ba10c3e428891b021a1e72186c251057d0c1e25d85a2818f16340638636860b0ab449e42df855a240a15dc2bb0db50b5e16f82d709aa1242176c43f08e20c3a16fc2d70e8203dc3a642d78ed61354415407380e619aa063c0c70b510afe2e082530b290af621f845308e210d447984f883ef07dc12783490a390aee36f84710db90ae627d85ee83cb0ae424282b908e61b8a009c0af0576004c2e9898d06aa06dc0f242bb81660cdc02c800d005a174a15cc6e508f21b8215bc0b9122503ae23880ea80470454011418f831e0d32037c00f00dd0ab6237800685030bdc2f741f1831e07c20aac3d902aa10da10dc58d019617f20f4c5cf00ee1892093c21b0125015e305804b0b79005e21a84f903d21d1a00ac12705590046008801700ad004602b80110012005401e814e83e307c414042ad855a19ec36842ad877e19dc33842a3886a024a11bc23f046d0a76304804b0b1503ae21a832901d50a5e2d884cf0b6507861a88296806f078401b405180a218ca14dc60908aa185a0a0c1410de10a5e1ac83d08283050417b82ef0dd909c645a87e7061622f2123c2470c3611ec240870e8023004429f41418dde0bb437b4083810620843b0811111cd007e0a2801f067502060a08080848f1bd437884790de502ae12380aa8497261c1a580788263229448681311059091e123848d0e55091e2448634816b02d414e8870816b091c07d80b51059091e39c80f90edd00ce15b80328483127c2bb4231846224b415c877884630ac4159877c83bb077449a40e78a16039c2fd41d39166)))) (q (q (ReplayFast.packedGroup 6 0xdfc1be84170826017c2018351134603cc05e82c7082a0724098820f09ae0b9c0a0896b060e14e406482fa817b152c0b140b58066066409e83e3016a0ddc1c1849702da0c8c0ae8159030102d602f8199017a00cc0ac815d02be02d40cc84ab0712106c20e820f02da064205ac1c9033202d420f8183083e00cc1c18377033204f41f1815d02b205b40c040b580660ddc05a40bd8206088c00a40b58332125c0b6842102be0c8a02fc1990066056c0b4805f017a125c05a816d06460e140b6832307a610744b580930172024409982f4816b0dec0c1405f8332083c019805f070210540ad819902da02d2044c34d029a041c097819280bf0664136821102d2059c0ad818707a607444bc81b902da028c24b8089025225ac02f87db02661f12045c13308ba0bd438b405f81260bd41a3805f026613444af895112ca1ff4045839d035104a60c485bd0b5e04a42db418782b606640b684970645022603a82df023e24c404487f8806700cc01ac199092d00ce0cc816d00660394191815f02b2057401a8187083a12ac0c8c3230146152c0c8804f10aa1e8c4b187db112225444ab82b305b203ec14b404f8276211c42687b3009e1d020c8c943126e24c43eb804f0f09061e01980e5064605640ae813d07c612ac0c0c54b019f0604067813b0f461f6c448895f03562542067c943060a24c444080cf0f0906064288847101e1d04067885482c3211413f813b129900ce08680e5033210540b04027869a009c21c8033126e2514498847d06cd009e1e68857108e21340838026806704bc019416187a20ee405ac161056e024c05a8181025e1fe4498830b023d06061e6884706162162098c84d12aa256449b8369025e10e4466815d02b2152c3ec8889032210aa086c19902d900d60cc80cd041e043420a83cb0332033410780e5021a00d420a816d116204bc41a410d8262056c0af8187033203940c081a7083e04320d3c4970841061e0cc841b082604c40ad80e5030204361e5810d02da2482086c10d0276061c41a413181ca04c20d0c0cb0269064e46a81110ebd062634d822d0d61012e025805c830f116c13a83ae830705b41914181920a245409d882e800300041318281048e1dd2000c05b04c600020b5c43f08f21182083c851101e041c3a0416581d2059c29b4163846a060a0a6c483022203f43a2414b86b60a3a0a3c0b9012204cc0f988d308922352048c0910a9a247c2238918812302444b2844b12bd0246226844912b9023e02e808f01221652075c3bb076e055a02ec58f028e05342be858d00ba08ac2bd82590b0203e404983c503de0af42c5405d8b1a052c0a6857d01e2051c2c681630aa20a9c02e857b09c215e412e80f903de162c075809280bb058c02e8583028e05342be8551054e163422980f103ae0a7c2bc82550ae501760b1855700ba03c42c58587065e0cfc2c041638b1a03c4231414d829a16320a3c1470afa16342c7814d826a161a0a3c5870b16163c2bb858d0126051c2b982530362052e1e28580828f051c2c680930b16163c2bb834b04b615e407c824f03de0bca0a3c58f0b16163422980f10aee15ec124822b0a66157410981a7012504d6094858b01260cd421a827302d504a609a812901d214dc1178093066a15b404e80af8416018417c80af003b00f400e4129826a03242d38129066a024a09ac0c904de03c409a8595088609942af850712d607d418d413588a603a429b822f01260c9c19a809704de17742b6861703fa0bac177829b0c46014c155855b0366003a094c237047e12d4218822d02d6169a037c22f00de171208fc2ad128d01c605e807105060f3c0cc846b044602f40ff80190f1e1454104874280e304a405e811f07420ee41e88375079e0784157846b0f1e0ef4110828f07fe268c03882dd030101c60b782cb00e104a62a5811f817a08341ec89a3017a1e3c08f820d0412078407983cf0aea0b2c2078165059d047e3c781058252047c08280a505761cda094c13502520294170412985c604a43a941358fc2029439c411f826a04bc3ab41058fbe04ac3ee40f98516000c14640dd8b9a177432086350c460b6c30b40bd8f1e07b205ac2f50125011605a813d0342011424c88a2816b061c0c485f880f3151c2c4839b100901c60f780930b7616fc15e85bc800701c406e810501f202f400183c3050e0a240cf84150816040c0c982e500c20cf403c80b480e3041407c80bd00060f0c1438289018603a41a58071033e113c0b18415020602d411c40dd87860372082c0f9050e088a07cc00307860a2400d40dd883e067a05ec00307860a1c14480dd062202f400dc53b06a6006a05ec131020a040c06180f9017a2012082c10301d2047c12640dd878610540cf40499342031a001c3c3050e0a240e283e3082a102c20d841f0006119402480dd07a60b1c01781d1044601242038241053a0fa4068878b018e046421a822b117903760178407100a034629780c280071194001898d06a20d841c286ab01ba088c06888ab114a217445688af0296078a068c3d301a20414485890d10e22424483891107660e3c14982d10562051c0d487ee828f13d41f0834f0a5a14a41e38433073d0416099891d122a05342e140dd931a0d44355838506a603740e7814710be22f408283da828f051c43b887d10fe053422585cc828f) (q (ReplayFast.packedGroup 6 0x264c29d83ad052a016c1418339001200c4015807d000e030c106854700ee16744b283df009d01be0ab800306460ab41fb8459006610740ee83450c6d01a622384590c7d00ce019815700bf000c02bc0f1064500ce00280570002002c4c9853b06b2016c14181c7035e03bc2a5800700be0f5c2d6803302c20544407813b1121017e07884290276041a02dc1c301f1015e03184230f2e01b41c6404b843618da019c8570276258a00ec1db043a06dc1ae8124803300ac030801c802f0f9c1fe82b8802300444b0895f07d623e2008c36f11fe0f941fc8900800b004400b80050176071a008c011002e00641428063000a08840924019802e00140e04017802e00cc008401780060a2c008899706b50046001807102ae01a4145801704c2097c0f58011009614dc07680188097000c03880df02ad006600180190096017402d812b027e21ea025c05f00b9006600c805700b9006609c812d0096140402e4011802e01c400181570022037c29b4011802e000c0388157022e0044038800302ae263c034828b002e096c0f5825f04c2037c04d80bf01020c7418f806f027204cc00c87bb10b6054c44f807b08120f4c161407b800608140db8893039a0bc2037c00300d20a2c00b81eb010201c4037812b0f82050c431406f802e000c0388069051607ac0ab889d10da052406f87ca80b722ac054875a80af000c00c80a907221d8200cc003009604cc44a4017892a000c0388157002e01a41ee801900ae0a2c12c846f080e06744c7833d05d2016c06e4057837a089202ac05700a900660378546802f000c038815700d2005c03d854704960f4c04c80df05160974059831905d201ac00c809280f7000c038806900dd005e237807b0a8e1e2c0248017018d01ee001807102ae01a4009c0e504960d54009404b921a02c41d4401781261554025801680ef031c151854680df055c0728979070a016a034c00300e2055c142802f01a2000c0388157041a0824142822301ca0e1c1c282ff04861e2c02485ab048a15fc138867280bf1da405488e080b709f402b832906d60e4a02ac57f00aa23f202bc57f027204ac46b405582662282025c05d03f60b542ec4033850a03941a989a50372088200cc019009604ac019404b8f9a1f2418587a880331efc3e1830b0f4d00160018005009600640dd828a8033000c0318005085e087407a847f016e04843b380188097000c0388156800b01c40024045808a11b2002c1c9041a0824001828503de055c03180db092a012c0da80050a96046c0338547074600c406082c9063a0c7c4c54005892a000c3c9815700aa034406080c30a9600c418e831f01a6046c02b841905960b242ba830307d20014052842d05da16b4127869080af055c2a5811b058a024c002805d014a0bb402b405580061e4c126832b092a000c0ab846f023a0ce4004802b018e20142aa811b00aa0e64189841906be114403d83e9000a150c0ba830906820aa4047831680ab046c0468083022a0444413845d1051012e0ab89a506ba006600c81b6808b0d8c09d813711d500d6054805c804f076c4be4021833600040d24015804e024c062805d0bf617f407885ff0bee00842ea80150be1009e2fb85f10bfe17ec21f80f1012617f421a83790bde0cdc0138599006a175404c80b303de05ac1f682d1088900d612882f303f216ba013c097074e03a2010c2070042178c2b38269014217fc078817f0b8a02fc22b8069004e003c2f9811902aa06142d740278bfe02842fb802700ba17c40298281067617ea010c09d0bfa175400685f70be2024c1938035004217ca01ac731056a026a013c5f70be200bc0788331005617f41e280350baa009c2f982ef059a0c5201ac5fd040e09a42f189930b8a04641158105076222ec20a8044804f17fc22985f70be203c41988443006a009c2714035845e093c06180770b89009e07885ff04ee0a041d285c503ee16ba010c5ff088603c42b382ef05b601bc1c54015888607ec21a82bd088a0b440b5400180021e3c0104001804218f40108035004e0664000801507a60ab403a893103a225e408f80c50146082c3fc80b9061601541e28716804f0664013822680671f543e8830b0f55009e07380008043066424b8021039207042178515004d0086010820b0001009e013810d0645009e013802109da0002013c15b02b2057c05e40218332031400ac26900010016306804b0b7d00060cc84970002022400a400180be009c00a8199000205b40198351063a0c84002809f06ae066409e83e3064613cc031815d06da00c406783770115000618f831d0042017c01380330332104c20b837f0686016c0b6820f019a0c3c3ba80010b221a7a010c05f004e0054019836106a206641568035016a099c18e8321013e00144408021041e07b2010c841064613cc0af815d0f0a25143eb802108e902d6156803306a602d44d28322816b00cc0cc837d0117083c0e44027833200cc0138014811303040b380be80bf059400a4027870205940b68497041e03340ef854c802b00cc1a9819900be009c1c0849702da0052039c13311ba2354225808a802b01cc00a89a51256253409988c680e718f41114027816a105c019837f0826017c2018351134603cc05e82c7082a06641f1816d0206057404480730262009c17b85b0820706640b68033016a) (ReplayFast.packedGroup 5 0x4cc3d140178002017c00840018022000c06c8993134a0654000835306b2077c1d5804900f20c12008c0050522001400b8025002e083400289931332004414782610b1100960558324802f001400b81bf13320c9402a82ad08b2009c31f4017804a055a008c9a501d6145c00b8010805304cc46e400d801a1532013c1bf01ca25e41a9814b064a0154156844703cd00964d2835306ba10f4004401f855a02e400f40238a8e012405c402182720d2200fc07f00d61f5a00cc075000a01d400c893f002a007c493802102d205ec0bc817311d21f4c43d88bb0936101449c8101071e00ec064839480430054010818f11d1008600c893f00ea005400f81a3124d007e13c802111d1006600c800500e9006600f83d3008a24bc00c801f0b5e09ec015809280330114474801900661dfa00cc01f11d2006408b887b0202009200cc01f0c7a008c48680ad003e00bc01f88e900320f540138939020221ec020804702fa029a013c979003d008e00f88e90226009200cc01f00321dfc02d802f022a03fc49c887b00861b9c04e80d68033007c02288e900c2035400c8023004b25e449c4023805a0f2404a803d00b20cdc0898101121a21ec0bb80a70e6200dc155896c803f20f40118027003e00a43bf803d058224e407e810f004a21ea014c111021203ec033401f804601140ab88e9005205bc0b8887b124e09e42a5877f009e007a014c83d004600c4497802902ae23a403289a30a1e081c0cb852f0a9621ec1df80390efd00c6018852e804f01141ea802300de24d4474815707ea013423b887b028a0ab44a185ad000a05c401385ae80df20f402288e902ae042c07b893908ee21ea033c8e91272127443d405b808a23a2026c4250b71008e41e804511d201343bf8109004624d43e982d907aa0b942d94023808a23a43e9804d0efe055c255892f004624e441e8109009e16e420c8074809f0f8c1f9818b000a250a012c02512190136022854b02ad0116010800300e900e607f8039028a0132019c115021224e44bc883c805706fc1cb8940804f09e4493401d800a0a42006c1470122113409981f2801300340048496801b00cc015800d02ae00240b88063038e0724013809b003900ce006815700c6011400481c7009e26941c6835d0846109c11e803303aa1cc40db404f801a055c0158063008a00240e48067006200cc0ea82a1041d00ce4b58093086a19d42fe402b801a055c031800913261e5c091842300ce152c0e381c902da08740b083b5054a0eb407482d7066e12e4100400d80420026037833900de018c0028009001a07240e3801d051d00260378063000a00cc000841d0016))) (q (ReplayFast.packedGroup 4 0x40d94019800217ea00bc0010ba9005600085fc8027000413540118002012a006c60d001a00042f7400d8c0a0684305400b813a02bc29b4009888207d4074822f086a0bcc2cf82ef0c35001e2208126800b000400a4003818a000600280010156000a000c00100220034036846b0012018c05d8122800700040088007001a002c036846b0012000c14181bb0441002e003820d001a01c400880030016004c00882fd0915004e00680710022000c005819f05fa077c028808512ad0046038800d000e055c14182230001001e038800d00ae03e4006801d02b6006a001c0070022000c42040118042117a003c007004223fa006c63d000a1e3c4bc80e5070a0044106800d01f20f4c009802f0002096412b825b033e03b42dd8407067a268c02c8301003e01ac01280e103ca038c3dc81330f69004600980e5070a25e4002878f002e03e4000825b0a8e00362ce80b9012200340088028802f0a0c0dc821f0001004e002878f064a0ab43c780e5070a0154192897900d2079a008c44b028d000e09b8018800301c400080110006005c0178013041a0a0c0dc80d1009208643c540138022005c01780010046101c00984b9066e268c02c40258a9a01cc3ed4023800607444bc802f01aa00942cd844f029e008a012c00301e2153401a80070ebe) (q (ReplayFast.packedGroup 3 0x63400580110c7209942b2843b047608b40f885b6801700440098005002a032c0d0805d0ae2002a00ac005003a0062009c017002217640d085e08023004c00a82070022177a00ac9ab0029004600986430ade005400f85cf002214dc04b86370c3206b4312802100a6021c00740218c86005431b861901260c9c078800d05320bdc19682d303f9007e15080108027190c00a85eb08ae007c02e8637135603a429b8093064e00842ef801303fa04f40f482ef0c31008600f805d002a26ac2b7800a803f028c008401d8c6e13242d1820704d2179c31c8233045226a4049401b819216aa00cc635003218fc0d086408003) (ReplayFast.packedGroup 2 0x5014600040014005800a001c00c4005800a000400881350035001e00085a3000a13240084001800a002c008818d0026032c0d0805d0c36024c07480970a6e15c40e5801903ea15540038009066617b4313800d00a60a84000800e8027)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13934 : (runProg 6 (evenMask 217) (s13934,get4 s13934 0) p13934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h110 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u110 (R u78 (R u70 Z712 70) 78) 110)
  have u74 := (R u110 (R u78 (R u70 Z715 70) 78) 110)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13934 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7292 u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1432,Z2869,(R (R (R Z4868 u8 8) u72 72) u102 102)⟩,⟨⟨(R Z351 u72 72),(R Z7538 u94 94),(R Z351 u72 72),(R Z351 u72 72)⟩,Z1647,Z3274,(R (R Z5305 u112 112) u126 126)⟩,⟨⟨Z996,Z7686,Z996,Z996⟩,Z2081,Z3672,(R Z5783 u124 124)⟩,⟨Z1199,(R u113 Z2555 113),(R (R (R Z4743 u8 8) u72 72) u102 102),(R Z6853 u94 94)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7425 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),Z2887,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u107 Z557 107),Z7576,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1779 u102 102) u106 106),Z3320,(R (R (R Z5392 u84 84) u102 102) u112 112)⟩,⟨⟨(R Z1090 u86 86),Z7765,(R Z1090 u86 86),(R Z1090 u86 86)⟩,(R u107 Z2240 107),Z3769,(R (R (R Z5867 u112 112) u124 124) u127 127)⟩,⟨(R (R Z1251 u72 72) u86 86),Z2650,(R (R (R Z4778 u8 8) u72 72) u106 106),Z6879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7460 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1583,(R u43 Z3009 43),(R (R (R (R Z4902 u8 8) u72 72) u124 124) u127 127)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z7607,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z1882,Z3496,(R (R Z5578 u112 112) u124 124)⟩,⟨⟨Z1151,(R Z7792 u94 94),Z1151,Z1151⟩,(R u45 (R u43 Z2394 43) 45),Z3854,Z6792⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R u22 Z2749 22),(R (R Z4814 u8 8) u72 72),Z7103⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z7496,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1606,(R Z3181 u46 46),(R Z5047 u112 112)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z7648,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R (R Z2043 u101 101) u111 111),Z3575,(R (R Z5705 u124 124) u126 126)⟩,⟨⟨Z1179,Z7847,Z1179,Z1179⟩,Z2522,Z3884,(R Z6820 u94 94)⟩,⟨Z1394,(R Z2835 u127 127),(R (R (R Z4848 u8 8) u72 72) u127 127),(R (R Z7193 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7405,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1440 90),Z2874,(R (R (R Z4873 u8 8) u72 72) u124 124)⟩,⟨⟨(R Z483 u26 26),Z7556,(R Z483 u26 26),(R Z483 u26 26)⟩,Z1669,Z3278,(R (R Z5339 u84 84) u127 127)⟩,⟨⟨Z1001,(R Z7735 u94 94),Z1001,Z1001⟩,(R u45 (R u43 Z2103 43) 45),Z3708,(R (R Z5788 u126 126) u127 127)⟩,⟨(R u22 Z1205 22),Z2574,(R (R Z4747 u8 8) u72 72),Z6859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7432,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1523,Z2891,(R (R (R (R Z4889 u8 8) u72 72) u106 106) u112 112)⟩,⟨⟨(R u16 Z582 16),Z7592,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1784,Z3333,(R (R (R Z5409 u84 84) u112 112) u124 124)⟩,⟨⟨(R u22 Z1096 22),(R Z7774 u94 94),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u43 Z2245 43),Z3799,(R (R (R Z5872 u124 124) u126 126) u127 127)⟩,⟨(R Z1275 u26 26),Z2666,(R (R (R Z4782 u8 8) u72 72) u126 126),(R Z7041 u74 74)⟩⟩,⟨⟨⟨Z141,Z7474,Z141,Z141⟩,Z1587,Z3065,(R Z4931 u106 106)⟩,⟨⟨(R u16 Z787 16),Z7617,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1887,Z3503,(R (R Z5585 u124 124) u127 127)⟩,⟨⟨Z1160,Z7808,Z1160,Z1160⟩,(R u49 Z2495 49),Z3861,Z6801⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R Z2781 u102 102) u126 126),(R (R (R Z4820 u8 8) u72 72) u106 106),Z7111⟩⟩,⟨⟨⟨Z300,(R Z7503 u94 94),Z300,Z300⟩,Z1615,Z3234,(R Z5197 u84 84)⟩,⟨⟨Z960,(R Z7656 u94 94),Z960,Z960⟩,(R (R Z2048 u101 101) u111 111),Z3591,(R Z5720 u112 112)⟩,⟨Z1183,(R u49 Z2526 49),(R (R (R Z4026 u8 8) u72 72) u106 106),Z6825⟩,⟨Z1408,Z2843,(R (R Z4855 u8 8) u72 72),(R Z7226 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7411,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1466,Z2878,(R (R (R (R Z4877 u8 8) u72 72) u102 102) u106 106)⟩,⟨⟨(R u43 Z522 43),Z7563,(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z1677 u80 80) u94 94),Z3283,(R (R Z5361 u84 84) u126 126)⟩,⟨⟨Z1005,(R Z7739 u94 94),Z1005,Z1005⟩,(R u43 Z2212 43),Z3756,(R (R Z5853 u106 106) u112 112)⟩,⟨(R u22 Z1214 22),(R u49 Z2588 49),(R (R (R Z4768 u8 8) u72 72) u84 84),Z6869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z7449,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1573,Z2946,(R (R (R (R Z4893 u8 8) u72 72) u106 106) u127 127)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z7596,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1849,Z3388,(R (R (R Z5417 u84 84) u126 126) u127 127)⟩,⟨⟨(R u22 Z1102 22),(R Z7781 u94 94),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u43 Z2249 43),Z3821,(R Z6758 u74 74)⟩,⟨(R u90 Z1283 90),(R u49 Z2682 49),(R (R (R Z4790 u8 8) u72 72) u84 84),Z7078⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7482,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1591,Z3077,(R Z4942 u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1955,Z3521,(R Z5671 u127 127)⟩,⟨⟨Z1166,Z7829,Z1166,Z1166⟩,(R u113 Z2506 113),Z3873,Z6808⟩,⟨Z1368,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z4825 u8 8) u72 72) u127 127),(R Z7138 u94 94)⟩⟩,⟨⟨⟨Z341,(R Z7522 u94 94),Z341,Z341⟩,Z1626,Z3265,Z5248⟩,⟨⟨(R Z985 u84 84),Z7663,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2052,Z3619,(R (R Z5763 u102 102) u112 112)⟩,⟨Z1188,(R u49 Z2531 49),(R (R (R Z4046 u8 8) u72 72) u127 127),Z6842⟩,⟨Z1418,Z2847,(R (R (R Z4860 u8 8) u72 72) u102 102),(R Z7253 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7417,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1477,Z2883,(R (R (R (R Z4881 u8 8) u72 72) u102 102) u126 126)⟩,⟨⟨(R u107 Z548 107),Z7570,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1742,(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R Z5379 u84 84) u124 124)⟩,⟨⟨(R u22 Z1044 22),Z7759,(R u22 Z1044 22),(R u22 Z1044 22)⟩,(R u107 Z2228 107),Z3761,(R (R Z5863 u112 112) u124 124)⟩,⟨Z1236,Z2628,(R (R Z4774 u8 8) u72 72),Z6873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7455 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1578,(R Z2971 u26 26),(R (R (R (R Z4897 u8 8) u72 72) u112 112) u127 127)⟩,⟨⟨(R u45 Z634 45),(R Z7600 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1856,Z3418,(R Z5537 u112 112)⟩,⟨⟨(R u22 Z1110 22),(R Z7787 u94 94),(R u22 Z1110 22),(R u22 Z1110 22)⟩,(R u45 Z2309 45),Z3842,(R Z6784 u94 94)⟩,⟨(R u90 Z1335 90),(R u113 Z2714 113),(R (R (R Z4795 u8 8) u72 72) u84 84),Z7091⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z7488,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1600,Z3171,Z4992⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7629,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2006,Z3553,(R Z5698 u112 112)⟩,⟨⟨Z1175,Z7841,Z1175,Z1175⟩,(R u113 Z2511 113),Z3880,Z6813⟩,⟨Z1385,Z2807,(R (R (R Z4844 u8 8) u72 72) u112 112),Z7162⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z7534 u94 94),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u16 Z1633 16),Z3270,(R Z5267 u127 127)⟩,⟨⟨Z991,Z7681,Z991,Z991⟩,Z2061,Z3635,(R Z5779 u112 112)⟩,⟨Z1192,(R u113 Z2551 113),(R (R Z4739 u8 8) u72 72),(R Z6849 u94 94)⟩,⟨Z1422,Z2853,(R (R Z4864 u8 8) u72 72),(R (R Z7264 u74 74) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7398,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1433,Z2870,(R (R (R Z4870 u8 8) u72 72) u106 106)⟩,⟨⟨(R u1 Z414 1),Z7542,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1656,Z3275,(R (R Z5306 u112 112) u127 127)⟩,⟨⟨Z997,(R Z7704 u94 94),Z997,Z997⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),Z3683,(R Z5785 u127 127)⟩,⟨Z1200,(R u113 Z2556 113),(R (R Z4744 u8 8) u72 72),(R Z6854 u94 94)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7426,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),Z2888,(R (R (R Z4886 u8 8) u72 72) u124 124)⟩,⟨⟨Z565,Z7577,Z565,Z565⟩,(R Z1780 u102 102),Z3324,(R (R Z5401 u84 84) u126 126)⟩,⟨⟨(R Z1091 u86 86),(R Z7769 u94 94),(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3793,(R (R (R Z5868 u112 112) u126 126) u127 127)⟩,⟨(R (R Z1252 u72 72) u84 84),Z2651,(R (R (R Z4779 u8 8) u72 72) u112 112),Z6880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7464,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1584,(R u43 Z3018 43),(R (R (R (R Z4903 u8 8) u72 72) u126 126) u127 127)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z7608,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1884,Z3498,(R (R Z5579 u112 112) u126 126)⟩,⟨⟨Z1154,(R Z7793 u94 94),Z1154,Z1154⟩,(R u45 (R u43 Z2395 43) 45),Z3858,Z6794⟩,⟨(R (R u90 Z1355 90) u94 94),(R u22 Z2750 22),(R (R Z4815 u8 8) u72 72),Z7105⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z7497,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1609,(R Z3182 u46 46),(R (R Z5048 u112 112) u124 124)⟩,⟨⟨Z941,(R Z7652 u94 94),Z941,Z941⟩,(R (R Z2044 u101 101) u111 111),Z3579,(R (R Z5706 u124 124) u127 127)⟩,⟨⟨Z1180,Z7850,Z1180,Z1180⟩,(R u49 Z2523 49),Z3885,Z6821⟩,⟨Z1395,Z2840,(R (R Z4849 u8 8) u72 72),(R Z7201 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7406,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1442 90),Z2875,(R (R (R Z4874 u8 8) u72 72) u126 126)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z7557,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R (R Z1672 u80 80) u94 94),Z3280,(R Z5352 u84 84)⟩,⟨⟨Z1002,(R Z7736 u94 94),Z1002,Z1002⟩,Z2175,Z3716,(R Z5807 u112 112)⟩,⟨Z1206,Z2575,(R (R (R Z4748 u8 8) u72 72) u124 124),Z6863⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z7433,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u22 Z1528 22),(R u49 Z2898 49),(R (R (R Z4890 u8 8) u72 72) u106 106)⟩,⟨⟨Z599,Z7593,Z599,Z599⟩,(R u107 Z1815 107),Z3351,(R (R (R Z5410 u84 84) u112 112) u126 126)⟩,⟨⟨(R u22 Z1097 22),(R Z7775 u94 94),(R u22 Z1097 22),(R u22 Z1097 22)⟩,(R u43 Z2246 43),Z3800,Z6005⟩,⟨(R Z1276 u26 26),(R (R Z2676 u84 84) u124 124),(R (R (R Z4783 u8 8) u72 72) u127 127),(R (R Z7044 u74 74) u94 94)⟩⟩,⟨⟨⟨Z161,Z7475,Z161,Z161⟩,Z1588,Z3067,(R Z4932 u112 112)⟩,⟨⟨(R u16 Z796 16),Z7619,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1889,Z3505,(R (R Z5586 u126 126) u127 127)⟩,⟨⟨Z1161,Z7813,Z1161,Z1161⟩,(R u49 Z2496 49),Z3863,Z6802⟩,⟨Z1360,(R (R Z2782 u86 86) u126 126),(R (R (R Z4821 u8 8) u72 72) u112 112),Z7114⟩⟩,⟨⟨⟨Z320,Z7507,Z320,Z320⟩,(R Z1620 u127 127),Z3235,(R (R Z5203 u84 84) u112 112)⟩,⟨⟨Z962,(R Z7658 u94 94),Z962,Z962⟩,Z2049,Z3609,(R (R Z5746 u112 112) u127 127)⟩,⟨Z1184,(R u49 Z2528 49),(R (R (R Z4028 u8 8) u72 72) u106 106),Z6828⟩,⟨Z1409,Z2844,(R (R (R Z4857 u8 8) u72 72) u126 126),(R (R Z7229 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7413,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1467,Z2879,(R (R (R (R Z4878 u8 8) u72 72) u102 102) u112 112)⟩,⟨⟨(R u43 Z531 43),Z7567,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u49 (R u1 Z1688 1) 49),Z3284,(R (R Z5362 u84 84) u127 127)⟩,⟨⟨Z1007,(R Z7740 u94 94),Z1007,Z1007⟩,(R u43 Z2213 43),Z3758,(R (R (R Z5854 u106 106) u112 112) u124 124)⟩,⟨(R u22 Z1216 22),(R u113 Z2605 113),(R (R Z4770 u8 8) u72 72),Z6870⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7450,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1574,Z2947,(R (R (R Z4894 u8 8) u72 72) u112 112)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z7597 u94 94),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1850,Z3412,Z5521⟩,⟨⟨(R u22 Z1104 22),(R Z7782 u94 94),(R u22 Z1104 22),(R u22 Z1104 22)⟩,(R u43 Z2250 43),Z3823,Z6779⟩,⟨(R u90 Z1286 90),(R u49 Z2688 49),(R (R (R Z4792 u8 8) u72 72) u84 84),Z7081⟩⟩,⟨⟨⟨Z182,Z7484,Z182,Z182⟩,Z1592,(R u45 Z3108 45),(R (R Z4949 u84 84) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7625,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1965 u6 6) u46 46),Z3522,(R (R Z5685 u102 102) u126 126)⟩,⟨⟨Z1167,Z7831,Z1167,Z1167⟩,(R u113 Z2507 113),Z3874,(R Z6809 u94 94)⟩,⟨Z1369,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R Z4838 u8 8) u72 72),(R Z7141 u94 94)⟩⟩,⟨⟨⟨Z343,Z7527,Z343,Z343⟩,(R u16 Z1628 16),Z3267,(R Z5252 u106 106)⟩,⟨⟨(R Z986 u84 84),Z7665,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2054,Z3620,(R (R Z5765 u102 102) u124 124)⟩,⟨Z1189,(R u49 Z2532 49),(R (R Z4734 u8 8) u72 72),Z6844⟩,⟨Z1419,Z2849,(R (R Z4861 u8 8) u72 72),(R (R Z7257 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7419,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1490,Z2884,(R (R (R (R Z4882 u8 8) u72 72) u102 102) u127 127)⟩,⟨⟨(R u107 Z551 107),Z7573,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1754,(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z5381 u84 84) u127 127)⟩,⟨⟨Z1068,Z7762,Z1068,Z1068⟩,(R u107 Z2229 107),Z3762,(R (R Z5864 u112 112) u126 126)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),Z2646,(R (R Z4775 u8 8) u72 72),Z6874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7456 u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1579,(R Z2972 u26 26),(R (R (R Z4899 u8 8) u72 72) u126 126)⟩,⟨⟨Z724,(R Z7601 u94 94),Z724,Z724⟩,Z1870,Z3488,(R Z5539 u124 124)⟩,⟨⟨(R u22 Z1113 22),(R Z7789 u94 94),(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R (R u45 Z2312 45) u46 46),Z3843,Z6787⟩,⟨(R u90 Z1337 90),(R u113 Z2720 113),(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),Z7095⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z7489,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1601,Z3173,(R Z4999 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7630,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2017,Z3555,(R (R Z5699 u112 112) u124 124)⟩,⟨⟨Z1176,Z7843,Z1176,Z1176⟩,(R u113 Z2512 113),Z3881,Z6814⟩,⟨Z1387,Z2810,(R (R Z4845 u8 8) u72 72),Z7169⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z7535 u94 94),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u16 Z1637 16),Z3271,(R Z5276 u127 127)⟩,⟨⟨Z992,Z7682,Z992,Z992⟩,Z2063,Z3637,(R (R Z5780 u112 112) u124 124)⟩,⟨Z1194,(R u113 Z2552 113),(R (R Z4740 u8 8) u72 72),(R Z6850 u94 94)⟩,⟨Z1423,Z2855,(R (R (R Z4865 u8 8) u72 72) u124 124),(R Z7277 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7399,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1435 u26 26),Z2871,(R (R (R Z4871 u8 8) u72 72) u112 112)⟩,⟨⟨(R u65 Z446 65),Z7545,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1658,Z3276,(R Z5328 u84 84)⟩,⟨⟨Z998,(R Z7733 u94 94),Z998,Z998⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3684,(R (R Z5786 u124 124) u126 126)⟩,⟨(R u22 Z1202 22),(R u113 Z2557 113),(R (R (R Z4745 u8 8) u72 72) u106 106),(R Z6855 u94 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7429,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1517 u77 77) u94 94) u125 125),Z2889,(R (R (R Z4887 u8 8) u72 72) u126 126)⟩,⟨⟨(R u16 Z576 16),(R Z7588 u94 94),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1781 u106 106),Z3326,(R (R (R Z5403 u84 84) u106 106) u112 112)⟩,⟨⟨(R Z1093 u86 86),(R Z7771 u94 94),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2242,Z3794,(R (R Z5869 u124 124) u126 126)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z2652,(R (R Z4780 u8 8) u72 72),Z6883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7467,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1585,(R u107 Z3045 107),(R Z4921 u84 84)⟩,⟨⟨(R u16 Z783 16),Z7610,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1885,Z3500,(R (R Z5580 u112 112) u127 127)⟩,⟨⟨Z1155,(R Z7795 u94 94),Z1155,Z1155⟩,(R u16 Z2455 16),Z3859,(R Z6797 u94 94)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R u22 Z2754 22),(R (R Z4816 u8 8) u72 72),Z7106⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7499,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1610,Z3220,(R Z5194 u84 84)⟩,⟨⟨Z958,(R Z7653 u94 94),Z958,Z958⟩,(R (R Z2046 u101 101) u111 111),Z3582,(R (R Z5707 u126 126) u127 127)⟩,⟨⟨Z1181,Z7851,Z1181,Z1181⟩,(R u49 Z2524 49),Z3886,Z6823⟩,⟨Z1397,Z2841,(R (R (R Z4853 u8 8) u72 72) u106 106),(R Z7215 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7407,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z1451 90),Z2876,(R (R (R Z4875 u8 8) u72 72) u127 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z7561,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,(R (R Z1674 u80 80) u94 94),Z3281,(R Z5353 u84 84)⟩,⟨⟨Z1003,(R Z7737 u94 94),Z1003,Z1003⟩,(R Z2176 u46 46),Z3719,(R (R Z5814 u124 124) u126 126)⟩,⟨Z1210,(R u49 Z2576 49),(R (R (R Z4749 u8 8) u72 72) u126 126),Z6865⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7444 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1534 22),(R u49 Z2902 49),(R (R (R (R Z4891 u8 8) u72 72) u106 106) u124 124)⟩,⟨⟨Z611,Z7594,Z611,Z611⟩,Z1837,Z3357,(R (R (R Z5411 u84 84) u112 112) u127 127)⟩,⟨⟨(R u22 Z1099 22),(R Z7777 u94 94),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u43 Z2247 43),Z3816,Z6007⟩,⟨(R Z1279 u26 26),(R (R Z2678 u84 84) u124 124),(R (R (R Z4785 u8 8) u72 72) u84 84),Z7069⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7478,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1589,Z3070,(R Z4935 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7622,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z1892 45),Z3506,Z5653⟩,⟨⟨Z1163,Z7814,Z1163,Z1163⟩,(R u49 Z2499 49),Z3866,Z6805⟩,⟨Z1362,(R (R Z2783 u86 86) u102 102),(R (R (R Z4823 u8 8) u72 72) u124 124),Z7116⟩⟩,⟨⟨⟨(R Z321 u8 8),Z7508,(R Z321 u8 8),(R Z321 u8 8)⟩,(R Z1621 u127 127),Z3236,(R (R Z5207 u84 84) u127 127)⟩,⟨⟨(R Z983 u84 84),(R Z7659 u94 94),(R Z983 u84 84),(R Z983 u84 84)⟩,Z2050,Z3613,Z5754⟩,⟨Z1185,(R u49 Z2529 49),(R (R (R Z4038 u8 8) u72 72) u124 124),Z6833⟩,⟨Z1411,Z2845,(R (R (R Z4858 u8 8) u72 72) u127 127),(R Z7230 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7414 u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1468,Z2881,(R (R (R Z4879 u8 8) u72 72) u102 102)⟩,⟨⟨(R u107 Z542 107),Z7568,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z3311 u112 112) u124 124) u126 126) u127 127),(R (R Z5368 u84 84) u112 112)⟩,⟨⟨Z1008,Z7744,Z1008,Z1008⟩,(R u43 Z2222 43),Z3759,(R (R (R Z5856 u106 106) u112 112) u127 127)⟩,⟨Z1219,(R u113 Z2616 113),(R (R Z4772 u8 8) u72 72),Z6871⟩⟩,⟨⟨⟨Z88,Z7452,Z88,Z88⟩,Z1575,Z2958,(R (R (R (R Z4895 u8 8) u72 72) u112 112) u124 124)⟩,⟨⟨(R Z616 u80 80),(R Z7598 u94 94),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1851,Z3413,(R Z5527 u112 112)⟩,⟨⟨(R u22 Z1106 22),(R Z7783 u94 94),(R u22 Z1106 22),(R u22 Z1106 22)⟩,(R u43 Z2252 43),Z3825,Z6780⟩,⟨(R u90 Z1287 90),(R u49 Z2694 49),(R (R (R (R Z4793 u8 8) u72 72) u84 84) u106 106),Z7082⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z7485,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1593,(R u45 Z3115 45),Z4968⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7626,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1967 u6 6) u46 46),Z3540,(R (R Z5693 u106 106) u112 112)⟩,⟨⟨Z1172,Z7836,Z1172,Z1172⟩,(R u113 Z2508 113),Z3875,Z6811⟩,⟨Z1371,Z2787,(R (R Z4839 u8 8) u72 72),(R Z7143 u94 94)⟩⟩,⟨⟨⟨Z344,Z7530,Z344,Z344⟩,Z1629,Z3268,(R Z5257 u127 127)⟩,⟨⟨Z988,Z7678,Z988,Z988⟩,Z2057,Z3632,(R (R Z5767 u102 102) u127 127)⟩,⟨Z1190,(R u113 Z2549 113),(R (R (R Z4735 u8 8) u72 72) u84 84),Z6847⟩,⟨Z1420,Z2850,(R (R (R Z4862 u8 8) u72 72) u106 106),(R (R Z7260 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7421,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1503,Z2885,(R (R (R Z4883 u8 8) u72 72) u106 106)⟩,⟨⟨(R u107 Z554 107),Z7574,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1755,Z3317,(R (R Z5382 u84 84) u102 102)⟩,⟨⟨Z1083,Z7763,Z1083,Z1083⟩,(R u107 Z2230 107),Z3763,(R (R Z5865 u112 112) u127 127)⟩,⟨(R (R Z1249 u84 84) u86 86),Z2648,(R (R (R Z4776 u8 8) u72 72) u102 102),Z6877⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7457 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1581,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z4900 u8 8) u72 72) u127 127)⟩,⟨⟨(R u16 Z732 16),(R Z7603 u94 94),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1875,Z3489,(R Z5556 u124 124)⟩,⟨⟨Z1148,(R Z7790 u94 94),Z1148,Z1148⟩,(R u45 (R u43 Z2383 43) 45),Z3847,Z6788⟩,⟨(R u90 Z1342 90),Z2734,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),(R Z7098 u94 94)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z7491,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1603,Z3176,(R (R Z5042 u106 106) u112 112)⟩,⟨⟨Z883,Z7632,Z883,Z883⟩,Z2018,Z3557,(R (R Z5700 u112 112) u126 126)⟩,⟨⟨Z1177,Z7844,Z1177,Z1177⟩,(R u113 Z2515 113),Z3882,Z6816⟩,⟨Z1388,Z2813,(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z7189 u74 74)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z7536 u94 94),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u16 Z1639 16),Z3272,Z5278⟩,⟨⟨Z993,Z7683,Z993,Z993⟩,Z2066,Z3639,(R (R Z5781 u112 112) u126 126)⟩,⟨Z1197,(R u113 Z2553 113),(R (R Z4741 u8 8) u72 72),(R Z6851 u94 94)⟩,⟨Z1430,Z2858,(R (R (R Z4866 u8 8) u72 72) u126 126),(R Z7289 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7402 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1436 u26 26),Z2873,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),Z7552,(R (R (R Z455 u74 74) u77 77) u105 105),(R (R (R Z455 u74 74) u77 77) u105 105)⟩,Z1660,Z3277,(R Z5329 u84 84)⟩,⟨⟨Z999,(R Z7734 u94 94),Z999,Z999⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3696,(R (R Z5787 u124 124) u127 127)⟩,⟨(R u22 Z1203 22),(R u113 Z2558 113),(R (R (R Z4746 u8 8) u72 72) u112 112),Z6857⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7430,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1521 22),Z2890,(R (R (R Z4888 u8 8) u72 72) u127 127)⟩,⟨⟨(R u16 Z577 16),Z7589,(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R Z1782 u102 102) u106 106),Z3327,(R (R Z5408 u84 84) u112 112)⟩,⟨⟨Z1094,(R Z7772 u94 94),Z1094,Z1094⟩,(R u43 Z2243 43),Z3795,(R (R Z5870 u124 124) u127 127)⟩,⟨Z1254,Z2660,(R (R (R Z4781 u8 8) u72 72) u124 124),(R Z7040 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7473,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1586,Z3063,Z4928⟩,⟨⟨(R u16 Z784 16),Z7611,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1886,Z3501,(R (R Z5584 u124 124) u126 126)⟩,⟨⟨Z1159,(R Z7796 u94 94),Z1159,Z1159⟩,(R Z2456 u46 46),Z3860,Z6800⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z2755,(R (R Z4817 u8 8) u72 72),(R Z7109 u94 94)⟩⟩,⟨⟨⟨(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),Z7500,(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102)⟩,Z1612,Z3232,(R Z5196 u84 84)⟩,⟨⟨Z959,(R Z7655 u94 94),Z959,Z959⟩,(R Z2047 u111 111),Z3586,(R Z5716 u127 127)⟩,⟨⟨Z1182,Z7852,Z1182,Z1182⟩,(R u49 Z2525 49),(R (R Z4010 u8 8) u72 72),Z6824⟩,⟨Z1407,Z2842,(R (R (R Z4854 u8 8) u72 72) u112 112),(R (R Z7218 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7410,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1464 u84 84) u124 124),Z2877,(R (R (R Z4876 u8 8) u72 72) u102 102)⟩,⟨⟨(R u43 Z519 43),Z7562,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1675 u80 80) u94 94),Z3282,(R (R Z5360 u84 84) u124 124)⟩,⟨⟨Z1004,(R Z7738 u94 94),Z1004,Z1004⟩,(R Z2178 u46 46),Z3735,(R (R (R Z5829 u102 102) u112 112) u124 124)⟩,⟨(R u22 Z1212 22),(R u49 Z2579 49),(R (R (R Z4750 u8 8) u72 72) u127 127),Z6866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1572,(R u113 Z2928 113),(R (R (R (R Z4892 u8 8) u72 72) u106 106) u126 126)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z7595,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1840,Z3359,(R (R (R Z5415 u84 84) u124 124) u126 126)⟩,⟨⟨(R u22 Z1100 22),(R Z7778 u94 94),(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u43 Z2248 43),Z3818,Z6742⟩,⟨(R u90 Z1281 90),Z2681,(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z7073 u94 94)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7479,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1590,Z3075,(R Z4940 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7623,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1949,Z3519,(R Z5658 u112 112)⟩,⟨⟨Z1164,Z7822,Z1164,Z1164⟩,(R u49 Z2505 49),Z3868,Z6806⟩,⟨Z1365,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z4824 u8 8) u72 72) u126 126),Z7136⟩⟩,⟨⟨⟨Z340,Z7511,Z340,Z340⟩,Z1625,Z3264,Z5247⟩,⟨⟨(R Z984 u84 84),Z7660,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2051,Z3614,(R Z5756 u112 112)⟩,⟨Z1186,(R u49 Z2530 49),(R (R (R Z4042 u8 8) u72 72) u126 126),(R Z6839 u94 94)⟩,⟨Z1413,Z2846,(R (R Z4859 u8 8) u72 72),(R (R Z7248 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7415,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1471,Z2882,(R (R (R (R Z4880 u8 8) u72 72) u102 102) u124 124)⟩,⟨⟨(R u107 Z545 107),(R Z7569 u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1731,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R (R Z5372 u84 84) u127 127)⟩,⟨⟨Z1009,Z7753,Z1009,Z1009⟩,(R u43 Z2225 43),Z3760,(R (R (R Z5860 u106 106) u124 124) u126 126)⟩,⟨(R Z1226 u8 8),(R u113 Z2617 113),(R (R Z4773 u8 8) u72 72),Z6872⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7453 u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1576,(R Z2970 u26 26),(R (R (R (R Z4896 u8 8) u72 72) u112 112) u126 126)⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z7599 u94 94),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1853,Z3417,(R Z5529 u124 124)⟩,⟨⟨(R u22 Z1108 22),(R Z7786 u94 94),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u107 Z2277 107),Z3830,Z6781⟩,⟨Z1306,(R u113 Z2708 113),(R (R (R (R Z4794 u8 8) u72 72) u84 84) u112 112),(R Z7086 u94 94)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z7487,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1599,(R u45 Z3121 45),(R Z4974 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7628,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1996,Z3545,(R (R Z5697 u106 106) u127 127)⟩,⟨⟨Z1173,Z7839,Z1173,Z1173⟩,(R u113 Z2510 113),Z3878,Z6812⟩,⟨Z1383,Z2796,(R (R (R Z4843 u8 8) u72 72) u106 106),(R Z7144 u94 94)⟩⟩,⟨⟨⟨Z346,(R Z7531 u94 94),Z346,Z346⟩,(R u16 Z1631 16),Z3269,Z5258⟩,⟨⟨Z990,Z7679,Z990,Z990⟩,Z2060,Z3633,(R Z5769 u112 112)⟩,⟨Z1191,(R u113 Z2550 113),(R (R Z4737 u8 8) u72 72),(R Z6848 u94 94)⟩,⟨Z1421,Z2851,(R (R (R Z4863 u8 8) u72 72) u112 112),(R (R Z7261 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7422,Z35,Z35⟩,(R (R Z1514 u94 94) u125 125),Z2886,(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨⟨(R u107 Z556 107),Z7575,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1756,Z3318,(R (R Z5388 u84 84) u126 126)⟩,⟨⟨(R Z1089 u86 86),Z7764,(R Z1089 u86 86),(R Z1089 u86 86)⟩,(R u107 Z2239 107),Z3765,(R (R (R Z5866 u112 112) u124 124) u126 126)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),Z2649,(R (R Z4777 u8 8) u72 72),Z6878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7459 u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1582,(R u43 Z3005 43),(R (R (R (R Z4901 u8 8) u72 72) u124 124) u126 126)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z7604 u94 94),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z1881,Z3495,(R (R Z5572 u106 106) u112 112)⟩,⟨⟨Z1149,(R Z7791 u94 94),Z1149,Z1149⟩,(R u45 (R u43 Z2393 43) 45),Z3848,Z6789⟩,⟨(R u90 Z1348 90),Z2748,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z7100⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7492 u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1604,(R Z3179 u46 46),(R (R Z5044 u106 106) u124 124)⟩,⟨⟨(R Z907 u26 26),(R Z7643 u94 94),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2032,Z3559,(R (R Z5701 u112 112) u127 127)⟩,⟨⟨Z1178,Z7845,Z1178,Z1178⟩,(R u113 Z2521 113),Z3883,Z6817⟩,⟨Z1391,Z2823,(R (R (R Z4847 u8 8) u72 72) u126 126),(R Z7190 u74 74)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z7537 u94 94),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u16 Z1642 16),Z3273,(R (R Z5298 u106 106) u112 112)⟩,⟨⟨Z995,Z7684,Z995,Z995⟩,(R Z2072 u8 8),Z3641,(R (R Z5782 u112 112) u127 127)⟩,⟨Z1198,(R u113 Z2554 113),(R (R Z4742 u8 8) u72 72),(R Z6852 u94 94)⟩,⟨Z1431,Z2868,(R (R (R Z4867 u8 8) u72 72) u127 127),(R Z7291 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13934 ok13934)
